"""Run from the project root in its built Lake environment."""
import re
import subprocess
import sys
from pathlib import Path

allowed = {"propext", "Classical.choice", "Quot.sound"}
forbidden = re.compile(
    r"\b(sorry|admit|axiom|unsafe|implemented_by|extern|native_decide|"
    r"skipKernelTC|partial|opaque|sorryAx)\b"
)
decl = re.compile(
    r"^(?:def|theorem|lemma|abbrev|inductive|structure|local instance)\s+([\w.']+)", re.M
)
def declarations(source):
    """Collect the public declarations in this project's line-oriented style."""
    stack = []
    sections = set(re.findall(r"^section\s+([\w.]+)\s*$", source, re.M))
    for lineno,line in enumerate(source.splitlines(),1):
        start = re.match(r"^namespace\s+([\w.']+)\s*$", line)
        if start:
            stack.append(start[1])
        end = re.match(r"^end\s+([\w.']+)\s*$", line)
        if end and end[1] not in sections:
            if not stack or stack.pop()!=end[1]:
                raise ValueError(f"Unmatched end on line {lineno}")
        match = decl.match(line)
        if match:
            yield ".".join(stack+[match[1]]), lineno
    if stack:
        raise ValueError(f"Unclosed namespaces {stack}")

query = re.compile(r"^#print\s+axioms\s+([\w.']+)", re.M)
sources = {p: p.read_text(encoding="utf-8-sig") for p in sorted(Path(".").rglob("*.lean"))
           if not set(p.parts).intersection({".git", ".lake"})}
bad = {str(p): sorted(set(forbidden.findall(s))) for p,s in sources.items() if forbidden.search(s)}
if bad:
    sys.exit(f"Unexpected tokens: {bad}")
roots = set(re.findall(r"\x60(\w+)", sources.pop(Path("lakefile.lean"))))
expected = {Path("src") / (name + ".lean") for name in roots}
if expected != set(sources):
    sys.exit(f"Check Lake roots: {expected.symmetric_difference(sources)}")
targets = set()
for path, source in sources.items():
    named = [name for name,_ in declarations(source)]
    checks = query.findall(source)
    if not named or sorted(named)!=sorted(checks) or len(checks)!=len(set(checks)):
        sys.exit(f"Check declarations in {path}: {set(named).symmetric_difference(checks)}")
    if targets.intersection(checks):
        sys.exit(f"Repeated name in {path}")
    targets.update(checks)
required = set(Path("scripts/audit_names.txt").read_text(encoding="utf-8").split())
if not required or not required.issubset(targets):
    sys.exit(f"Missing reviewed declarations: {sorted(required-targets)}")
print(f"Checked {len(roots)} module roots and {len(targets)} distinct declarations.", flush=True)
snippet = "".join("import "+m+"\n" for m in sorted(roots))
snippet += "".join("#print axioms "+name+"\n" for name in sorted(targets))
result = subprocess.run(["lean", "-j2", "--stdin"], input=snippet, capture_output=True,
                        text=True, encoding="utf-8")
print(result.stdout, end="")
if result.stderr:
    print(result.stderr, file=sys.stderr)
if result.returncode:
    sys.exit(result.returncode)
report = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|"
                    r"does not depend on any axioms)\.?")
seen = set()
for line in result.stdout.splitlines():
    if not line.strip():
        continue
    match = report.fullmatch(line.strip())
    if not match:
        sys.exit(f"Unexpected output: {line}")
    name, deps = match.groups()
    if name not in targets or name in seen:
        sys.exit(f"Unexpected or duplicate declaration: {name}")
    extra = {s.strip() for s in (deps or "").split(",") if s.strip()}-allowed
    if extra:
        sys.exit(f"Unexpected dependencies: {name}: {sorted(extra)}")
    seen.add(name)
if seen!=targets:
    sys.exit(f"Missing reports: {sorted(targets-seen)}")
print(f"PASS: {len(seen)} named reports, no dependency outside {sorted(allowed)}.")
