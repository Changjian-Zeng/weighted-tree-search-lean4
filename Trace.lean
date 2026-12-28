import Modes
import Scan

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Finset TreeFlow
open scoped Classical
namespace TreeSearch
variable {V : Type} {g : Geo V} {w : V → ℝ} {x : V → V → ℝ}
    {K H A B C S : Finset V} {z v u i j t y c : V} {R : ℝ}
variable {d n : ℕ} {m : Stage V} {Q : V → Finset V}

/-- The integer d bounds the number of times an entry can double its scale. -/
def Width (w : V → ℝ) (K : Finset V) (d : ℕ) : Prop :=
  ∀ u ∈ K, ∀ t ∈ K, 4*w t < 2^d * w u

theorem Width.shrink (wd : Width w K d) (sub : A ⊆ K) : Width w A d :=
  fun u hu t ht => wd u (sub hu) t (sub ht)

theorem width_exists (hw : ∀ t, 0 < w t) (hne : H.Nonempty) : ∃ d, Width w H d := by
  obtain ⟨a,_,mn⟩ := exists_min_image H w hne
  obtain ⟨b,_,mx⟩ := exists_max_image H w hne
  obtain ⟨d,h⟩ := pow_unbounded_of_one_lt (4*w b/w a) (by norm_num : (1:ℝ) < 2)
  refine ⟨d,?_⟩
  intro u hu t ht
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mx t ht) (by norm_num))
    (((div_lt_iff₀ (hw a)).mp h).trans_le
      (mul_le_mul_of_nonneg_left (mn u hu) (by positivity)))

theorem bit_width {L : ℕ} (lo : ∀ u ∈ H, 1 ≤ w u)
    (hi : ∀ t ∈ H, w t < 2^L) : Width w H (L+2) := by
  intro u hu t ht
  have h := mul_le_mul_of_nonneg_left (lo u hu) (by positivity : 0 ≤ (2:ℝ)^L)
  rw [pow_add]
  linarith [hi t ht]

/-- A construction trace. The index is a budget of phases along a path, not a
    bound on a vertex price. The continuations are indexed by observed components. -/
inductive Trace (g : Geo V) (w : V → ℝ) (x : V → V → ℝ) :
    Stage V → Finset V → (V → Finset V) → ℕ → Prop where
  | hit {i : V} {m : Stage V} {n : ℕ} {Q : V → Finset V}
      (eq : Q i = {i}) : Trace g w x m {i} Q n
  | beginEntry {K : Finset V} {Q : V → Finset V} {n : ℕ} {R : ℝ} {c : V}
      (start : Launch g w x K R c)
      (tail : Trace g w x (.work K R c) K Q n) :
      Trace g w x .enter K Q (n+1)
  | query {K H C : Finset V} {Q : V → Finset V} {n : ℕ} {R : ℝ} {c z : V}
      (T : Finset V → V → Finset V)
      (a : Act g w x H K R c z C)
      (sc : Scan g T K C Q)
      (next : ∀ A : Finset V, A ⊆ K → Conv g A → A.Nonempty →
        Disjoint A C → Whole g K C A → Trace g w x (dest H R c z A) A (T A) n) :
      Trace g w x (.work H R c) K Q (n+1)

theorem ready_cost (r : Ready g w x K m) (hi : i ∈ K) : w i ≤ Limit w x K m i := by
  cases m with
  | enter =>
    obtain ⟨f,_,_⟩ := r
    simp only [Limit]
    linarith [f.billSelf hi,f.pos i]
  | work H R c =>
    obtain ⟨f,h⟩ := r
    simp only [Limit,account]
    linarith [f.billSelf (h.small hi),h.fund i hi,f.pos i]

theorem trace_sound (run : Trace g w x m K Q n) (good : Ready g w x K m) :
    Search g K Q ∧ ∀ i ∈ K, (∑ t ∈ Q i, w t) ≤ Limit w x K m i := by
  induction run with
  | @hit i m n Q eq =>
    refine ⟨Search.ask i (mem_singleton_self _) eq (fun _ _ => ∅) ?_ ?_,?_⟩
    · exact fun _ h ne => (ne (mem_singleton.mp h)).elim
    · exact fun _ h ne => (ne (mem_singleton.mp h)).elim
    · intro v hv
      obtain rfl := mem_singleton.mp hv
      rw [eq,sum_singleton]
      exact ready_cost good hv
  | beginEntry start _ ih =>
    obtain ⟨f,cv,_⟩ := good
    have r := launch_credit f cv start
    obtain ⟨search,bill⟩ := ih ⟨f,r⟩
    refine ⟨search,fun i hi => (bill i hi).trans ?_⟩
    simp only [Limit,account]
    linarith [r.pos]
  | query T a sc _ ih =>
    obtain ⟨f,r⟩ := good
    refine scan_sound f.pos r.active sc ?_ ?_
    · intro i hi
      simp only [Limit,account]
      linarith [r.fund i hi,a.priceCap r]
    · intro A sub cv ne dis whole
      obtain ⟨valid,pay⟩ := next_valid f r a sub cv ne dis whole
      obtain ⟨search,bill⟩ := ih A sub cv ne dis whole valid
      exact ⟨search,fun i hi => (bill i hi).trans (pay i hi)⟩

theorem launch_budget (wd : Width w K d) (ne : K.Nonempty)
    (full : K.card*(d+1) ≤ n+1) (start : Launch g w x K R c) :
    Enough w K d n (.work K R c) := by
  obtain ⟨u,hu,h⟩ := start.1
  refine ⟨d,?_,?_⟩
  · have a : (K.card-1)*(d+1) + (d+1) = K.card*(d+1) := by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one, Nat.sub_add_cancel (card_pos.mpr ne)]
    omega
  · intro t ht
    have b := wd u hu t ht
    rw [h] at b
    linarith

theorem trace_total (wd : Width w K d) (good : Ready g w x K m)
    (fuel : Enough w K d n m) : ∃ Q, Trace g w x m K Q n := by
  induction n generalizing K m with
  | zero =>
    cases m with
    | enter =>
      have h := Nat.mul_pos (card_pos.mpr good.2.2) (Nat.succ_pos d)
      exact (not_le_of_gt h fuel).elim
    | work H R c =>
      obtain ⟨t,ht,cap⟩ := fuel
      obtain rfl : t = 0 := by omega
      have bad := cap c good.2.anchor
      rw [pow_zero,one_mul] at bad
      exact (good.2.witness.not_gt bad).elim
  | succ n ih =>
    cases m with
    | enter =>
      obtain ⟨f,cv,ne⟩ := good
      obtain ⟨R,c,l⟩ := launch_exists f cv ne
      obtain ⟨Q,t⟩ := ih wd (m := .work K R c) ⟨f,launch_credit f cv l⟩
        (launch_budget wd ne fuel l)
      exact ⟨Q,.beginEntry l t⟩
    | work H R c =>
      obtain ⟨f,r⟩ := good
      obtain ⟨z,C,a⟩ := act_exists f r
      let Child := fun A => A ⊆ K ∧ Conv g A ∧ A.Nonempty ∧ Disjoint A C ∧ Whole g K C A
      have rep (A : Finset V) : ∃ Q, Child A → Trace g w x (dest H R c z A) A Q n := by
        by_cases e : Child A
        · obtain ⟨sub,cv,ne,dis,whole⟩ := e
          obtain ⟨Q,t⟩ := ih (wd.shrink sub) (next_valid f r a sub cv ne dis whole).1
            (next_fuel r fuel sub)
          exact ⟨Q,fun _ => t⟩
        · exact ⟨fun _ => ∅, fun h => (e h).elim⟩
      let T := fun A => (rep A).choose
      obtain ⟨Q,s⟩ := scan_total g T K C
      exact ⟨Q,.query T a s (fun A sub cv ne dis whole =>
        (rep A).choose_spec ⟨sub,cv,ne,dis,whole⟩)⟩

theorem bounded_round (f : Feasible g w x K) (cv : Conv g K)
    (ne : K.Nonempty) (wd : Width w K d) :
    (∃ Q, Trace g w x .enter K Q (K.card*(d+1))) ∧
    ∀ Q n, Trace g w x .enter K Q n →
      Search g K Q ∧ ∀ i ∈ K, (∑ t ∈ Q i, w t) ≤ 16 * cost w (x i) K :=
  ⟨trace_total wd (m := .enter) ⟨f,cv,ne⟩ le_rfl,
    fun _ _ run => trace_sound run ⟨f,cv,ne⟩⟩

end TreeSearch

#print axioms TreeSearch.Width
#print axioms TreeSearch.Width.shrink
#print axioms TreeSearch.width_exists
#print axioms TreeSearch.bit_width
#print axioms TreeSearch.Trace
#print axioms TreeSearch.ready_cost
#print axioms TreeSearch.trace_sound
#print axioms TreeSearch.launch_budget
#print axioms TreeSearch.trace_total
#print axioms TreeSearch.bounded_round
