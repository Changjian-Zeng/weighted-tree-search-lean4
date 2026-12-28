# Module index

[Overview](../README.md) · [Proof guide](PROOFS.md) · [Earlier algorithms](EARLIER.md)

Lake resolves the module names below from `src/`. For example, use `import ParametricSearch`. The index groups all 115 proof modules by topic. The last column counts the explicit axiom reports in each row.

## Entry points

| Topic | Source modules | Reports |
| --- | --- | ---: |
| Full mixed and parametric results | [ParametricSearch](../src/ParametricSearch.lean) | 3 |
| Standard models at 12 | [PrefixSearch](../src/PrefixSearch.lean), [TwelveSearch](../src/TwelveSearch.lean) | 12 |
| Earlier algorithms | [StrongSearch](../src/StrongSearch.lean), [Main](../src/Main.lean), [Identification](../src/Identification.lean) | 74 |

## Mixed search and the path relaxation

| Topic | Source modules | Reports |
| --- | --- | ---: |
| Policies and feasibility | [MixPolicy](../src/MixPolicy.lean), [MixLift](../src/MixLift.lean), [MixLiftGap](../src/MixLiftGap.lean), [MixLiftLP](../src/MixLiftLP.lean) | 34 |
| Zero-price decomposition, scans and assembly | [MixLiftScan](../src/MixLiftScan.lean), [MixLiftBlocks](../src/MixLiftBlocks.lean), [MixLiftDecompose](../src/MixLiftDecompose.lean), [MixLiftAssemble](../src/MixLiftAssemble.lean) | 24 |
| Local prices and branch packing | [MixPrice](../src/MixPrice.lean), [MixPriceCuts](../src/MixPriceCuts.lean), [MixPriceBalance](../src/MixPriceBalance.lean), [MixPriceCross](../src/MixPriceCross.lean) | 28 |
| Column replacement and integer prices | [MixPriceTransfer](../src/MixPriceTransfer.lean), [MixPricePrepare](../src/MixPricePrepare.lean), [MixPriceUnique](../src/MixPriceUnique.lean), [MixPriceInt](../src/MixPriceInt.lean) | 25 |
| Projection and certified runs | [MixDirection](../src/MixDirection.lean), [MixProbe](../src/MixProbe.lean), [MixSolve](../src/MixSolve.lean), [MixBlock](../src/MixBlock.lean), [MixRun](../src/MixRun.lean), [MixUnits](../src/MixUnits.lean) | 55 |

## Rounding at a real parameter

| Topic | Source modules | Reports |
| --- | --- | ---: |
| Parameters and anchor scores | [GenParam](../src/GenParam.lean), [GenScore](../src/GenScore.lean), [GenScaleBound](../src/GenScaleBound.lean) | 30 |
| Trials, label integrals and transfer | [GenTrial](../src/GenTrial.lean), [GenArea](../src/GenArea.lean), [GenTransfer](../src/GenTransfer.lean) | 22 |
| Walk and stopping tests | [GenWalk](../src/GenWalk.lean), [GenRoute](../src/GenRoute.lean), [GenStop](../src/GenStop.lean), [GenCut](../src/GenCut.lean) | 14 |
| Batch progress and recursive costs | [GenBatch](../src/GenBatch.lean), [GenBudget](../src/GenBudget.lean), [GenRound](../src/GenRound.lean) | 17 |
| Mixed bounds, standard interfaces and objectives | [GenMixed](../src/GenMixed.lean), [GenStandardCore](../src/GenStandardCore.lean), [GenStandard](../src/GenStandard.lean), [GenStandardObjectives](../src/GenStandardObjectives.lean) | 24 |
| Grids, price units and parameter selection | [GenStandardGrid](../src/GenStandardGrid.lean), [GenSolverGrid](../src/GenSolverGrid.lean), [GenRescale](../src/GenRescale.lean), [GenBit](../src/GenBit.lean), [GenTuning](../src/GenTuning.lean) | 27 |

## The 7/3 specialization and the two standard models

| Topic | Source modules | Reports |
| --- | --- | ---: |
| Packing and stopping argument | [TwelveBasics](../src/TwelveBasics.lean), [TwelvePacking](../src/TwelvePacking.lean), [TwelveCharge](../src/TwelveCharge.lean), [TwelveTransfer](../src/TwelveTransfer.lean), [TwelveWalk](../src/TwelveWalk.lean), [TwelveCut](../src/TwelveCut.lean), [TwelveBatch](../src/TwelveBatch.lean), [TwelveTrace](../src/TwelveTrace.lean) | 64 |
| Strict prefixes, area and hitting | [PfxTrial](../src/PfxTrial.lean), [PfxArea](../src/PfxArea.lean), [PfxHit](../src/PfxHit.lean) | 28 |
| Integer grids and input units | [PfxGrid](../src/PfxGrid.lean), [PfxUnits](../src/PfxUnits.lean) | 27 |
| Objectives, changing prices and examples | [PfxObjective](../src/PfxObjective.lean), [PfxScenario](../src/PfxScenario.lean), [CritEdge](../src/CritEdge.lean), [CritScale](../src/CritScale.lean) | 107 |
| Direct identification bound and price clipping | [FreeLP](../src/FreeLP.lean), [FreeBlocks](../src/FreeBlocks.lean), [FreeLift](../src/FreeLift.lean), [FreeCompare](../src/FreeCompare.lean) | 44 |
| Projection and counts | [FreeProject](../src/FreeProject.lean), [FreeSearch](../src/FreeSearch.lean), [FreeParam](../src/FreeParam.lean), [FreeCount](../src/FreeCount.lean) | 60 |
| Rational certificates | [FreeGrid](../src/FreeGrid.lean), [FreeUnits](../src/FreeUnits.lean), [FreeRational](../src/FreeRational.lean), [FreeRatTrace](../src/FreeRatTrace.lean) | 24 |

## Foundations and earlier constructions

| Topic | Source modules | Reports |
| --- | --- | ---: |
| Tree geometry | [Geo](../src/Geo.lean), [Graph](../src/Graph.lean), [Basic](../src/Basic.lean), [Delete](../src/Delete.lean), [Components](../src/Components.lean) | 55 |
| Policies and lower bounds | [Plan](../src/Plan.lean), [Scan](../src/Scan.lean), [Extra](../src/Extra.lean), [Lower](../src/Lower.lean), [Linear](../src/Linear.lean) | 19 |
| Flows and cuts | [TreeFlow](../src/TreeFlow.lean), [Cut](../src/Cut.lean), [Charge](../src/Charge.lean) | 61 |
| Routing and recursive rounding | [Routing](../src/Routing.lean), [Sink](../src/Sink.lean), [Walk](../src/Walk.lean), [Build](../src/Build.lean), [Modes](../src/Modes.lean), [Trace](../src/Trace.lean) | 51 |
| Projection, scaling and rational grids | [Direction](../src/Direction.lean), [Potential](../src/Potential.lean), [Iterate](../src/Iterate.lean), [Scale](../src/Scale.lean), [Solve](../src/Solve.lean), [Grid](../src/Grid.lean), [Bound](../src/Bound.lean) | 66 |
| Maximum-scale variant | [MaxScale](../src/MaxScale.lean), [ScoreWork](../src/ScoreWork.lean), [MaxRound](../src/MaxRound.lean), [RoundWork](../src/RoundWork.lean) | 41 |
| Rational certificates and counts | [StrongHit](../src/StrongHit.lean), [StrongIdentification](../src/StrongIdentification.lean), [StrongGrid](../src/StrongGrid.lean), [ScaleSize](../src/ScaleSize.lean), [PriceUnits](../src/PriceUnits.lean), [StrongWork](../src/StrongWork.lean) | 43 |

The [audit roster](../scripts/audit_names.txt) lists the 1,079 reviewed names. The [audit script](../scripts/check_axioms.py) checks that the roster is covered and queries every explicitly named declaration in the proof modules.
