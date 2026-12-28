import Lake
open Lake DSL

package WeightedTreeSearch

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

@[default_target]
lean_lib WeightedTreeSearch where
  srcDir := "src"
  allowNonModules := true
  roots := #[
    `Basic, `Bound, `Build, `Charge, `Components, `Cut, `Delete, `Direction, `Extra,
    `Geo, `Graph, `Grid, `Identification, `Iterate, `Linear, `Lower, `Main, `Modes,
    `Plan, `Potential, `Routing, `Scale, `Scan, `Sink, `Solve, `Trace, `TreeFlow, `Walk,
    `MaxRound, `MaxScale, `PriceUnits, `RoundWork, `ScaleSize, `ScoreWork,
    `StrongGrid, `StrongHit, `StrongIdentification, `StrongSearch, `StrongWork,
    `CritEdge, `CritScale, `FreeBlocks, `FreeCompare, `FreeCount,
    `FreeGrid, `FreeLift, `FreeLP, `FreeParam, `FreeProject,
    `FreeRational, `FreeRatTrace, `FreeSearch, `FreeUnits, `PfxArea,
    `PfxGrid, `PfxHit, `PfxObjective, `PfxScenario, `PfxTrial,
    `PfxUnits, `PrefixSearch, `TwelveBasics, `TwelveBatch, `TwelveCharge,
    `TwelveCut, `TwelvePacking, `TwelveSearch, `TwelveTrace, `TwelveTransfer,
    `TwelveWalk,
    `GenArea, `GenBatch, `GenBit, `GenBudget,
    `GenCut, `GenMixed, `GenParam, `GenRescale,
    `GenRound, `GenRoute, `GenScaleBound, `GenScore,
    `GenSolverGrid, `GenStandard, `GenStandardCore, `GenStandardGrid,
    `GenStandardObjectives, `GenStop, `GenTransfer, `GenTrial,
    `GenTuning, `GenWalk, `MixBlock, `MixDirection,
    `MixLift, `MixLiftAssemble, `MixLiftBlocks, `MixLiftDecompose,
    `MixLiftGap, `MixLiftLP, `MixLiftScan, `MixPolicy,
    `MixPrice, `MixPriceBalance, `MixPriceCross, `MixPriceCuts,
    `MixPriceInt, `MixPricePrepare, `MixPriceTransfer, `MixPriceUnique,
    `MixProbe, `MixRun, `MixSolve, `MixUnits,
    `ParametricSearch
  ]
