import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135514 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (375493133757512442 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    { gates := [
        { op := .or, inputs := [4, 5] },
        { op := .or, inputs := [0, 2] },
        { op := .or, inputs := [1, 3] },
        { op := .and, inputs := [6, 7] },
        { op := .and, inputs := [4, 9] },
        { op := .not, inputs := [8] },
        { op := .and, inputs := [6, 8] },
        { op := .or, inputs := [7, 12] },
        { op := .not, inputs := [9] },
        { op := .and, inputs := [13, 14] },
        { op := .and, inputs := [10, 11] },
        { op := .or, inputs := [15, 16] }
      ],
      output := 17 }
    (by decide +kernel)
