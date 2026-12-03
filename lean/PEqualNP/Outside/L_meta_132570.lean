import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132570 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8390894890837475842 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    { gates := [
        { op := .and, inputs := [3, 4] },
        { op := .and, inputs := [2, 5] },
        { op := .or, inputs := [2, 6] },
        { op := .and, inputs := [0, 1] },
        { op := .not, inputs := [8] },
        { op := .not, inputs := [9] },
        { op := .and, inputs := [0, 10] },
        { op := .and, inputs := [1, 6] },
        { op := .or, inputs := [7, 12] },
        { op := .or, inputs := [13, 14] },
        { op := .and, inputs := [11, 15] }
      ],
      output := 16 }
    (by decide +kernel)
