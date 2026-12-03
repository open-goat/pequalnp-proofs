import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131999 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11562861199786803440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    { gates := [
        { op := .and, inputs := [3, 4] },
        { op := .and, inputs := [0, 1] },
        { op := .or, inputs := [2, 5] },
        { op := .and, inputs := [0, 6] },
        { op := .and, inputs := [2, 9] },
        { op := .and, inputs := [4, 7] },
        { op := .not, inputs := [7] },
        { op := .and, inputs := [3, 12] },
        { op := .or, inputs := [11, 13] },
        { op := .not, inputs := [14] },
        { op := .or, inputs := [10, 15] },
        { op := .and, inputs := [8, 16] }
      ],
      output := 17 }
    (by decide +kernel)
