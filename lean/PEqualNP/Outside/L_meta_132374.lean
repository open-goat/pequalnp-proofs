import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

-- Replay pattern: 43ad8968af1895352825324de037d47209696af5, lean/PEqualNP/Outside/L_meta_131043.lean.
-- The gate list, output, and size bound are those of the posted sketch.
theorem PEqualNP.Outside.L_meta_132374 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459739456700992524 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        ⟨.and, [0, 4]⟩,
        ⟨.and, [1, 3]⟩,
        ⟨.or, [2, 5]⟩,
        ⟨.or, [1, 8]⟩,
        ⟨.not, [8]⟩,
        ⟨.and, [2, 7]⟩,
        ⟨.and, [1, 4]⟩,
        ⟨.or, [10, 11]⟩,
        ⟨.and, [5, 12]⟩,
        ⟨.or, [6, 13]⟩,
        ⟨.not, [14]⟩,
        ⟨.and, [9, 15]⟩,
        ⟨.and, [16, 17]⟩],
      output := 18 }
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay C (by decide +kernel)
