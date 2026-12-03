import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

-- Replay pattern: eae138d1cc96bc041ed23dd044ffdb0abbf2e51f, lean/PEqualNP/Outside/L_meta_131043.lean.
-- The witness below uses the circuit and output wire specified for this table.
theorem PEqualNP.Outside.L_meta_132004 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13528727242691047920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        ⟨.or, [2, 3]⟩,
        ⟨.or, [0, 1]⟩,
        ⟨.or, [4, 5]⟩,
        ⟨.or, [2, 4]⟩,
        ⟨.or, [6, 8]⟩,
        ⟨.not, [8]⟩,
        ⟨.or, [0, 11]⟩,
        ⟨.and, [6, 7]⟩,
        ⟨.not, [13]⟩,
        ⟨.and, [9, 12]⟩,
        ⟨.or, [14, 15]⟩,
        ⟨.and, [10, 16]⟩],
      output := 17 }
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay C (by decide +kernel)
