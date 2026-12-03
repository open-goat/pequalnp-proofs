import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131771 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084391222822022927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        ⟨.and, [0, 3]⟩,
        ⟨.or, [2, 5]⟩,
        ⟨.and, [1, 4]⟩,
        ⟨.not, [7]⟩,
        ⟨.and, [2, 4]⟩,
        ⟨.and, [0, 8]⟩,
        ⟨.and, [5, 11]⟩,
        ⟨.not, [11]⟩,
        ⟨.or, [6, 10]⟩,
        ⟨.and, [13, 14]⟩,
        ⟨.or, [9, 12]⟩,
        ⟨.or, [15, 16]⟩],
      output := 17 }
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay C (by decide +kernel)
