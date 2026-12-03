import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_135127 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17208149197733202063 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    { gates := [
        ⟨.or, [2, 4]⟩,
        ⟨.and, [0, 5]⟩,
        ⟨.or, [1, 3]⟩,
        ⟨.or, [2, 3]⟩,
        ⟨.or, [1, 7]⟩,
        ⟨.not, [7]⟩,
        ⟨.or, [0, 4]⟩,
        ⟨.and, [10, 12]⟩,
        ⟨.not, [9]⟩,
        ⟨.and, [8, 13]⟩,
        ⟨.or, [6, 11]⟩,
        ⟨.or, [14, 15]⟩,
        ⟨.and, [16, 17]⟩],
      output := 18 }
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay C (by decide +kernel)
