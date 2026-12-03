import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131162 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8501764535070245888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [0, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [3, 12]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 12]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [16, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
