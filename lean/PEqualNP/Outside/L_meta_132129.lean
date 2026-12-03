import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132129 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659337000908781312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [0, 1]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [1, 9]⟩, ⟨.not, [6]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
