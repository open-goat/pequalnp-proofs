import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134266 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10030519124177029120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [2, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.not, [9]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [4, 10]⟩, ⟨.and, [1, 12]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
