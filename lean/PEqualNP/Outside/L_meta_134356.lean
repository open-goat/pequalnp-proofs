import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134356_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 0]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [15]⟩, ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_134356_aux

theorem PEqualNP.Outside.L_meta_134356 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17154772908038156561 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_134356_aux.witness,
   by simp [PEqualNP.Outside.L_meta_134356_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
