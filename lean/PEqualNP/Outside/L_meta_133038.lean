import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133038_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 7]⟩, ⟨.not, [10]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [14, 8]⟩, ⟨.or, [15, 12]⟩, ⟨.and, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_133038_aux

theorem PEqualNP.Outside.L_meta_133038 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6192149244013486240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133038_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133038_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
