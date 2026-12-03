import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133041_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [4, 2]⟩, ⟨.not, [10]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [9, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [12, 11]⟩, ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_133041_aux

theorem PEqualNP.Outside.L_meta_133041 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1084429111550038096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133041_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133041_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
