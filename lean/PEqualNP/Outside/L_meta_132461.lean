import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132461_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.not, [1]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [10, 6]⟩, ⟨.and, [2, 1]⟩, ⟨.not, [12]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [14, 13]⟩, ⟨.not, [11]⟩, ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132461_aux

theorem PEqualNP.Outside.L_meta_132461 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557414417347915844 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132461_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132461_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
