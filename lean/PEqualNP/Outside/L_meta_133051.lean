import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133051_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [8, 0]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 1]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [14, 13]⟩, ⟨.not, [9]⟩, ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_133051_aux

theorem PEqualNP.Outside.L_meta_133051 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3684224476056167588 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133051_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133051_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
