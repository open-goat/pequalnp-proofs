import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132471_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [8]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [13, 11]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_132471_aux

theorem PEqualNP.Outside.L_meta_132471 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8584461371103257772 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132471_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132471_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
