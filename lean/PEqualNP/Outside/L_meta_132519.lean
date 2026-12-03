import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132519_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.not, [5]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [5, 3]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [10, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 6]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_132519_aux

theorem PEqualNP.Outside.L_meta_132519 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14736002833578996735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132519_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132519_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
