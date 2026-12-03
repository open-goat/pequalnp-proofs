import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132521_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [9, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [12, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_132521_aux

theorem PEqualNP.Outside.L_meta_132521 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229622083898048767 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132521_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132521_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
