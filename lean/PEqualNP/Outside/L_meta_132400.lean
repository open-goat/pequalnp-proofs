import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132400_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [9, 3]⟩, ⟨.not, [7]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 1]⟩, ⟨.and, [13, 8]⟩, ⟨.and, [13, 12]⟩, ⟨.and, [11, 5]⟩, ⟨.or, [16, 14]⟩, ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132400_aux

theorem PEqualNP.Outside.L_meta_132400 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223569070631985247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132400_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132400_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
