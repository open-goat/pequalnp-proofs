import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132381_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [3, 0]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [12, 7]⟩, ⟨.or, [13, 5]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132381_aux

theorem PEqualNP.Outside.L_meta_132381 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18392676692948021189 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132381_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132381_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
