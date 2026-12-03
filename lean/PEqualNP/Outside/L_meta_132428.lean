import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132428_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [1]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [12, 11]⟩, ⟨.and, [10, 1]⟩, ⟨.and, [13, 3]⟩, ⟨.or, [15, 14]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132428_aux

theorem PEqualNP.Outside.L_meta_132428 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18407599557081294663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132428_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132428_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
