import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132372_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [10]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [12]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [13, 11]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132372_aux

theorem PEqualNP.Outside.L_meta_132372 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18086315984238444551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132372_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132372_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
