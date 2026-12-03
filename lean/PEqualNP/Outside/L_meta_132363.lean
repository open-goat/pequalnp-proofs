import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132363_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [3, 0]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [10]⟩, ⟨.or, [13, 11]⟩, ⟨.not, [9]⟩, ⟨.and, [14, 6]⟩, ⟨.or, [16, 15]⟩, ⟨.and, [17, 12]⟩], 18⟩

end PEqualNP.Outside.L_meta_132363_aux

theorem PEqualNP.Outside.L_meta_132363 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302440873222230784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132363_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132363_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
