import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132224_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [5, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 0]⟩, ⟨.not, [10]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [12, 9]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [13, 11]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132224_aux

theorem PEqualNP.Outside.L_meta_132224 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12105954342717947352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132224_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132224_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
