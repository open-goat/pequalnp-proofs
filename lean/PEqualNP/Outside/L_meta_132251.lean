import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132251_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [12, 1]⟩, ⟨.not, [11]⟩, ⟨.and, [14, 9]⟩, ⟨.not, [6]⟩, ⟨.and, [16, 13]⟩, ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_132251_aux

theorem PEqualNP.Outside.L_meta_132251 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4668057771075924216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132251_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132251_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
