import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132457_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.or, [3, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [10, 6]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132457_aux

theorem PEqualNP.Outside.L_meta_132457 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18230005033659646081 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132457_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132457_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
