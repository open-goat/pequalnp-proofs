import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133138_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.and, [5, 3]⟩, ⟨.and, [3, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [10]⟩, ⟨.or, [5, 0]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [12, 11]⟩, ⟨.and, [14, 13]⟩, ⟨.and, [16, 9]⟩, ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_133138_aux

theorem PEqualNP.Outside.L_meta_133138 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4610840494970767872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_133138_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133138_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
