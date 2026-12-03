import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132205_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [4, 0]⟩, ⟨.not, [2]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [11, 3]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [16, 14]⟩, ⟨.and, [17, 12]⟩], 18⟩

end PEqualNP.Outside.L_meta_132205_aux

theorem PEqualNP.Outside.L_meta_132205 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1095232547564006058 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132205_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132205_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
