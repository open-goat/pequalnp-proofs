import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132282_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [1, 0]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [11]⟩, ⟨.not, [5]⟩, ⟨.or, [12, 7]⟩, ⟨.and, [13, 4]⟩, ⟨.or, [15, 10]⟩, ⟨.and, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_132282_aux

theorem PEqualNP.Outside.L_meta_132282 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987234548045779230 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132282_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132282_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
