import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132553_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [8, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 6]⟩, ⟨.not, [11]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [13, 12]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [15, 14]⟩], 16⟩

end PEqualNP.Outside.L_meta_132553_aux

theorem PEqualNP.Outside.L_meta_132553 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9187202499651329928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨PEqualNP.Outside.L_meta_132553_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132553_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
