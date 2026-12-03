import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133068_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [4, 1]⟩, ⟨.not, [10]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [11, 7]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [10, 6]⟩, ⟨.not, [9]⟩, ⟨.and, [16, 15]⟩, ⟨.or, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_133068_aux

theorem PEqualNP.Outside.L_meta_133068 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446517814815961654 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_133068_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133068_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
