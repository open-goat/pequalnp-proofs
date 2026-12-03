import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132433_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [11, 7]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [12, 0]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132433_aux

theorem PEqualNP.Outside.L_meta_132433 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17194931118384676799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132433_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132433_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
