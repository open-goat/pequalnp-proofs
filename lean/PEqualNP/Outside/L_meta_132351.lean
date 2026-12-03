import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132351_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [3, 0]⟩, ⟨.not, [7]⟩, ⟨.not, [9]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [14, 8]⟩, ⟨.and, [15, 11]⟩, ⟨.and, [13, 10]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132351_aux

theorem PEqualNP.Outside.L_meta_132351 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4677691897260161584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132351_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132351_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
