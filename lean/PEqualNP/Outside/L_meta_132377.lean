import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132377_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [12, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [14, 8]⟩, ⟨.or, [15, 13]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132377_aux

theorem PEqualNP.Outside.L_meta_132377 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699992544352373506 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132377_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132377_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
