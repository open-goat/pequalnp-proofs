import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132441_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [11, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [14, 2]⟩, ⟨.or, [16, 15]⟩, ⟨.and, [17, 11]⟩], 18⟩

end PEqualNP.Outside.L_meta_132441_aux

theorem PEqualNP.Outside.L_meta_132441 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (26824012413734928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132441_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132441_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
