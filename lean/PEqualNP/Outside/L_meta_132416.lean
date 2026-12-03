import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132416_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [10, 6]⟩, ⟨.not, [11]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [15, 14]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132416_aux

theorem PEqualNP.Outside.L_meta_132416 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18306847697439537661 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132416_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132416_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
