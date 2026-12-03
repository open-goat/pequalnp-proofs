import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132345_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [4, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [13, 2]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132345_aux

theorem PEqualNP.Outside.L_meta_132345 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302666415073665778 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132345_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132345_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
