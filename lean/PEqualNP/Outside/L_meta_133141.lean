import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133141_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.or, [3, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [1, 0]⟩, ⟨.not, [11]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [12, 8]⟩, ⟨.and, [13, 6]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_133141_aux

theorem PEqualNP.Outside.L_meta_133141 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12298767686512218399 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_133141_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133141_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
