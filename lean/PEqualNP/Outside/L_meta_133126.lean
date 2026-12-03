import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133126_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [5, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [13, 10]⟩, ⟨.not, [9]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_133126_aux

theorem PEqualNP.Outside.L_meta_133126 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18419899089280864529 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_133126_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133126_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
