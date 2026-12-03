import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132389_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [4, 1]⟩, ⟨.or, [9, 6]⟩, ⟨.not, [11]⟩, ⟨.not, [7]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [13, 5]⟩, ⟨.or, [14, 8]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132389_aux

theorem PEqualNP.Outside.L_meta_132389 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11598428085950808064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132389_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132389_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
