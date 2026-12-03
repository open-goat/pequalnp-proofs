import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133146_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [5, 3]⟩, ⟨.not, [2]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [1, 0]⟩, ⟨.or, [12, 0]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [15, 13]⟩, ⟨.not, [14]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_133146_aux

theorem PEqualNP.Outside.L_meta_133146 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18364832728888446997 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_133146_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133146_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
