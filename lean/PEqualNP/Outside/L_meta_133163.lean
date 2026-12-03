import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133163_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [1]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [11, 8]⟩, ⟨.or, [11, 0]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 1]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_133163_aux

theorem PEqualNP.Outside.L_meta_133163 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16919123079531069439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_133163_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133163_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
