import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133098_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [10, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [13, 0]⟩, ⟨.or, [14, 12]⟩, ⟨.and, [15, 11]⟩, ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_133098_aux

theorem PEqualNP.Outside.L_meta_133098 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12172355546433455104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_133098_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133098_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
