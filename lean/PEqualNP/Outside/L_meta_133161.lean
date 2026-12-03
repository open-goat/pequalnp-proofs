import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133161_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [5, 1]⟩, ⟨.not, [2]⟩, ⟨.or, [9, 0]⟩, ⟨.not, [9]⟩, ⟨.or, [12, 7]⟩, ⟨.and, [13, 8]⟩, ⟨.not, [11]⟩, ⟨.or, [15, 14]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_133161_aux

theorem PEqualNP.Outside.L_meta_133161 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16421218262704959373 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_133161_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133161_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
