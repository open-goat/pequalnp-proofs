import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133167_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [4, 1]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [2, 9]⟩, ⟨.not, [9]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [11, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [15, 14]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_133167_aux

theorem PEqualNP.Outside.L_meta_133167 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6913975405856751520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_133167_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133167_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
