import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133034_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.not, [0]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [2, 0]⟩, ⟨.or, [4, 1]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [11, 8]⟩, ⟨.not, [14]⟩, ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_133034_aux

theorem PEqualNP.Outside.L_meta_133034 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18410950028873990529 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133034_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133034_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
