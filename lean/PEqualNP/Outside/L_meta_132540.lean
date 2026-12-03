import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132540_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [4, 2]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [13, 6]⟩, ⟨.and, [15, 14]⟩], 16⟩

end PEqualNP.Outside.L_meta_132540_aux

theorem PEqualNP.Outside.L_meta_132540 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446312472698582886 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨PEqualNP.Outside.L_meta_132540_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132540_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
