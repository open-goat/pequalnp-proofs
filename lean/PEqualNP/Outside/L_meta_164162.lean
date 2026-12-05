import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164162_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [7, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_164162_aux

theorem PEqualNP.Outside.L_meta_164162 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229670572529274060 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 :=
  ⟨PEqualNP.Outside.L_meta_164162_aux.witness,
   by simp [PEqualNP.Outside.L_meta_164162_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
