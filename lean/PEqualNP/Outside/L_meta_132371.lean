import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132371_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.or, [5, 1]⟩, ⟨.not, [2]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [10, 0]⟩, ⟨.or, [13, 11]⟩, ⟨.or, [12, 7]⟩, ⟨.and, [15, 6]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_132371_aux

theorem PEqualNP.Outside.L_meta_132371 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (409546778420716192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132371_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132371_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
