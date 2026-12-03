import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132382_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.and, [4, 1]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [2, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [13, 11]⟩, ⟨.and, [12, 9]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_132382_aux

theorem PEqualNP.Outside.L_meta_132382 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17931627639220535381 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132382_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132382_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
