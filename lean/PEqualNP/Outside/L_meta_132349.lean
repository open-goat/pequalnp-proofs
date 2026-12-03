import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132349_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.and, [5, 1]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [4, 1]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [9, 4]⟩, ⟨.not, [12]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132349_aux

theorem PEqualNP.Outside.L_meta_132349 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974344582899193343 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132349_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132349_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
