import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132439_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [9, 3]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [1, 14]⟩, ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132439_aux

theorem PEqualNP.Outside.L_meta_132439 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12151837297947495552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132439_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132439_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
