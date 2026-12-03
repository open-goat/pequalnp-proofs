import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132362_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [10, 8]⟩, ⟨.and, [9, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [12, 7]⟩, ⟨.not, [11]⟩, ⟨.or, [15, 14]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132362_aux

theorem PEqualNP.Outside.L_meta_132362 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18424215076170880479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132362_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132362_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
