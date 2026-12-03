import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132348_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [9, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [11, 0]⟩, ⟨.and, [5, 4]⟩, ⟨.not, [13]⟩, ⟨.and, [10, 8]⟩, ⟨.and, [15, 14]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132348_aux

theorem PEqualNP.Outside.L_meta_132348 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12259642578276743024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132348_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132348_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
