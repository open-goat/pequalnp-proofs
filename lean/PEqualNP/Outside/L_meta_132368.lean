import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132368_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [8, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [4, 0]⟩, ⟨.and, [11, 2]⟩, ⟨.and, [10, 0]⟩, ⟨.not, [12]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [16, 14]⟩, ⟨.or, [17, 9]⟩], 18⟩

end PEqualNP.Outside.L_meta_132368_aux

theorem PEqualNP.Outside.L_meta_132368 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18397485887762648266 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132368_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132368_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
