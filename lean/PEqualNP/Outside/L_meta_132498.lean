import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132498_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [6]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [11, 6]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_132498_aux

theorem PEqualNP.Outside.L_meta_132498 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872211482554990540 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132498_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132498_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
