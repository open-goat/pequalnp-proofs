import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132240_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.and, [3, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [10]⟩, ⟨.or, [2, 0]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132240_aux

theorem PEqualNP.Outside.L_meta_132240 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (791032993292024520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132240_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132240_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
