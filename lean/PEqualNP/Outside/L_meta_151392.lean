import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151392_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.not, [3]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_151392_aux

theorem PEqualNP.Outside.L_meta_151392 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2238604648175968017 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_151392_aux.witness,
   by simp [PEqualNP.Outside.L_meta_151392_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
