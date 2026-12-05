import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151310_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [2, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_151310_aux

theorem PEqualNP.Outside.L_meta_151310 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17348130475289407680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_151310_aux.witness,
   by simp [PEqualNP.Outside.L_meta_151310_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
