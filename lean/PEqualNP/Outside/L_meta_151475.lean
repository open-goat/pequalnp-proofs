import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151475_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_151475_aux

theorem PEqualNP.Outside.L_meta_151475 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914691270727519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_151475_aux.witness,
   by simp [PEqualNP.Outside.L_meta_151475_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
