import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151357_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_151357_aux

theorem PEqualNP.Outside.L_meta_151357 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229782939388171537 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_151357_aux.witness,
   by simp [PEqualNP.Outside.L_meta_151357_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
