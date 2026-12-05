import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151306_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_151306_aux

theorem PEqualNP.Outside.L_meta_151306 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4629965331597684976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_151306_aux.witness,
   by simp [PEqualNP.Outside.L_meta_151306_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
