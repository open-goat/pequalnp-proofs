import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151450_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_151450_aux

theorem PEqualNP.Outside.L_meta_151450 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8646761748688273407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_151450_aux.witness,
   by simp [PEqualNP.Outside.L_meta_151450_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
