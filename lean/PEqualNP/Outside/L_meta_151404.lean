import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151404_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_151404_aux

theorem PEqualNP.Outside.L_meta_151404 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1104806141593194325 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_151404_aux.witness,
   by simp [PEqualNP.Outside.L_meta_151404_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
