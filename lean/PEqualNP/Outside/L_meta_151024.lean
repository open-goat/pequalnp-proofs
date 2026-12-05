import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151024_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [1, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_151024_aux

theorem PEqualNP.Outside.L_meta_151024 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10126498280243760264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_151024_aux.witness,
   by simp [PEqualNP.Outside.L_meta_151024_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
