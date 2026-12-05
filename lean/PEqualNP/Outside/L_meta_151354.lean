import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151354_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_151354_aux

theorem PEqualNP.Outside.L_meta_151354 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18384537154668724223 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_151354_aux.witness,
   by simp [PEqualNP.Outside.L_meta_151354_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
