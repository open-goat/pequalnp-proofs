import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151126_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [6, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_151126_aux

theorem PEqualNP.Outside.L_meta_151126 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348595698577408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 :=
  ⟨PEqualNP.Outside.L_meta_151126_aux.witness,
   by simp [PEqualNP.Outside.L_meta_151126_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
