import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132959_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.or, [2, 0]⟩, ⟨.or, [4, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [11, 10]⟩, ⟨.not, [7]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [15, 14]⟩], 16⟩

end PEqualNP.Outside.L_meta_132959_aux

theorem PEqualNP.Outside.L_meta_132959 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12682136527284587976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨PEqualNP.Outside.L_meta_132959_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132959_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
