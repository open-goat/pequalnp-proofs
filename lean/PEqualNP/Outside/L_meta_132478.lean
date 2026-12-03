import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132478_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [8, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 0]⟩, ⟨.or, [8, 0]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [14, 11]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132478_aux

theorem PEqualNP.Outside.L_meta_132478 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3037724300655751264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132478_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132478_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
