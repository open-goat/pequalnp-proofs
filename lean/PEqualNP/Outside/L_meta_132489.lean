import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132489_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [1, 0]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [4, 0]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [11, 6]⟩, ⟨.and, [13, 9]⟩, ⟨.not, [12]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [16, 8]⟩], 17⟩

end PEqualNP.Outside.L_meta_132489_aux

theorem PEqualNP.Outside.L_meta_132489 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149974931182776400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132489_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132489_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
