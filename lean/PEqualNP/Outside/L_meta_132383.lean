import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132383_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [5, 0]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [9, 0]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 7]⟩, ⟨.not, [12]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [11, 4]⟩, ⟨.or, [16, 8]⟩, ⟨.and, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_132383_aux

theorem PEqualNP.Outside.L_meta_132383 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17318406925985186306 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132383_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132383_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
