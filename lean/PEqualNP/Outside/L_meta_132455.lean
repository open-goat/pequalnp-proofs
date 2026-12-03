import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132455_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [5, 4]⟩, ⟨.not, [9]⟩, ⟨.or, [2, 1]⟩, ⟨.not, [12]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [15, 7]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132455_aux

theorem PEqualNP.Outside.L_meta_132455 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11815193401819112320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132455_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132455_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
