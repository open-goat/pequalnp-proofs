import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132406_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [9, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [11, 10]⟩, ⟨.not, [7]⟩, ⟨.or, [14, 12]⟩, ⟨.and, [15, 13]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132406_aux

theorem PEqualNP.Outside.L_meta_132406 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11601271534700067488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132406_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132406_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
