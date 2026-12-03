import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132350_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [10, 1]⟩, ⟨.not, [11]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132350_aux

theorem PEqualNP.Outside.L_meta_132350 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14747129340227245056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132350_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132350_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
