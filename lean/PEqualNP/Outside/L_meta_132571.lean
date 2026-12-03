import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132571_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [5, 1]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 10]⟩, ⟨.and, [13, 12]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [15, 14]⟩], 16⟩

end PEqualNP.Outside.L_meta_132571_aux

theorem PEqualNP.Outside.L_meta_132571 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12948890868976230572 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨PEqualNP.Outside.L_meta_132571_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132571_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
