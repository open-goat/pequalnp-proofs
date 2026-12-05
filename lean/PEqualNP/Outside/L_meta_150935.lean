import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150935_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [2, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_150935_aux

theorem PEqualNP.Outside.L_meta_150935 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481188930544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_150935_aux.witness,
   by simp [PEqualNP.Outside.L_meta_150935_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
