import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132442_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [5, 9]⟩, ⟨.not, [4]⟩, ⟨.not, [10]⟩, ⟨.and, [13, 11]⟩, ⟨.or, [12, 2]⟩, ⟨.and, [15, 14]⟩, ⟨.and, [14, 8]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132442_aux

theorem PEqualNP.Outside.L_meta_132442 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3529757776860160746 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132442_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132442_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
