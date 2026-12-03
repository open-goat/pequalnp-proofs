import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132447_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [3, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [11, 10]⟩, ⟨.and, [12, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [14, 9]⟩, ⟨.or, [15, 13]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132447_aux

theorem PEqualNP.Outside.L_meta_132447 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216831841485254656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132447_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132447_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
