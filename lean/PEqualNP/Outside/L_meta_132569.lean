import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132569_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [10, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [12, 1]⟩, ⟨.or, [13, 9]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 11]⟩], 16⟩

end PEqualNP.Outside.L_meta_132569_aux

theorem PEqualNP.Outside.L_meta_132569 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15929754270278351667 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨PEqualNP.Outside.L_meta_132569_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132569_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
