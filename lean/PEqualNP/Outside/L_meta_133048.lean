import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133048_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [1, 0]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [8, 6]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [11, 7]⟩, ⟨.not, [13]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_133048_aux

theorem PEqualNP.Outside.L_meta_133048 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18375530921450751047 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133048_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133048_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
