import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132467_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [2, 0]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [9, 3]⟩, ⟨.not, [10]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [15, 13]⟩, ⟨.and, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_132467_aux

theorem PEqualNP.Outside.L_meta_132467 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6845557530556236366 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132467_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132467_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
