import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133007_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [5, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [10, 7]⟩, ⟨.not, [11]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [14, 12]⟩, ⟨.and, [15, 13]⟩, ⟨.and, [16, 8]⟩], 17⟩

end PEqualNP.Outside.L_meta_133007_aux

theorem PEqualNP.Outside.L_meta_133007 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15420064760262054128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133007_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133007_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
