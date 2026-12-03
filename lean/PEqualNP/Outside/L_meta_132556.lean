import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132556_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [5, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [10, 6]⟩, ⟨.not, [11]⟩, ⟨.and, [13, 12]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [15, 14]⟩], 16⟩

end PEqualNP.Outside.L_meta_132556_aux

theorem PEqualNP.Outside.L_meta_132556 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1075817088023400928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨PEqualNP.Outside.L_meta_132556_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132556_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
