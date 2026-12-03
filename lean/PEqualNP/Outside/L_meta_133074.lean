import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133074_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [5, 0]⟩, ⟨.not, [10]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [13, 9]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 12]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_133074_aux

theorem PEqualNP.Outside.L_meta_133074 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12296288461308375863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_133074_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133074_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
