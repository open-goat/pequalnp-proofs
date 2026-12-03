import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132223_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [1, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [13, 11]⟩, ⟨.or, [13, 0]⟩, ⟨.and, [15, 12]⟩, ⟨.not, [14]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132223_aux

theorem PEqualNP.Outside.L_meta_132223 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16986182590070328081 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132223_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132223_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
