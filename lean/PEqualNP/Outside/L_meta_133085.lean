import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133085_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [9, 6]⟩, ⟨.not, [10]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [13, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_133085_aux

theorem PEqualNP.Outside.L_meta_133085 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889313455824983295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_133085_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133085_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
