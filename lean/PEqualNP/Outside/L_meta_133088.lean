import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133088_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [12]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [16, 15]⟩, ⟨.and, [17, 11]⟩], 18⟩

end PEqualNP.Outside.L_meta_133088_aux

theorem PEqualNP.Outside.L_meta_133088 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659231887912640596 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_133088_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133088_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
