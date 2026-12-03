import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133162_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.or, [5, 1]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 6]⟩, ⟨.or, [11, 3]⟩, ⟨.and, [5, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [16, 12]⟩, ⟨.and, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_133162_aux

theorem PEqualNP.Outside.L_meta_133162 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14973061017008406456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_133162_aux.witness,
   by simp [PEqualNP.Outside.L_meta_133162_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
