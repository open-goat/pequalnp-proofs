import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132536_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [13, 5]⟩, ⟨.not, [11]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132536_aux

theorem PEqualNP.Outside.L_meta_132536 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153149409936902401 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132536_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132536_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
