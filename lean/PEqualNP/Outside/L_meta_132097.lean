import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132097_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [5, 3]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [0, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [10, 4]⟩, ⟨.and, [8, 2]⟩, ⟨.not, [9]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132097_aux

theorem PEqualNP.Outside.L_meta_132097 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17582041219943126100 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132097_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132097_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
