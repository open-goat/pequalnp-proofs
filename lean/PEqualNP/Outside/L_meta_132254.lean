import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132254_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [11, 7]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [15, 10]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 12]⟩], 18⟩

end PEqualNP.Outside.L_meta_132254_aux

theorem PEqualNP.Outside.L_meta_132254 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3748965249102643212 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132254_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132254_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
