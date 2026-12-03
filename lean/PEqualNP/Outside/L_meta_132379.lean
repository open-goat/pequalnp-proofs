import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132379_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [5, 3]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [5, 1]⟩, ⟨.not, [3]⟩, ⟨.not, [9]⟩, ⟨.or, [4, 0]⟩, ⟨.or, [11, 2]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [16, 15]⟩, ⟨.or, [17, 8]⟩], 18⟩

end PEqualNP.Outside.L_meta_132379_aux

theorem PEqualNP.Outside.L_meta_132379 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14704195668890591402 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132379_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132379_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
