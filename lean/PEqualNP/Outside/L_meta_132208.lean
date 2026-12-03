import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132208_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [10, 12]⟩, ⟨.not, [9]⟩, ⟨.not, [11]⟩, ⟨.or, [15, 6]⟩, ⟨.and, [16, 14]⟩, ⟨.or, [17, 13]⟩], 18⟩

end PEqualNP.Outside.L_meta_132208_aux

theorem PEqualNP.Outside.L_meta_132208 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17870547206748049681 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132208_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132208_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
