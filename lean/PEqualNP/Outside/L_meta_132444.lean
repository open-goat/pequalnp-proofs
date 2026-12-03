import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132444_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [2, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [12, 11]⟩, ⟨.and, [10, 7]⟩, ⟨.not, [5]⟩, ⟨.or, [15, 14]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132444_aux

theorem PEqualNP.Outside.L_meta_132444 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229722470045210106 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132444_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132444_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
