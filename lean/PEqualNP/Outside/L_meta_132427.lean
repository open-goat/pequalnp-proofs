import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132427_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.and, [5, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [2, 1]⟩, ⟨.not, [11]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [12, 9]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [13, 2]⟩, ⟨.and, [15, 14]⟩, ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132427_aux

theorem PEqualNP.Outside.L_meta_132427 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3332432827873442304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132427_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132427_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
