import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_131969_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [9, 6]⟩, ⟨.or, [10, 7]⟩, ⟨.not, [9]⟩, ⟨.not, [8]⟩, ⟨.and, [13, 11]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [12, 5]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_131969_aux

theorem PEqualNP.Outside.L_meta_131969 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148257933470247584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_131969_aux.witness,
   by simp [PEqualNP.Outside.L_meta_131969_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
