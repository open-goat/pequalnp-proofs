import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132257_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [2, 0]⟩, ⟨.or, [4, 0]⟩, ⟨.or, [3, 1]⟩, ⟨.not, [9]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [10, 8]⟩, ⟨.and, [7, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [15, 4]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_132257_aux

theorem PEqualNP.Outside.L_meta_132257 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18070710929418944472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132257_aux.witness,
   by simp [PEqualNP.Outside.L_meta_132257_aux.witness, PEqualNP.MetaComplexity.FanInTwo],
   by decide,
   by decide +kernel⟩
