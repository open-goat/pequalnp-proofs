import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_135122_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [5, 15]⟩,
    ⟨.and, [16, 10]⟩,
    ⟨.or, [17, 14]⟩
  ], 18⟩

end PEqualNP.Outside.L_meta_135122_aux

theorem PEqualNP.Outside.L_meta_135122 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18371870583418126064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_135122_aux.witness (by decide +kernel)
