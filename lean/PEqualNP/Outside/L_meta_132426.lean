import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132426_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [9, 5]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [13, 1]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [15, 11]⟩,
    ⟨.or, [16, 14]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_132426_aux

theorem PEqualNP.Outside.L_meta_132426 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829765836762951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132426_aux.witness (by decide +kernel)
