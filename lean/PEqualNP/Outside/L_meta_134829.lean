import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134829_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [1, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [3, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134829_aux

theorem PEqualNP.Outside.L_meta_134829 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14756325661786898181 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    PEqualNP.Outside.L_meta_134829_aux.witness (by decide +kernel)
