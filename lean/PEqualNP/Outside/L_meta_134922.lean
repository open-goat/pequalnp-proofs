import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134922
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [10]⟩, ⟨.and, [5, 11]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [9, 13]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134922

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134922 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746994865358897322 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134922.wit (by decide +kernel)
