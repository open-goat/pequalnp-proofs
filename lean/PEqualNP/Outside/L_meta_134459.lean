import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134459
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.not, [11]⟩, ⟨.not, [9]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134459

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134459 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (939244102661736584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134459.wit (by decide +kernel)
