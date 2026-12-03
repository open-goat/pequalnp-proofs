import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134408
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [12, 13]⟩, ⟨.not, [11]⟩, ⟨.or, [9, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134408

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134408 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18413248255187202995 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134408.wit (by decide +kernel)
