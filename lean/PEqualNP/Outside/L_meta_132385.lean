import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132385
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [5, 10]⟩, ⟨.not, [10]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [0, 12]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132385

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132385 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18062522518532849797 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132385.wit (by decide +kernel)
