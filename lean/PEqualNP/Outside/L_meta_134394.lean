import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134394
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [11, 12]⟩, ⟨.not, [10]⟩, ⟨.and, [3, 13]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134394

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134394 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6859931331659361440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134394.wit (by decide +kernel)
