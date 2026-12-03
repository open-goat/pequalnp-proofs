import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132381
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [9]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [0, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132381

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132381 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18392676692948021189 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132381.wit (by decide +kernel)
