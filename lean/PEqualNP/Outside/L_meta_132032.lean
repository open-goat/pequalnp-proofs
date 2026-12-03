import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132032
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [8]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [0, 14]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132032

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132032 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18350759641977900493 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132032.wit (by decide +kernel)
