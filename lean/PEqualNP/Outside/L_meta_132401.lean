import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132401
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [1, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132401

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132401 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12587205320964488446 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132401.wit (by decide +kernel)
