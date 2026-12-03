import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132017
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [6]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [2, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132017

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132017 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (935900983423729128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132017.wit (by decide +kernel)
