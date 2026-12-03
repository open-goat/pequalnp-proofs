import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133052
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133052

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133052 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446468336724921582 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133052.wit (by decide +kernel)
