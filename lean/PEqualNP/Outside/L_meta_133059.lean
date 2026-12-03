import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133059
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [10, 11]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133059

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133059 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11596945995815980782 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133059.wit (by decide +kernel)
