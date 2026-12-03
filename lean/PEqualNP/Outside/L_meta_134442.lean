import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134442
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [9, 11]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134442

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134442 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2242545340276277130 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134442.wit (by decide +kernel)
