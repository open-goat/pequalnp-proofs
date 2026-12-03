import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133048
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 11]⟩, ⟨.not, [9]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133048

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133048 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18375530921450751047 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133048.wit (by decide +kernel)
