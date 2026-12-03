import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132143
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [5, 10]⟩, ⟨.not, [9]⟩, ⟨.and, [3, 12]⟩, ⟨.not, [10]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132143

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132143 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (216453522717211376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132143.wit (by decide +kernel)
