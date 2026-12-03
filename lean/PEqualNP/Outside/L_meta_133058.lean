import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133058
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [9, 11]⟩, ⟨.not, [11]⟩, ⟨.and, [3, 13]⟩, ⟨.and, [7, 12]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133058

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133058 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2300808346540457728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133058.wit (by decide +kernel)
