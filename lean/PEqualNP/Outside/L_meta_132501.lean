import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132501
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [9, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132501

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132501 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446638742332763187 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132501.wit (by decide +kernel)
