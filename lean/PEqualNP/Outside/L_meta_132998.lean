import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132998
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [1, 10]⟩, ⟨.not, [11]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132998

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132998 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14829730151000261888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132998.wit (by decide +kernel)
