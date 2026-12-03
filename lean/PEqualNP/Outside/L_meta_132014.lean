import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132014
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [6, 13]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132014

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132014 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18300621009846337328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132014.wit (by decide +kernel)
