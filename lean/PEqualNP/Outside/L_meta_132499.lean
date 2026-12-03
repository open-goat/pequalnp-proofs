import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132499
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [0, 10]⟩, ⟨.not, [10]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132499

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132499 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18406492535568492130 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132499.wit (by decide +kernel)
