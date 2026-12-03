import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132960
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [1, 10]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_132960

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132960 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746994813483938020 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132960.wit (by decide +kernel)
