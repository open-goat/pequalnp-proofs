import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132962
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [10]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [12, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_132962

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132962 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16914324428823425907 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132962.wit (by decide +kernel)
