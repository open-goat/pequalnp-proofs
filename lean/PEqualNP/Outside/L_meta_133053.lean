import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133053
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [11]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133053

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133053 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13455235717801227184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133053.wit (by decide +kernel)
