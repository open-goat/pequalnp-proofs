import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132999
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [5, 11]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132999

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132999 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608480194018440196 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132999.wit (by decide +kernel)
