import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133054
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [9]⟩, ⟨.not, [11]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [10, 13]⟩, ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133054

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133054 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (216739039253496574 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133054.wit (by decide +kernel)
