import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132357
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [9]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [5, 12]⟩, ⟨.and, [7, 14]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132357

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132357 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373794762500129023 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132357.wit (by decide +kernel)
