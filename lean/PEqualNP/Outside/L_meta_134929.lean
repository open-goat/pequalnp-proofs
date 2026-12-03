import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134929
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 12]⟩, ⟨.not, [10]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134929

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134929 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17577816542532378879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134929.wit (by decide +kernel)
