import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133039
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [10, 12]⟩, ⟨.not, [13]⟩, ⟨.and, [9, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133039

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133039 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12254294584635227388 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133039.wit (by decide +kernel)
