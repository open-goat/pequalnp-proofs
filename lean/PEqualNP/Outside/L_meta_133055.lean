import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133055
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [10]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [1, 12]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_133055

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133055 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9868501686349420031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133055.wit (by decide +kernel)
