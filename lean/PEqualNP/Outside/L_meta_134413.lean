import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134413
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 11]⟩, ⟨.not, [9]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.and, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134413

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134413 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15128647504218783744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134413.wit (by decide +kernel)
