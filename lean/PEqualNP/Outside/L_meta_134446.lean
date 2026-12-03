import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134446
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [8, 11]⟩, ⟨.not, [13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134446

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134446 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1080581328010612752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134446.wit (by decide +kernel)
