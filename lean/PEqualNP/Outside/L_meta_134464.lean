import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134464
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [0, 10]⟩, ⟨.not, [13]⟩, ⟨.or, [4, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134464

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134464 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446622654976284037 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134464.wit (by decide +kernel)
