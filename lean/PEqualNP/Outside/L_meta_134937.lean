import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134937
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [8, 11]⟩, ⟨.not, [14]⟩, ⟨.and, [12, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134937

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134937 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217019416653620804 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134937.wit (by decide +kernel)
