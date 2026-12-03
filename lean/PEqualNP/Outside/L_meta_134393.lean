import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134393
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [5, 10]⟩, ⟨.not, [7]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [9, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134393

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134393 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13470453402993688644 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134393.wit (by decide +kernel)
