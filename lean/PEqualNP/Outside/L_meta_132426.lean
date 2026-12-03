import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132426
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [10, 16]⟩, ⟨.or, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132426

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132426 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829765836762951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132426.wit (by decide +kernel)
