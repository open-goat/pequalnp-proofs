import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134908
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 9]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_134908

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134908 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446358097833009397 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_134908.wit (by decide +kernel)
