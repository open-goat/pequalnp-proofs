import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133096
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [10]⟩, ⟨.or, [5, 9]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [12, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133096

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133096 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10078919450525172567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133096.wit (by decide +kernel)
