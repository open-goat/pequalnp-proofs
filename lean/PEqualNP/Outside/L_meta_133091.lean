import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_133091
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [2, 3]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩, ⟨.not, [10]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [7, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133091

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133091 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835074729404927786 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_133091.wit (by decide +kernel)
