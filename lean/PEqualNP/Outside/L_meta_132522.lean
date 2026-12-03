import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132522
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [9]⟩, ⟨.not, [8]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_132522

set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132522 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3692801581026115328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132522.wit (by decide +kernel)
