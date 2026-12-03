import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_134569

open PEqualNP.CircuitLowerBounds

-- Wires 0 through 5 are the inputs. Each gate appends one wire.
private def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.or, [4, 15]⟩,
    ⟨.and, [14, 16]⟩,
    ⟨.or, [11, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_134569

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_134569 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259558212481290018 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    PEqualNP.Outside.L_meta_134569.witness (by decide +kernel)
