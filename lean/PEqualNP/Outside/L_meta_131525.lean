import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131525_aux

open PEqualNP.CircuitLowerBounds

-- Adapted from 250da22fe23bbc14495ef53fd97fb056a86ad9c0,
-- lean/PEqualNP/Outside/L_meta_131069.lean: use the target's twelve gates.
def witness : Circuit := ⟨[
  ⟨.and, [2, 3]⟩,
  ⟨.or, [4, 5]⟩,
  ⟨.and, [0, 1]⟩,
  ⟨.and, [2, 5]⟩,
  ⟨.not, [8]⟩,
  ⟨.or, [6, 7]⟩,
  ⟨.or, [3, 10]⟩,
  ⟨.and, [4, 10]⟩,
  ⟨.not, [11]⟩,
  ⟨.or, [9, 14]⟩,
  ⟨.and, [12, 15]⟩,
  ⟨.or, [13, 16]⟩], 17⟩

theorem witnessFan : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_131525_aux

theorem PEqualNP.Outside.L_meta_131525 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17831985615428063095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  exact ⟨PEqualNP.Outside.L_meta_131525_aux.witness,
    PEqualNP.Outside.L_meta_131525_aux.witnessFan, by decide, by decide +kernel⟩
