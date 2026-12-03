import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135875

-- The circuit is from lean/PEqualNP/Outside/V_meta_125889__k10.lean
-- at e6ab5323d9a96576fa69887fd1617379132078a8. The additional read-back
-- condition is checked via the finite gate index, and the NOT count directly.
def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [3, 0]⟩,
    ⟨.and, [8, 4]⟩, ⟨.and, [9, 2]⟩, ⟨.not, [10]⟩,
    ⟨.or, [7, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [11, 13]⟩,
    ⟨.and, [14, 12]⟩], 15⟩

end PEqualNP.Outside.L_meta_135875

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135875 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
    C.size = 10 ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧
    ∀ x : Fin 6 → Bool,
      C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (17248766781877644800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  let w := PEqualNP.Outside.L_meta_135875.witness
  refine ⟨w, ?_, ?_, rfl, by decide +kernel, by decide +kernel⟩
  · simp [w, PEqualNP.Outside.L_meta_135875.witness, PEqualNP.MetaComplexity.FanInTwo]
  · have h : ∀ j : Fin 10,
        ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt PEqualNP.Outside.L_meta_135875.witness j.val).inputs,
          i < 6 + j.val := by decide +kernel
    intro j hj
    exact h ⟨j, hj⟩
