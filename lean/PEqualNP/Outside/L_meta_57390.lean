import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57390

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.not, [4]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.or, [2, 13]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.and, [0, 14]⟩,
    ⟨.or, [15, 16]⟩
  ], 17⟩

end PEqualNP.Outside.L_meta_57390

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_57390 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2214838 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_57390.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_57390.witness], by decide +kernel, ?_⟩
  · decide +kernel
