import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135816

-- Finite circuit checks follow
-- e6ab5323d9a96576fa69887fd1617379132078a8:lean/PEqualNP/Outside/L_meta_130739.lean,
-- with a new witness and kernel evaluation for the finite ReadsBack check.

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [3, 10]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [0, 4]⟩,
    ⟨.or, [6, 7]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [1, 12]⟩,
    ⟨.or, [4, 8]⟩, ⟨.or, [13, 18]⟩, ⟨.or, [12, 13]⟩,
    ⟨.not, [20]⟩, ⟨.and, [21, 16]⟩, ⟨.and, [14, 15]⟩,
    ⟨.and, [19, 17]⟩, ⟨.or, [22, 23]⟩, ⟨.or, [25, 24]⟩], 26⟩

private theorem witnessFanInTwo : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem witnessReadsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witness := by
  have h : ∀ j : Fin witness.gates.length,
      ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt witness j.val).inputs, i < 12 + j.val := by
    decide +kernel
  intro j hj
  exact h ⟨j, hj⟩

end PEqualNP.Outside.L_meta_135816

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135816 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 18037008739 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_135816.witness, PEqualNP.Outside.L_meta_135816.witnessFanInTwo,
    PEqualNP.Outside.L_meta_135816.witnessReadsBack, by decide, by decide, ?_⟩
  decide +kernel
