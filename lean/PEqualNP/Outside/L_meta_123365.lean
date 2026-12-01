import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123365

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.or, [3, 8]⟩,
    ⟨GateOp.or, [4, 9]⟩,
    ⟨GateOp.or, [4, 11]⟩,
    ⟨GateOp.and, [11, 12]⟩,
    ⟨GateOp.not, [14]⟩,
    ⟨GateOp.and, [13, 15]⟩,
    ⟨GateOp.or, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_123365

open PEqualNP.Outside.L_meta_123365 in
theorem PEqualNP.Outside.L_meta_123365 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620395 (5 * i.val + j.val)) C) := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · intro g hg
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
