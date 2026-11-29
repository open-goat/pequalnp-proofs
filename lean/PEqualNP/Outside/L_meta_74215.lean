import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74215

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.and, [0, 11]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.and, [1, 13]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [6, 15]⟩, ⟨GateOp.or, [5, 16]⟩, ⟨GateOp.and, [2, 17]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.or, [5, 19]⟩, ⟨GateOp.and, [3, 20]⟩, ⟨GateOp.or, [6, 19]⟩, ⟨GateOp.and, [4, 22]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.or, [24, 18]⟩, ⟨GateOp.or, [25, 21]⟩, ⟨GateOp.or, [26, 23]⟩], 27⟩

theorem witness_gates : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem witness_back : NestedCover.ReadsBack 10 witness := by
  unfold NestedCover.ReadsBack
  decide +kernel

theorem witness_rep : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 28106221 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_74215

theorem PEqualNP.Outside.L_meta_74215 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 28106221 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74215.witness,
   PEqualNP.Outside.L_meta_74215.witness_gates,
   PEqualNP.Outside.L_meta_74215.witness_back,
   by decide,
   PEqualNP.Outside.L_meta_74215.witness_rep⟩
