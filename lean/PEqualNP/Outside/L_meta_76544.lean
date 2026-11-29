import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76544

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 4]⟩, ⟨GateOp.and, [12, 6]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [3, 14]⟩, ⟨GateOp.and, [15, 7]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.and, [17, 9]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [14, 19]⟩, ⟨GateOp.and, [20, 10]⟩, ⟨GateOp.or, [3, 20]⟩, ⟨GateOp.and, [22, 11]⟩, ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.or, [24, 8]⟩, ⟨GateOp.or, [25, 18]⟩, ⟨GateOp.or, [26, 21]⟩, ⟨GateOp.or, [27, 23]⟩], 28⟩

theorem witness_gates : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem witness_back : NestedCover.ReadsBack 12 witness := by
  unfold NestedCover.ReadsBack
  decide +kernel

theorem witness_rep : PEqualNP.Represents.Represents
    (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58914823484 (6 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_76544

theorem PEqualNP.Outside.L_meta_76544 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58914823484 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_76544.witness,
   PEqualNP.Outside.L_meta_76544.witness_gates,
   PEqualNP.Outside.L_meta_76544.witness_back,
   by decide,
   PEqualNP.Outside.L_meta_76544.witness_rep⟩
