import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80214

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.and, [13, 6]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [0, 15]⟩, ⟨GateOp.and, [16, 7]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [0, 18]⟩, ⟨GateOp.and, [19, 8]⟩, ⟨GateOp.or, [15, 18]⟩, ⟨GateOp.and, [21, 9]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [13, 23]⟩, ⟨GateOp.and, [24, 10]⟩, ⟨GateOp.or, [2, 23]⟩, ⟨GateOp.and, [26, 11]⟩, ⟨GateOp.or, [14, 17]⟩, ⟨GateOp.or, [28, 20]⟩, ⟨GateOp.or, [29, 22]⟩, ⟨GateOp.or, [30, 25]⟩, ⟨GateOp.or, [31, 27]⟩], 32⟩

theorem witness_gates : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem witness_back : NestedCover.ReadsBack 12 witness := by
  unfold NestedCover.ReadsBack
  decide +kernel

theorem witness_rep : PEqualNP.Represents.Represents
    (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29812314775 (6 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_80214

theorem PEqualNP.Outside.L_meta_80214 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29812314775 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_80214.witness,
   PEqualNP.Outside.L_meta_80214.witness_gates,
   PEqualNP.Outside.L_meta_80214.witness_back,
   by decide,
   PEqualNP.Outside.L_meta_80214.witness_rep⟩
