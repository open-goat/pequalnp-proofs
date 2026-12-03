import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133924

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.and, [0, 16]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.and, [18, 6]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.or, [20, 17]⟩, ⟨GateOp.or, [21, 19]⟩], 22⟩

theorem witness_gates : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem witness_back : NestedCover.ReadsBack 10 witness := by
  unfold NestedCover.ReadsBack
  decide +kernel

theorem witness_rep : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20494725 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_133924

theorem PEqualNP.Outside.L_meta_133924 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20494725 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_133924.witness,
   PEqualNP.Outside.L_meta_133924.witness_gates,
   PEqualNP.Outside.L_meta_133924.witness_back,
   by decide,
   PEqualNP.Outside.L_meta_133924.witness_rep⟩
