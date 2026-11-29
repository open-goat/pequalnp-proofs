import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75140

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def C : Circuit :=
  { gates :=
      [      ⟨GateOp.or, [1, 9]⟩,
      ⟨GateOp.and, [2, 8]⟩,
      ⟨GateOp.or, [3, 7]⟩,
      ⟨GateOp.or, [4, 5]⟩,
      ⟨GateOp.or, [6, 12]⟩,
      ⟨GateOp.not, [4]⟩,
      ⟨GateOp.or, [0, 10]⟩,
      ⟨GateOp.or, [11, 13]⟩,
      ⟨GateOp.and, [14, 16]⟩,
      ⟨GateOp.or, [17, 18]⟩]
    output := 19 }

theorem fanInTwo_C : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem readsBack_C : ReadsBack 10 C := by
  intro j hj i hi
  simp only [C, List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp [C, gateAt] at hi <;> omega

theorem size_C : C.size ≤ 10 := by decide

theorem rep_C : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33072359 (5 * i.val + j.val)) C := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

end PEqualNP.Outside.L_meta_75140

theorem PEqualNP.Outside.L_meta_75140 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33072359 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75140.C, PEqualNP.Outside.L_meta_75140.fanInTwo_C, PEqualNP.Outside.L_meta_75140.readsBack_C, PEqualNP.Outside.L_meta_75140.size_C, PEqualNP.Outside.L_meta_75140.rep_C⟩
