import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67438

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C : Circuit :=
  { gates := [
      ⟨GateOp.or, [8, 9]⟩,
      ⟨GateOp.or, [6, 12]⟩,
      ⟨GateOp.or, [13, 10]⟩,
      ⟨GateOp.or, [14, 11]⟩,
      ⟨GateOp.or, [7, 12]⟩,
      ⟨GateOp.or, [10, 11]⟩,
      ⟨GateOp.or, [8, 17]⟩,
      ⟨GateOp.or, [6, 9]⟩,
      ⟨GateOp.or, [19, 10]⟩,
      ⟨GateOp.and, [0, 18]⟩,
      ⟨GateOp.and, [1, 13]⟩,
      ⟨GateOp.and, [2, 15]⟩,
      ⟨GateOp.and, [3, 16]⟩,
      ⟨GateOp.and, [4, 14]⟩,
      ⟨GateOp.and, [5, 20]⟩,
      ⟨GateOp.or, [21, 22]⟩,
      ⟨GateOp.or, [23, 24]⟩,
      ⟨GateOp.or, [25, 26]⟩,
      ⟨GateOp.or, [27, 28]⟩,
      ⟨GateOp.or, [30, 29]⟩
    ],
    output := 31 }

lemma hmono : Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

lemma hrb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C := by
  intro j hj i hi
  have hj' : j < 20 := hj
  interval_cases j <;> simp [C, PEqualNP.MetaComplexity.NestedCover.gateAt] at hi <;> omega

lemma hsize : C.size ≤ 25 := by decide

lemma hrep : Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 27334005620 (6 * i.val + j.val)) C := by
  decide

end PEqualNP.Outside.L_meta_67438

theorem PEqualNP.Outside.L_meta_67438 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 27334005620 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_67438.C,
   PEqualNP.Outside.L_meta_67438.hmono,
   PEqualNP.Outside.L_meta_67438.hrb,
   PEqualNP.Outside.L_meta_67438.hsize,
   PEqualNP.Outside.L_meta_67438.hrep⟩
