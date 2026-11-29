import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67082

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def ckt : Circuit :=
  { gates := [
      ⟨GateOp.or, [10, 11]⟩,
      ⟨GateOp.or, [6, 12]⟩,
      ⟨GateOp.or, [7, 9]⟩,
      ⟨GateOp.or, [13, 14]⟩,
      ⟨GateOp.or, [9, 10]⟩,
      ⟨GateOp.or, [6, 16]⟩,
      ⟨GateOp.and, [0, 12]⟩,
      ⟨GateOp.and, [1, 15]⟩,
      ⟨GateOp.and, [2, 13]⟩,
      ⟨GateOp.and, [3, 17]⟩,
      ⟨GateOp.and, [4, 10]⟩,
      ⟨GateOp.and, [5, 7]⟩,
      ⟨GateOp.or, [18, 19]⟩,
      ⟨GateOp.or, [24, 20]⟩,
      ⟨GateOp.or, [25, 21]⟩,
      ⟨GateOp.or, [26, 22]⟩,
      ⟨GateOp.or, [27, 23]⟩
    ],
    output := 28 }

theorem mono : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩

theorem rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 ckt := by
  decide

theorem rep : Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2422677232 (6 * i.val + j.val)) ckt := by
  decide +kernel

end PEqualNP.Outside.L_meta_67082

theorem PEqualNP.Outside.L_meta_67082 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2422677232 (6 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_67082.ckt, PEqualNP.Outside.L_meta_67082.mono, PEqualNP.Outside.L_meta_67082.rb, by decide, PEqualNP.Outside.L_meta_67082.rep⟩
