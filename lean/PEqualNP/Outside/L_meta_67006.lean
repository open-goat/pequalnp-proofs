import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67006
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[
  ⟨.or, [8,11]⟩,
  ⟨.or, [6,7]⟩,
  ⟨.or, [13,10]⟩,
  ⟨.and, [0,12]⟩,
  ⟨.or, [14,8]⟩,
  ⟨.and, [1,16]⟩,
  ⟨.or, [12,9]⟩,
  ⟨.and, [2,18]⟩,
  ⟨.and, [3,7]⟩,
  ⟨.or, [9,11]⟩,
  ⟨.and, [4,21]⟩,
  ⟨.or, [14,11]⟩,
  ⟨.and, [5,23]⟩,
  ⟨.or, [15,17]⟩,
  ⟨.or, [25,19]⟩,
  ⟨.or, [26,20]⟩,
  ⟨.or, [27,22]⟩,
  ⟨.or, [28,24]⟩], 29⟩
theorem fanIn : Monotone2 witness := by
  intro g hg
  simp [witness] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem ordered : NestedCover.ReadsBack 12 witness := by
  intro j hj
  have small : j < 18 := hj
  match j with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel
  | 4 => decide +kernel
  | 5 => decide +kernel
  | 6 => decide +kernel
  | 7 => decide +kernel
  | 8 => decide +kernel
  | 9 => decide +kernel
  | 10 => decide +kernel
  | 11 => decide +kernel
  | 12 => decide +kernel
  | 13 => decide +kernel
  | 14 => decide +kernel
  | 15 => decide +kernel
  | 16 => decide +kernel
  | 17 => decide +kernel
  | k+18 => omega
theorem correct : PEqualNP.Represents.Represents (fun (i j : Fin 6) =>
    Nat.testBit 55432627684 (6*i.val+j.val)) witness := by
  unfold PEqualNP.Represents.Represents
  decide +kernel
theorem counterexample : ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack 12 C ∧ C.size ≤ 18 ∧
    PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 55432627684 (6*i.val+j.val)) C :=
  ⟨witness,fanIn,ordered,by decide,correct⟩
end PEqualNP.Outside.L_meta_67006

theorem PEqualNP.Outside.L_meta_67006 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 55432627684 (6 * i.val + j.val)) C) := by
  exact PEqualNP.Outside.L_meta_67006.counterexample
