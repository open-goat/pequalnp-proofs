import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.NotBracket

theorem PEqualNP.Outside.L_meta_60388 : (∃ (D : PEqualNP.CircuitLowerBounds.Circuit) (p q r : Fin (7+D.size)),
  PEqualNP.MetaComplexity.FanInTwo D ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 7 D ∧
  PEqualNP.NotBracket.notCount D ≤ 2 ∧ D.size ≤ 7 ∧
  ∀ t : Fin 6,
    let xs := (List.ofFn (fun i : Fin 5 => decide (i.val < t.val))) ++ [false,true]
    let w := D.wires xs
    w.getD p.val false = (10 : Nat).testBit t.val ∧
    w.getD q.val false = (44 : Nat).testBit t.val ∧
    w.getD r.val false = (50 : Nat).testBit t.val) := by
  let D : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [3]⟩,
      ⟨.and, [1, 7]⟩,
      ⟨.or, [4, 8]⟩,
      ⟨.not, [8]⟩,
      ⟨.and, [0, 10]⟩,
      ⟨.or, [2, 11]⟩,
      ⟨.and, [7, 12]⟩], 7⟩
  refine ⟨D, ⟨13, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [D, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Set.mem_insert_iff, Set.mem_singleton_iff]
  all_goals decide +kernel
