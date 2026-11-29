import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_71804_aux

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [16, 18]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [19, 20]⟩, ⟨.and, [17, 21]⟩, ⟨.or, [15, 22]⟩, ⟨.or, [17, 21]⟩, ⟨.not, [23]⟩, ⟨.or, [11, 25]⟩, ⟨.and, [24, 26]⟩], 27⟩

def acceptedOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem acceptedOpSound (g : Gate) (ok : acceptedOp g = true) :
    g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [acceptedOp, h] at ok ⊢

theorem witnessFit : FanInTwo witness := by
  have legal : witness.gates.all (fun g => acceptedOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using acceptedOpSound g passed.1, passed.2⟩

end PEqualNP.Outside.L_meta_71804_aux

open PEqualNP.Outside.L_meta_71804_aux in
theorem PEqualNP.Outside.L_meta_71804 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495815 (5 * i.val + j.val)) C) := by
  exact ⟨witness, witnessFit, by decide, by decide, by decide +kernel⟩
