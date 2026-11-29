import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_80216_aux

def witness : Circuit :=
  ⟨[⟨.or, [0, 10]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [3, 14]⟩, ⟨.or, [5, 15]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [10, 16]⟩, ⟨.or, [1, 14]⟩, ⟨.or, [12, 16]⟩, ⟨.and, [17, 21]⟩, ⟨.and, [18, 20]⟩, ⟨.or, [19, 23]⟩, ⟨.or, [13, 24]⟩, ⟨.or, [22, 25]⟩], 26⟩

def acceptedOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or => true
  | _ => false

theorem acceptedOpSound (g : Gate) (ok : acceptedOp g = true) :
    g.op = .and ∨ g.op = .or := by
  cases h : g.op <;> simp [acceptedOp, h] at ok ⊢

theorem witnessFit : Monotone2 witness := by
  have legal : witness.gates.all (fun g => acceptedOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using acceptedOpSound g passed.1, passed.2⟩

end PEqualNP.Outside.L_meta_80216_aux

open PEqualNP.Outside.L_meta_80216_aux in
theorem PEqualNP.Outside.L_meta_80216 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24063771726 (6 * i.val + j.val)) C) := by
  exact ⟨witness, witnessFit, by decide, by decide, by decide +kernel⟩
