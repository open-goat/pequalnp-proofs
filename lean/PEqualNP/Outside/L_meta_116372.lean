import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_116372_aux

def witness : Circuit :=
  ⟨[⟨.not, [0]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [1, 15]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [12, 18]⟩, ⟨.and, [13, 17]⟩, ⟨.or, [19, 20]⟩], 21⟩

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

end PEqualNP.Outside.L_meta_116372_aux

open PEqualNP.Outside.L_meta_116372_aux in
theorem PEqualNP.Outside.L_meta_116372 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18125922 (5 * i.val + j.val)) C) := by
  exact ⟨witness, witnessFit, by decide, by decide, by decide +kernel⟩
