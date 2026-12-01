import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_116226_aux

def witness : Circuit :=
  ⟨[⟨.and, [2, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [12, 17]⟩, ⟨.or, [4, 18]⟩, ⟨.not, [19]⟩, ⟨.and, [16, 20]⟩, ⟨.or, [11, 21]⟩], 22⟩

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

end PEqualNP.Outside.L_meta_116226_aux

open PEqualNP.Outside.L_meta_116226_aux in
theorem PEqualNP.Outside.L_meta_116226 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17214695 (5 * i.val + j.val)) C) := by
  exact ⟨witness, witnessFit, by decide, by decide, by decide +kernel⟩
