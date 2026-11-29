import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76334_aux

def witness : Circuit :=
  ⟨[⟨.or, [6, 8]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [6, 14]⟩, ⟨.or, [7, 14]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [0, 12]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [2, 16]⟩, ⟨.and, [3, 13]⟩, ⟨.and, [4, 15]⟩, ⟨.and, [5, 17]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [24, 20]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩], 28⟩

def acceptedOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or => true
  | _ => false

theorem acceptedOpSound (g : Gate) (ok : acceptedOp g = true) :
    g.op = .and ∨ g.op = .or := by
  cases h : g.op <;> simp [acceptedOp, h] at ok ⊢

theorem fit : PEqualNP.MetaComplexity.Monotone2 witness := by
  have legal : witness.gates.all (fun g => acceptedOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using acceptedOpSound g passed.1,
    passed.2⟩

theorem rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_76334_aux

open PEqualNP.Outside.L_meta_76334_aux in
theorem PEqualNP.Outside.L_meta_76334 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 60960481413 (6 * i.val + j.val)) C) := by
  exact ⟨witness, fit, rb, by decide, by decide +kernel⟩
