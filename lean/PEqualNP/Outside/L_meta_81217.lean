import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81217

open PEqualNP.CircuitLowerBounds

def okOp : GateOp → Bool
  | GateOp.and => true
  | GateOp.or => true
  | _ => false

def shapeB (C : Circuit) : Bool :=
  C.gates.all fun g => okOp g.op && decide (g.inputs.length ≤ 2)

theorem shapeB_sound {C : Circuit} (h : shapeB C = true) : PEqualNP.MetaComplexity.Monotone2 C := by
  intro g hg
  have h1 := List.all_eq_true.mp h g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  refine ⟨?_, h1.2⟩
  have h2 := h1.1
  cases hg' : g.op <;> rw [hg'] at h2 <;> simp_all [okOp]

def wit : Circuit := ⟨[⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [5, 13]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [6, 16]⟩, ⟨GateOp.or, [9, 16]⟩, ⟨GateOp.or, [8, 18]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [10, 20]⟩, ⟨GateOp.and, [4, 19]⟩, ⟨GateOp.and, [0, 15]⟩, ⟨GateOp.and, [14, 17]⟩, ⟨GateOp.and, [3, 21]⟩, ⟨GateOp.and, [12, 18]⟩, ⟨GateOp.or, [22, 23]⟩, ⟨GateOp.or, [27, 24]⟩, ⟨GateOp.or, [28, 25]⟩, ⟨GateOp.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_81217

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_81217 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53625199690 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_81217.wit, PEqualNP.Outside.L_meta_81217.shapeB_sound (by decide +kernel), by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel, by decide, by decide +kernel⟩
