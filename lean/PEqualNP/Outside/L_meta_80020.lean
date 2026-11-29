import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80020

open PEqualNP.CircuitLowerBounds

def isAOB : GateOp → Bool
  | GateOp.and => true
  | GateOp.or => true
  | _ => false

def monotone2B (C : Circuit) : Bool :=
  C.gates.all fun g => isAOB g.op && decide (g.inputs.length ≤ 2)

theorem monotone2B_sound {C : Circuit} (h : monotone2B C = true) :
    PEqualNP.MetaComplexity.Monotone2 C := by
  intro g hg
  have := List.all_eq_true.mp h g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  refine ⟨?_, this.2⟩
  have h1 := this.1
  cases hop : g.op <;> rw [hop] at h1 <;> simp_all [isAOB]

end PEqualNP.Outside.L_meta_80020

theorem PEqualNP.Outside.L_meta_80020 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23634182638 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩,
      ⟨.and, [6, 12]⟩,
      ⟨.or, [9, 11]⟩,
      ⟨.or, [0, 3]⟩,
      ⟨.and, [14, 15]⟩,
      ⟨.or, [2, 5]⟩,
      ⟨.and, [10, 17]⟩,
      ⟨.or, [0, 1]⟩,
      ⟨.or, [5, 19]⟩,
      ⟨.and, [7, 20]⟩,
      ⟨.or, [3, 20]⟩,
      ⟨.and, [8, 22]⟩,
      ⟨.or, [13, 16]⟩,
      ⟨.or, [18, 24]⟩,
      ⟨.or, [21, 25]⟩,
      ⟨.or, [23, 26]⟩], 27⟩,
    PEqualNP.Outside.L_meta_80020.monotone2B_sound (by decide +kernel), by decide +kernel,
    by decide +kernel, by decide +kernel⟩
