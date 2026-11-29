import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74173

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

end PEqualNP.Outside.L_meta_74173

theorem PEqualNP.Outside.L_meta_74173 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26988013 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩,
      ⟨.or, [3, 10]⟩,
      ⟨.and, [6, 11]⟩,
      ⟨.or, [0, 1]⟩,
      ⟨.or, [3, 13]⟩,
      ⟨.and, [7, 14]⟩,
      ⟨.or, [4, 13]⟩,
      ⟨.and, [8, 16]⟩,
      ⟨.or, [2, 3]⟩,
      ⟨.or, [4, 18]⟩,
      ⟨.and, [9, 19]⟩,
      ⟨.or, [12, 15]⟩,
      ⟨.or, [17, 21]⟩,
      ⟨.or, [20, 22]⟩,
      ⟨.or, [5, 23]⟩], 24⟩,
    PEqualNP.Outside.L_meta_74173.monotone2B_sound (by decide +kernel), by decide +kernel,
    by decide +kernel, by decide +kernel⟩
