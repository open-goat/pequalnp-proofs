import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80338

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

end PEqualNP.Outside.L_meta_80338

theorem PEqualNP.Outside.L_meta_80338 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 33166240464 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩,
      ⟨.and, [6, 12]⟩,
      ⟨.or, [3, 5]⟩,
      ⟨.and, [8, 14]⟩,
      ⟨.or, [4, 12]⟩,
      ⟨.and, [11, 16]⟩,
      ⟨.or, [2, 12]⟩,
      ⟨.or, [5, 18]⟩,
      ⟨.and, [7, 19]⟩,
      ⟨.or, [1, 2]⟩,
      ⟨.or, [4, 21]⟩,
      ⟨.or, [5, 22]⟩,
      ⟨.and, [9, 23]⟩,
      ⟨.or, [0, 14]⟩,
      ⟨.or, [4, 25]⟩,
      ⟨.and, [10, 26]⟩,
      ⟨.or, [13, 15]⟩,
      ⟨.or, [17, 28]⟩,
      ⟨.or, [20, 29]⟩,
      ⟨.or, [24, 30]⟩,
      ⟨.or, [27, 31]⟩], 32⟩,
    PEqualNP.Outside.L_meta_80338.monotone2B_sound (by decide +kernel), by decide +kernel,
    by decide +kernel, by decide +kernel⟩
