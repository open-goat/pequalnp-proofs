import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80642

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

end PEqualNP.Outside.L_meta_80642

theorem PEqualNP.Outside.L_meta_80642 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 49144438242 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [7, 11]⟩,
      ⟨.and, [0, 12]⟩,
      ⟨.or, [6, 9]⟩,
      ⟨.and, [2, 14]⟩,
      ⟨.or, [6, 10]⟩,
      ⟨.or, [11, 16]⟩,
      ⟨.and, [4, 17]⟩,
      ⟨.or, [7, 14]⟩,
      ⟨.or, [8, 19]⟩,
      ⟨.and, [3, 20]⟩,
      ⟨.or, [8, 14]⟩,
      ⟨.or, [11, 22]⟩,
      ⟨.and, [5, 23]⟩,
      ⟨.or, [7, 17]⟩,
      ⟨.or, [8, 25]⟩,
      ⟨.and, [1, 26]⟩,
      ⟨.or, [13, 15]⟩,
      ⟨.or, [18, 28]⟩,
      ⟨.or, [21, 29]⟩,
      ⟨.or, [24, 30]⟩,
      ⟨.or, [27, 31]⟩], 32⟩,
    PEqualNP.Outside.L_meta_80642.monotone2B_sound (by decide +kernel), by decide +kernel,
    by decide +kernel, by decide +kernel⟩
