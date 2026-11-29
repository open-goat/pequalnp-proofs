import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80080_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C_ : Circuit := ⟨[⟨.or, [1, 9]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [13, 10]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [2, 15]⟩, ⟨.or, [2, 17]⟩, ⟨.and, [11, 0]⟩, ⟨.and, [14, 19]⟩, ⟨.or, [5, 0]⟩, ⟨.or, [3, 20]⟩, ⟨.and, [16, 22]⟩, ⟨.and, [24, 10]⟩, ⟨.or, [24, 21]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [27, 18]⟩], 28⟩

def monoTwoB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | _ => false) &&
    Nat.ble g.inputs.length 2

theorem monoTwoB_sound (C : Circuit) (h : monoTwoB C = true) : Monotone2 C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

theorem reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C_ := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24041607478 (6 * i.val + j.val)) C :=
  ⟨C_, monoTwoB_sound C_ (by decide +kernel), reads, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_80080_aux

theorem PEqualNP.Outside.L_meta_80080 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24041607478 (6 * i.val + j.val)) C) := by
  exact PEqualNP.Outside.L_meta_80080_aux.main
