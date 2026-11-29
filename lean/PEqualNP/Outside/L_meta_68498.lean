import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68498_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [12, 7]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [14, 10]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [16, 5]⟩, ⟨.and, [17, 11]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [22, 23]⟩, ⟨.or, [14, 19]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [25, 26]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [28, 18]⟩, ⟨.or, [29, 21]⟩, ⟨.or, [30, 24]⟩, ⟨.or, [31, 27]⟩], 32⟩

def okB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | _ => false) &&
    Nat.ble g.inputs.length 2

theorem okB_sound (C : Circuit) (h : okB C = true) : Monotone2 C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

theorem main :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 62906741211 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_68498_aux

theorem PEqualNP.Outside.L_meta_68498 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 62906741211 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_68498_aux.main
