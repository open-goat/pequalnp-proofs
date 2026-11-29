import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80146_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [12, 7]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [14, 10]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [20, 11]⟩, ⟨.and, [19, 21]⟩, ⟨.or, [16, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [24, 11]⟩, ⟨.and, [23, 25]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [27, 18]⟩, ⟨.or, [28, 22]⟩, ⟨.or, [29, 26]⟩], 30⟩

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
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67231034750 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_80146_aux

theorem PEqualNP.Outside.L_meta_80146 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67231034750 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_80146_aux.main
