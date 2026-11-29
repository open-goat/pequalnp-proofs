import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68038_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.and, [0, 6]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [14, 7]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [16, 8]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [18, 4]⟩, ⟨.or, [19, 5]⟩, ⟨.and, [20, 10]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [22, 23]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [25, 15]⟩, ⟨.or, [26, 17]⟩, ⟨.or, [27, 21]⟩, ⟨.or, [28, 24]⟩], 29⟩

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
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64694068495 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_68038_aux

theorem PEqualNP.Outside.L_meta_68038 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64694068495 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_68038_aux.main
