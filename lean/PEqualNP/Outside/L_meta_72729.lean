import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72729_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [12, 9]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [14, 7]⟩, ⟨.or, [12, 2]⟩, ⟨.and, [16, 6]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [18, 15]⟩, ⟨.or, [19, 17]⟩, ⟨.or, [20, 5]⟩], 21⟩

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
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561189 (5 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_72729_aux

theorem PEqualNP.Outside.L_meta_72729 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561189 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_72729_aux.main
