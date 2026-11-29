import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61976_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [4, 8]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [1, 15]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [5, 19]⟩, ⟨.or, [18, 12]⟩, ⟨.and, [17, 21]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [16, 7]⟩, ⟨.or, [17, 21]⟩, ⟨.or, [22, 7]⟩, ⟨.or, [26, 20]⟩, ⟨.or, [2, 27]⟩, ⟨.or, [24, 23]⟩, ⟨.or, [29, 28]⟩, ⟨.and, [25, 30]⟩], 31⟩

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
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5234056359 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_61976_aux

theorem PEqualNP.Outside.L_meta_61976 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5234056359 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_61976_aux.main
