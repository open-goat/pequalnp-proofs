import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66672_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [7, 9]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [17, 2]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [17, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [24, 25]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [27, 16]⟩, ⟨.or, [28, 20]⟩, ⟨.or, [29, 23]⟩, ⟨.or, [30, 26]⟩, ⟨.or, [31, 0]⟩], 32⟩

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
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14414506879 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_66672_aux

theorem PEqualNP.Outside.L_meta_66672 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14414506879 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_66672_aux.main
