import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80124_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [9, 0]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [15, 3]⟩, ⟨.or, [4, 16]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [14, 7]⟩, ⟨.and, [12, 19]⟩, ⟨.or, [20, 8]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [19, 1]⟩, ⟨.and, [21, 23]⟩, ⟨.or, [24, 22]⟩, ⟨.or, [13, 25]⟩], 26⟩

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
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 43899736355 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_80124_aux

theorem PEqualNP.Outside.L_meta_80124 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 43899736355 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_80124_aux.main
