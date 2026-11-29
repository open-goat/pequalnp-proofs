import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76217_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [8, 11]⟩, ⟨.or, [12, 0]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [4, 14]⟩, ⟨.and, [14, 9]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [18, 17]⟩, ⟨.or, [19, 16]⟩, ⟨.or, [18, 2]⟩, ⟨.or, [22, 15]⟩, ⟨.or, [20, 21]⟩, ⟨.and, [24, 23]⟩], 25⟩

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
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 40605648402 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_76217_aux

theorem PEqualNP.Outside.L_meta_76217 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 40605648402 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_76217_aux.main
