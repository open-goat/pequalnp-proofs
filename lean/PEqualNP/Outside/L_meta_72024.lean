import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72024_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [4, 9]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [17, 18]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [13]⟩, ⟨.or, [19, 20]⟩, ⟨.and, [21, 22]⟩], 23⟩

def okB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | GateOp.not => true | _ => false) &&
    Nat.ble g.inputs.length 2

theorem okB_sound (C : Circuit) (h : okB C = true) : FanInTwo C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

theorem main :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21579279 (5 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_72024_aux

theorem PEqualNP.Outside.L_meta_72024 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21579279 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_72024_aux.main
