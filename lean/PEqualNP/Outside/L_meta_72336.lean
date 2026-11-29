import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72336_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [6, 9]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [16]⟩, ⟨.or, [4, 14]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [10, 18]⟩, ⟨.or, [12, 17]⟩, ⟨.not, [20]⟩, ⟨.not, [22]⟩, ⟨.or, [21, 23]⟩, ⟨.or, [1, 25]⟩, ⟨.and, [24, 26]⟩], 27⟩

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
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22661607 (5 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_72336_aux

theorem PEqualNP.Outside.L_meta_72336 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22661607 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_72336_aux.main
