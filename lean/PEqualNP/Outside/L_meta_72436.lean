import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72436_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [3, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [1, 9]⟩, ⟨.not, [14]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [11, 17]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [5, 16]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [20, 21]⟩], 22⟩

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
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24616099 (5 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_72436_aux

theorem PEqualNP.Outside.L_meta_72436 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24616099 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_72436_aux.main
