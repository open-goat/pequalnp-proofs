import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75244_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [13, 4]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [20, 16]⟩, ⟨.or, [21, 19]⟩], 22⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33148397 (5 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_75244_aux

theorem PEqualNP.Outside.L_meta_75244 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33148397 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_75244_aux.main
