import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75218_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [17, 4]⟩, ⟨.or, [12, 8]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [21, 16]⟩, ⟨.or, [22, 20]⟩, ⟨.or, [23, 4]⟩], 24⟩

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
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33144229 (5 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_75218_aux

theorem PEqualNP.Outside.L_meta_75218 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33144229 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_75218_aux.main
