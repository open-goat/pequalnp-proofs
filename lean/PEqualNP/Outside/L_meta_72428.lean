import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72428_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.and, [1, 6]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [13, 5]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [15, 7]⟩, ⟨.and, [2, 16]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [18, 16]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [20, 12]⟩, ⟨.or, [21, 14]⟩, ⟨.or, [22, 17]⟩, ⟨.or, [23, 19]⟩], 24⟩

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
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24616001 (5 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_72428_aux

theorem PEqualNP.Outside.L_meta_72428 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24616001 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_72428_aux.main
