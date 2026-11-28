import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55227_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨GateOp.and, [3, 4]⟩, ⟨GateOp.or, [5, 1]⟩, ⟨GateOp.and, [2, 0]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.and, [11, 9]⟩, ⟨GateOp.or, [9, 0]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.or, [13, 1]⟩, ⟨GateOp.and, [14, 15]⟩], 16⟩

def fanInTwoB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | GateOp.not => true | _ => false) &&
    Nat.ble g.inputs.length 2

theorem fanInTwoB_sound (C : Circuit) (h : fanInTwoB C = true) : FanInTwo C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

theorem main : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2215099 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  ⟨C_, fanInTwoB_sound C_ (by decide +kernel), by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_55227_aux

theorem PEqualNP.Outside.L_meta_55227 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2215099 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) :=
  PEqualNP.Outside.L_meta_55227_aux.main
