import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116228_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.and, [0, 11]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.and, [1, 13]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [8, 15]⟩, ⟨GateOp.and, [2, 16]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [8, 18]⟩, ⟨GateOp.and, [3, 19]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.or, [17, 22]⟩, ⟨GateOp.or, [20, 23]⟩, ⟨GateOp.or, [21, 24]⟩], 25⟩

def gateOK (g : Gate) : Bool :=
  (match g.op with | .and | .or | .not => true | _ => false) && decide (g.inputs.length ≤ 2)

theorem gate_sound (g : Gate) (h : gateOK g = true) :
    g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  simp only [gateOK, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, h.2⟩
  cases ho : g.op <;> simp [ho] at h ⊢

theorem basis_ok : FanInTwo witness := by
  have h : witness.gates.all gateOK = true := by decide +kernel
  intro g hg
  exact gate_sound g (List.all_eq_true.mp h g hg)

def backOK : Bool :=
  (List.range witness.gates.length).all fun j =>
    (PEqualNP.MetaComplexity.NestedCover.gateAt witness j).inputs.all fun i => decide (i < 10 + j)

theorem back_sound : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by
  have h : backOK = true := by decide +kernel
  intro j hj i hi
  have step := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  simpa using List.all_eq_true.mp step i hi

end PEqualNP.Outside.L_meta_116228_aux

theorem PEqualNP.Outside.L_meta_116228 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17249639 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_116228_aux.witness, PEqualNP.Outside.L_meta_116228_aux.basis_ok, PEqualNP.Outside.L_meta_116228_aux.back_sound, by decide, by decide +kernel⟩
