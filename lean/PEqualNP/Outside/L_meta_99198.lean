import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99198_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def isAnd : GateOp → Bool
  | .and => true
  | _ => false

def isOr : GateOp → Bool
  | .or => true
  | _ => false

def gs : List Gate := [
  ⟨.or, [1, 2]⟩,
  ⟨.or, [4, 10]⟩,
  ⟨.or, [26, 27]⟩,
  ⟨.and, [28, 14]⟩,
  ⟨.or, [2, 3]⟩,
  ⟨.or, [5, 11]⟩,
  ⟨.or, [30, 31]⟩,
  ⟨.and, [32, 15]⟩,
  ⟨.or, [3, 4]⟩,
  ⟨.or, [6, 12]⟩,
  ⟨.or, [34, 35]⟩,
  ⟨.and, [36, 16]⟩,
  ⟨.or, [4, 5]⟩,
  ⟨.or, [7, 0]⟩,
  ⟨.or, [38, 39]⟩,
  ⟨.and, [40, 17]⟩,
  ⟨.or, [5, 6]⟩,
  ⟨.or, [8, 1]⟩,
  ⟨.or, [42, 43]⟩,
  ⟨.and, [44, 18]⟩,
  ⟨.or, [6, 7]⟩,
  ⟨.or, [9, 2]⟩,
  ⟨.or, [46, 47]⟩,
  ⟨.and, [48, 19]⟩,
  ⟨.or, [7, 8]⟩,
  ⟨.or, [10, 3]⟩,
  ⟨.or, [50, 51]⟩,
  ⟨.and, [52, 20]⟩,
  ⟨.or, [8, 9]⟩,
  ⟨.or, [11, 4]⟩,
  ⟨.or, [54, 55]⟩,
  ⟨.and, [56, 21]⟩,
  ⟨.or, [9, 10]⟩,
  ⟨.or, [12, 5]⟩,
  ⟨.or, [58, 59]⟩,
  ⟨.and, [60, 22]⟩,
  ⟨.or, [10, 11]⟩,
  ⟨.or, [0, 6]⟩,
  ⟨.or, [62, 63]⟩,
  ⟨.and, [64, 23]⟩,
  ⟨.or, [11, 12]⟩,
  ⟨.or, [1, 7]⟩,
  ⟨.or, [66, 67]⟩,
  ⟨.and, [68, 24]⟩,
  ⟨.or, [12, 0]⟩,
  ⟨.or, [2, 8]⟩,
  ⟨.or, [70, 71]⟩,
  ⟨.and, [72, 25]⟩,
  ⟨.and, [0, 40]⟩,
  ⟨.or, [13, 17]⟩,
  ⟨.and, [13, 75]⟩,
  ⟨.or, [74, 1]⟩,
  ⟨.or, [3, 9]⟩,
  ⟨.or, [77, 78]⟩,
  ⟨.and, [79, 76]⟩,
  ⟨.or, [29, 33]⟩,
  ⟨.or, [81, 37]⟩,
  ⟨.or, [82, 41]⟩,
  ⟨.or, [83, 45]⟩,
  ⟨.or, [84, 49]⟩,
  ⟨.or, [85, 53]⟩,
  ⟨.or, [86, 57]⟩,
  ⟨.or, [87, 61]⟩,
  ⟨.or, [88, 65]⟩,
  ⟨.or, [89, 69]⟩,
  ⟨.or, [90, 73]⟩,
  ⟨.or, [91, 80]⟩
]

def circ : Circuit := ⟨gs, 92⟩

theorem circ_size : circ.size ≤ 67 := by decide

theorem circ_ao2 : PEqualNP.TopForm.IsAO2 26 circ := by decide +kernel

theorem circ_nodup : ∀ g ∈ circ.gates, g.inputs.Nodup := by
  intro g hg
  have h := List.all_eq_true.mp (by decide : gs.all (fun g => decide g.inputs.Nodup) = true) g hg
  exact of_decide_eq_true h

theorem circ_inc :
    ∀ (p l : Fin 13),
      (p = l ∨ p = l + (1 : Fin 13) ∨ p = l + (3 : Fin 13) ∨ p = l + (9 : Fin 13)) →
      circ.eval (List.ofFn fun (x7 : Fin (13 + 13)) =>
        Fin.addCases (fun (x8 : Fin 13) => Decidable.decide (x8 = p))
          (fun (x8 : Fin 13) => Decidable.decide (x8 = l)) x7) = true := by
  decide +kernel

theorem line_zero (a b c d : Bool) : (((a || b) || (c || d)) && !(a || b || c || d)) = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem p0_absorb (a b c d : Bool) : (a && ((b || c) || (d || a))) = a := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem l0_absorb (a b : Bool) : (a && (a || b)) = a := by
  cases a <;> cases b <;> rfl

theorem eval_anti (x4 : Fin 13 → Bool) :
    circ.eval (List.ofFn fun (x6 : Fin (13 + 13)) =>
      Fin.addCases x4 (fun x3 => !(x4 x3 || x4 (x3 + (1 : Fin 13)) || x4 (x3 + (3 : Fin 13)) || x4 (x3 + (9 : Fin 13)))) x6) = false := by
  unfold Circuit.eval Circuit.wires circ
  dsimp only [gs]
  set p0 := x4 0
  set p1 := x4 1
  set p2 := x4 2
  set p3 := x4 3
  set p4 := x4 4
  set p5 := x4 5
  set p6 := x4 6
  set p7 := x4 7
  set p8 := x4 8
  set p9 := x4 9
  set p10 := x4 10
  set p11 := x4 11
  set p12 := x4 12
  have hinp : (List.ofFn fun (x6 : Fin (13 + 13)) =>
        Fin.addCases x4 (fun x3 => !(x4 x3 || x4 (x3 + (1 : Fin 13)) || x4 (x3 + (3 : Fin 13)) || x4 (x3 + (9 : Fin 13)))) x6) =
      [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12,
       !(p0 || p1 || p3 || p9), !(p1 || p2 || p4 || p10), !(p2 || p3 || p5 || p11),
       !(p3 || p4 || p6 || p12), !(p4 || p5 || p7 || p0), !(p5 || p6 || p8 || p1),
       !(p6 || p7 || p9 || p2), !(p7 || p8 || p10 || p3), !(p8 || p9 || p11 || p4),
       !(p9 || p10 || p12 || p5), !(p10 || p11 || p0 || p6), !(p11 || p12 || p1 || p7),
       !(p12 || p0 || p2 || p8)] := by
    simp [List.ofFn_succ, Fin.addCases, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12]
  rw [hinp]
  simp only [List.foldl_cons, List.foldl_nil, GateOp.eval, List.map_cons, List.map_nil,
    List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq, Bool.and_true, Bool.or_false,
    List.getD_eq_getElem?_getD, List.cons_append, List.nil_append, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some,
    line_zero, p0_absorb, l0_absorb]

def dTrue : List Bool := [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]
def dFalse : List Bool := [false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]

def checkGateDeriv (x12 d : List Bool) (k : Fin gs.length) : Bool :=
  let g := gs[k.val]
  let u := g.inputs.getD 0 0
  let v := g.inputs.getD 1 0
  (!isAnd g.op || (d.getD (26 + k.val) false == (x12.getD u false && d.getD v false || d.getD u false && x12.getD v false))) &&
  (!isOr g.op || (d.getD (26 + k.val) false == (d.getD u false || d.getD v false)))

def wFalse : List Bool := circ.wires (List.ofFn fun (x12 : Fin 26) => Decidable.decide (↑x12 = 0))
def wTrue : List Bool := circ.wires (List.ofFn fun (x12 : Fin 26) => Decidable.decide (↑x12 = 13))

theorem check_all_false : ∀ k : Fin gs.length, checkGateDeriv wFalse dFalse k = true := by decide +kernel
theorem check_all_true : ∀ k : Fin gs.length, checkGateDeriv wTrue dTrue k = true := by decide +kernel

theorem deriv_ok :
    ∀ (x4 : Bool),               ∃ (x5 : ℕ → Bool),                 (∀ x6 < (26 : ℕ), x5 x6 = Decidable.decide (x6 = if x4 = Bool.true then (0 : ℕ) else (13 : ℕ))) ∧                   (∀ (x6 : ℕ) (x7 : PEqualNP.CircuitLowerBounds.Gate) (x8 x9 : ℕ),                       circ.gates[x6]? = Option.some x7 →                         x7.inputs = [x8, x9] →                           have x12 : List Bool := circ.wires (List.ofFn fun (x12 : Fin (26 : ℕ)) => Decidable.decide (↑x12 = if x4 = Bool.true then (13 : ℕ) else (0 : ℕ)));                           (x7.op = PEqualNP.CircuitLowerBounds.GateOp.and → x5 ((26 : ℕ) + x6) = (x12.getD x8 Bool.false && x5 x9 || x5 x8 && x12.getD x9 Bool.false)) ∧ (x7.op = PEqualNP.CircuitLowerBounds.GateOp.or → x5 ((26 : ℕ) + x6) = (x5 x8 || x5 x9))) ∧                     x5 circ.output = Bool.false := by
  intro b
  refine ⟨fun i => (if b then dTrue else dFalse).getD i false, ?_, ?_, ?_⟩
  · intro x6 hx6
    cases b
    · have h : ∀ i : Fin 26, dFalse.getD i.val false = decide (i.val = 13) := by decide +kernel
      simpa using h ⟨x6, hx6⟩
    · have h : ∀ i : Fin 26, dTrue.getD i.val false = decide (i.val = 0) := by decide +kernel
      simpa using h ⟨x6, hx6⟩
  · intro x6 x7 x8 x9 hget hinp
    change gs[x6]? = some x7 at hget
    have hlt : x6 < gs.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
      cases hget
    have hgeq : gs[x6] = x7 := Option.some.inj (by rw [← List.getElem?_eq_getElem hlt]; exact hget)
    cases b
    · have hk := check_all_false ⟨x6, hlt⟩
      unfold checkGateDeriv at hk
      dsimp only at hk
      rw [hgeq, hinp] at hk
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hk
      refine ⟨fun hop => ?_, fun hop => ?_⟩
      · have h1 := hk.1
        rw [hop] at h1
        simp only [isAnd, Bool.true_eq_false, false_or] at h1
        simpa [wFalse] using h1
      · have h2 := hk.2
        rw [hop] at h2
        simp only [isOr, Bool.true_eq_false, false_or] at h2
        simpa using h2
    · have hk := check_all_true ⟨x6, hlt⟩
      unfold checkGateDeriv at hk
      dsimp only at hk
      rw [hgeq, hinp] at hk
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hk
      refine ⟨fun hop => ?_, fun hop => ?_⟩
      · have h1 := hk.1
        rw [hop] at h1
        simp only [isAnd, Bool.true_eq_false, false_or] at h1
        simpa [wTrue] using h1
      · have h2 := hk.2
        rw [hop] at h2
        simp only [isOr, Bool.true_eq_false, false_or] at h2
        simpa using h2
  · cases b <;> decide

end PEqualNP.Outside.L_meta_99198_aux

theorem PEqualNP.Outside.L_meta_99198 : have x1 : Fin (13 : ℕ) → Fin (13 : ℕ) → Prop := fun (x1 x2 : Fin (13 : ℕ)) => x1 = x2 ∨ x1 = x2 + (1 : Fin (13 : ℕ)) ∨ x1 = x2 + (3 : Fin (13 : ℕ)) ∨ x1 = x2 + (9 : Fin (13 : ℕ)); have x2 : (Fin (13 : ℕ) → Bool) → Fin (13 : ℕ) → Bool := fun (x2 : Fin (13 : ℕ) → Bool) (x3 : Fin (13 : ℕ)) => !(x2 x3 || x2 (x3 + (1 : Fin (13 : ℕ))) || x2 (x3 + (3 : Fin (13 : ℕ))) || x2 (x3 + (9 : Fin (13 : ℕ)))); ∃ (x3 : PEqualNP.CircuitLowerBounds.Circuit),   x3.size ≤ (67 : ℕ) ∧     PEqualNP.TopForm.IsAO2 (26 : ℕ) x3 ∧       (∀ x4 ∈ x3.gates, x4.inputs.Nodup) ∧         (∀ (x4 x5 : Fin (13 : ℕ)), x1 x4 x5 → x3.eval (List.ofFn fun (x7 : Fin ((13 : ℕ) + (13 : ℕ))) => Fin.addCases (fun (x8 : Fin (13 : ℕ)) => Decidable.decide (x8 = x4)) (fun (x8 : Fin (13 : ℕ)) => Decidable.decide (x8 = x5)) x7) = Bool.true) ∧           (∀ (x4 : Fin (13 : ℕ) → Bool), (∀ (x5 : Fin (13 : ℕ)), x4 x5 = Bool.false → ∃ (x7 : Fin (13 : ℕ)), x1 x5 x7 ∧ x2 x4 x7 = Bool.true) → x3.eval (List.ofFn fun (x6 : Fin ((13 : ℕ) + (13 : ℕ))) => Fin.addCases x4 (x2 x4) x6) = Bool.false) ∧             ∀ (x4 : Bool),               ∃ (x5 : ℕ → Bool),                 (∀ x6 < (26 : ℕ), x5 x6 = Decidable.decide (x6 = if x4 = Bool.true then (0 : ℕ) else (13 : ℕ))) ∧                   (∀ (x6 : ℕ) (x7 : PEqualNP.CircuitLowerBounds.Gate) (x8 x9 : ℕ),                       x3.gates[x6]? = Option.some x7 →                         x7.inputs = [x8, x9] →                           have x12 : List Bool := x3.wires (List.ofFn fun (x12 : Fin (26 : ℕ)) => Decidable.decide (↑x12 = if x4 = Bool.true then (13 : ℕ) else (0 : ℕ)));                           (x7.op = PEqualNP.CircuitLowerBounds.GateOp.and → x5 ((26 : ℕ) + x6) = (x12.getD x8 Bool.false && x5 x9 || x5 x8 && x12.getD x9 Bool.false)) ∧ (x7.op = PEqualNP.CircuitLowerBounds.GateOp.or → x5 ((26 : ℕ) + x6) = (x5 x8 || x5 x9))) ∧                     x5 x3.output = Bool.false := by
  refine ⟨PEqualNP.Outside.L_meta_99198_aux.circ,
    PEqualNP.Outside.L_meta_99198_aux.circ_size,
    PEqualNP.Outside.L_meta_99198_aux.circ_ao2,
    PEqualNP.Outside.L_meta_99198_aux.circ_nodup,
    PEqualNP.Outside.L_meta_99198_aux.circ_inc,
    fun x4 _ => PEqualNP.Outside.L_meta_99198_aux.eval_anti x4,
    PEqualNP.Outside.L_meta_99198_aux.deriv_ok⟩
