import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99197_aux

open PEqualNP.CircuitLowerBounds

def isAO : GateOp → Bool
  | .and => true
  | .or => true
  | _ => false

theorem isAO_iff (op : GateOp) : isAO op = true ↔ op = GateOp.and ∨ op = GateOp.or := by
  cases op <;> simp [isAO]

def gs : List Gate := [
  ⟨.or, [0, 1]⟩,
  ⟨.or, [14, 3]⟩,
  ⟨.and, [15, 7]⟩,
  ⟨.and, [15, 16]⟩,
  ⟨.and, [7, 17]⟩,
  ⟨.or, [1, 2]⟩,
  ⟨.or, [19, 4]⟩,
  ⟨.and, [20, 8]⟩,
  ⟨.or, [2, 3]⟩,
  ⟨.or, [22, 5]⟩,
  ⟨.and, [23, 9]⟩,
  ⟨.or, [3, 4]⟩,
  ⟨.or, [25, 6]⟩,
  ⟨.and, [26, 10]⟩,
  ⟨.or, [4, 5]⟩,
  ⟨.or, [28, 0]⟩,
  ⟨.and, [29, 11]⟩,
  ⟨.or, [5, 6]⟩,
  ⟨.or, [31, 1]⟩,
  ⟨.and, [32, 12]⟩,
  ⟨.or, [6, 0]⟩,
  ⟨.or, [34, 2]⟩,
  ⟨.and, [35, 13]⟩,
  ⟨.or, [18, 21]⟩,
  ⟨.or, [37, 24]⟩,
  ⟨.or, [38, 27]⟩,
  ⟨.or, [39, 30]⟩,
  ⟨.or, [40, 33]⟩,
  ⟨.or, [41, 36]⟩
]

def circ : Circuit := ⟨gs, 42⟩

theorem circ_size : circ.size ≤ 29 := by decide

theorem wf_all : ∀ idx : Fin gs.length,
    let g := gs[idx.val]
    (isAO g.op &&
     (g.inputs.length == 2) &&
     decide (g.inputs.getD 0 0 ≠ g.inputs.getD 1 0) &&
     decide (g.inputs.getD 0 0 < 14 + idx.val) &&
     decide (g.inputs.getD 1 0 < 14 + idx.val)) = true := by
  decide +kernel

theorem circ_wf :
    ∀ (k : ℕ) (g : Gate), circ.gates[k]? = some g →
      (g.op = GateOp.and ∨ g.op = GateOp.or) ∧
      ∃ (a b : ℕ), g.inputs = [a, b] ∧ a ≠ b ∧ a < 14 + k ∧ b < 14 + k := by
  intro k g hkg
  change gs[k]? = some g at hkg
  have hlt : k < gs.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hkg
    cases hkg
  have hgeq : gs[k] = g := Option.some.inj (by rw [← List.getElem?_eq_getElem hlt]; exact hkg)
  subst hgeq
  have hk := wf_all ⟨k, hlt⟩
  dsimp only at hk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨⟨hop, hlen⟩, hne⟩, ha⟩, hb⟩ := hk
  cases hin : gs[k].inputs with
  | nil => simp [hin] at hlen
  | cons a rest =>
    cases rest with
    | nil => simp [hin] at hlen
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        simp only [hin, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some] at hne ha hb
        exact ⟨(isAO_iff _).mp hop, a, b, rfl, hne, ha, hb⟩
      | cons _ _ => simp [hin] at hlen

theorem line_id (a b c d : Bool) : (d && ((a || b || c) && ((a || b || c) && d))) = ((a || b || c) && d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem circ_eval_iff (x : Fin 14 → Bool) :
    circ.eval (List.ofFn x) = true ↔
      ∃ (p l : Fin 7),
        (p = l ∨ p = l + (1 : Fin 7) ∨ p = l + (3 : Fin 7)) ∧
        x (Fin.castAdd 7 p) = true ∧ x (Fin.natAdd 7 l) = true := by
  have hsimp : circ.eval (List.ofFn x) =
      (((x 0 || x 1 || x 3) && x 7) ||
       ((x 1 || x 2 || x 4) && x 8) ||
       ((x 2 || x 3 || x 5) && x 9) ||
       ((x 3 || x 4 || x 6) && x 10) ||
       ((x 4 || x 5 || x 0) && x 11) ||
       ((x 5 || x 6 || x 1) && x 12) ||
       ((x 6 || x 0 || x 2) && x 13)) := by
    unfold Circuit.eval Circuit.wires circ
    dsimp only [gs]
    have hof : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10, x 11, x 12, x 13] := by
      simp [List.ofFn_succ]
    rw [hof]
    simp only [List.foldl_cons, List.foldl_nil, GateOp.eval, List.map_cons, List.map_nil,
      List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq, Bool.and_true, Bool.or_false,
      List.getD_eq_getElem?_getD, List.cons_append, List.nil_append, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, line_id]
  rw [hsimp]
  constructor
  · intro h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (((((⟨hp, hl⟩ | ⟨hp, hl⟩) | ⟨hp, hl⟩) | ⟨hp, hl⟩) | ⟨hp, hl⟩) | ⟨hp, hl⟩) | ⟨hp, hl⟩
    · rcases hp with (h0 | h1) | h3
      · exact ⟨0, 0, by decide, h0, hl⟩
      · exact ⟨1, 0, by decide, h1, hl⟩
      · exact ⟨3, 0, by decide, h3, hl⟩
    · rcases hp with (h1 | h2) | h4
      · exact ⟨1, 1, by decide, h1, hl⟩
      · exact ⟨2, 1, by decide, h2, hl⟩
      · exact ⟨4, 1, by decide, h4, hl⟩
    · rcases hp with (h2 | h3) | h5
      · exact ⟨2, 2, by decide, h2, hl⟩
      · exact ⟨3, 2, by decide, h3, hl⟩
      · exact ⟨5, 2, by decide, h5, hl⟩
    · rcases hp with (h3 | h4) | h6
      · exact ⟨3, 3, by decide, h3, hl⟩
      · exact ⟨4, 3, by decide, h4, hl⟩
      · exact ⟨6, 3, by decide, h6, hl⟩
    · rcases hp with (h4 | h5) | h0
      · exact ⟨4, 4, by decide, h4, hl⟩
      · exact ⟨5, 4, by decide, h5, hl⟩
      · exact ⟨0, 4, by decide, h0, hl⟩
    · rcases hp with (h5 | h6) | h1
      · exact ⟨5, 5, by decide, h5, hl⟩
      · exact ⟨6, 5, by decide, h6, hl⟩
      · exact ⟨1, 5, by decide, h1, hl⟩
    · rcases hp with (h6 | h0) | h2
      · exact ⟨6, 6, by decide, h6, hl⟩
      · exact ⟨0, 6, by decide, h0, hl⟩
      · exact ⟨2, 6, by decide, h2, hl⟩
  · rintro ⟨p, l, hinc, hp, hl⟩
    fin_cases l <;> fin_cases p <;> simp_all

theorem cone_3_4 : PEqualNP.EdgeOwnership.InCone 14 circ 3 4 := by decide +kernel
theorem cone_4_28 : PEqualNP.EdgeOwnership.InCone 14 circ 4 28 := by decide +kernel
theorem cone_3_28 : PEqualNP.EdgeOwnership.InCone 14 circ 3 28 := by decide +kernel

theorem witness_gates :
    ∃ (x2 x3 : ℕ),
      (PEqualNP.EdgeOwnership.InCone 14 circ x2 x3 ∨ PEqualNP.EdgeOwnership.InCone 14 circ x3 x2) ∧
      (PEqualNP.MetaComplexity.NestedCover.gateAt circ x2).op = GateOp.and ∧
      (14 + x2 = circ.output ∨ PEqualNP.EdgeOwnership.InCone 14 circ x2 (circ.output - 14)) ∧
      PEqualNP.EdgeOwnership.gateVal 14 circ x2 (PEqualNP.EdgeOwnership.pairInput (0 : Fin 14) (7 : Fin 14)) = true ∧
      (∀ x4 : Fin 2, PEqualNP.CleanedNonEdge.wireVal 14 circ (PEqualNP.TopForm.opnd circ x2 x4) (PEqualNP.EdgeOwnership.pairInput (0 : Fin 14) (0 : Fin 14)) = false) ∧
      (PEqualNP.MetaComplexity.NestedCover.gateAt circ x3).op = GateOp.and ∧
      (14 + x3 = circ.output ∨ PEqualNP.EdgeOwnership.InCone 14 circ x3 (circ.output - 14)) ∧
      PEqualNP.EdgeOwnership.gateVal 14 circ x3 (PEqualNP.EdgeOwnership.pairInput (0 : Fin 14) (7 : Fin 14)) = true ∧
      (∀ x4 : Fin 2, PEqualNP.CleanedNonEdge.wireVal 14 circ (PEqualNP.TopForm.opnd circ x3 x4) (PEqualNP.EdgeOwnership.pairInput (7 : Fin 14) (7 : Fin 14)) = false) :=
  ⟨4, 3, Or.inr cone_3_4, rfl, Or.inr cone_4_28, by decide +kernel, by decide +kernel, rfl, Or.inr cone_3_28, by decide +kernel, by decide +kernel⟩

end PEqualNP.Outside.L_meta_99197_aux

theorem PEqualNP.Outside.L_meta_99197 : ∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit), x1.size ≤ (29 : ℕ) ∧ (∀ (x2 : ℕ) (x3 : PEqualNP.CircuitLowerBounds.Gate), x1.gates[x2]? = Option.some x3 → (x3.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ x3.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ ∃ (x5 : ℕ) (x6 : ℕ), x3.inputs = [x5, x6] ∧ x5 ≠ x6 ∧ x5 < (14 : ℕ) + x2 ∧ x6 < (14 : ℕ) + x2) ∧ (∀ (x2 : Fin (14 : ℕ) → Bool), x1.eval (List.ofFn x2) = Bool.true ↔ ∃ (x3 : Fin (7 : ℕ)) (x4 : Fin (7 : ℕ)), (x3 = x4 ∨ x3 = x4 + (1 : Fin (7 : ℕ)) ∨ x3 = x4 + (3 : Fin (7 : ℕ))) ∧ x2 (Fin.castAdd (7 : ℕ) x3) = Bool.true ∧ x2 (Fin.natAdd (7 : ℕ) x4) = Bool.true) ∧ ∃ (x2 : ℕ) (x3 : ℕ), (PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 x2 x3 ∨ PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 x3 x2) ∧ (PEqualNP.MetaComplexity.NestedCover.gateAt x1 x2).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ ((14 : ℕ) + x2 = x1.output ∨ PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 x2 (x1.output - (14 : ℕ))) ∧ PEqualNP.EdgeOwnership.gateVal (14 : ℕ) x1 x2 (PEqualNP.EdgeOwnership.pairInput (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ))) = Bool.true ∧ (∀ (x4 : Fin (2 : ℕ)), PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1 (PEqualNP.TopForm.opnd x1 x2 x4) (PEqualNP.EdgeOwnership.pairInput (0 : Fin (14 : ℕ)) (0 : Fin (14 : ℕ))) = Bool.false) ∧ (PEqualNP.MetaComplexity.NestedCover.gateAt x1 x3).op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ ((14 : ℕ) + x3 = x1.output ∨ PEqualNP.EdgeOwnership.InCone (14 : ℕ) x1 x3 (x1.output - (14 : ℕ))) ∧ PEqualNP.EdgeOwnership.gateVal (14 : ℕ) x1 x3 (PEqualNP.EdgeOwnership.pairInput (0 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ))) = Bool.true ∧ ∀ (x4 : Fin (2 : ℕ)), PEqualNP.CleanedNonEdge.wireVal (14 : ℕ) x1 (PEqualNP.TopForm.opnd x1 x3 x4) (PEqualNP.EdgeOwnership.pairInput (7 : Fin (14 : ℕ)) (7 : Fin (14 : ℕ))) = Bool.false :=
  ⟨PEqualNP.Outside.L_meta_99197_aux.circ,
   PEqualNP.Outside.L_meta_99197_aux.circ_size,
   PEqualNP.Outside.L_meta_99197_aux.circ_wf,
   PEqualNP.Outside.L_meta_99197_aux.circ_eval_iff,
   PEqualNP.Outside.L_meta_99197_aux.witness_gates⟩
