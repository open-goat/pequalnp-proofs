import PEqualNP.Defs

theorem PEqualNP.Outside.R_meta_17233_1
    (hTouch :
      ∀ (x1 x2 : Fin (14 : ℕ)) (x3 : PEqualNP.CircuitLowerBounds.Circuit),
        (x1.val = (0 : ℕ) ∨ x1.val = (7 : ℕ) ∨ x2.val = (0 : ℕ) ∨ x2.val = (7 : ℕ)) →
        x1 ≠ x2 →
        Nat.testBit (365118556550 : ℕ) ((14 : ℕ) * Min.min ↑x1 ↑x2 + Max.max ↑x1 ↑x2) = Bool.true →
        ¬(Min.min ↑x1 ↑x2 = (0 : ℕ) ∧ Max.max ↑x1 ↑x2 = (7 : ℕ)) →
        x3.size ≤ (26 : ℕ) →
        PEqualNP.TopForm.IsAO2 (15 : ℕ) x3 →
        (∀ x9 < x3.size, PEqualNP.TopForm.opnd x3 x9 (0 : Fin (2 : ℕ)) ≠ PEqualNP.TopForm.opnd x3 x9 (1 : Fin (2 : ℕ))) →
        (∀ (x10 : Fin (14 : ℕ) → Bool), x3.eval (List.ofFn x10 ++ [x10 x1 || x10 x2]) = Bool.true ↔
          ∃ (x11 : Fin (7 : ℕ)) (x12 : Fin (7 : ℕ)), (x11 = x12 ∨ x11 = x12 + (1 : Fin (7 : ℕ)) ∨ x11 = x12 + (3 : Fin (7 : ℕ))) ∧
            x10 (Fin.castAdd (7 : ℕ) x11) = Bool.true ∧ x10 (Fin.natAdd (7 : ℕ) x12) = Bool.true) →
        ∃ (x11 : Bool), ((PEqualNP.ReadK.linearParts x3 (fun (x12 : ℕ) => (x12 == if x11 = Bool.true then (7 : ℕ) else (0 : ℕ)) || x12 == (14 : ℕ) && ((↑x1 == if x11 = Bool.true then (7 : ℕ) else (0 : ℕ)) || ↑x2 == if x11 = Bool.true then (7 : ℕ) else (0 : ℕ))) (List.map (fun (x12 : ℕ) => x12 == (0 : ℕ) || x12 == (7 : ℕ)) (List.range (14 : ℕ)) ++ [Bool.true])).getD x3.output (Bool.false, Bool.false)).2 = Bool.true)
    (hDisjoint :
      ∀ (x1 x2 : Fin (14 : ℕ)) (x3 : PEqualNP.CircuitLowerBounds.Circuit),
        x1.val ≠ (0 : ℕ) → x1.val ≠ (7 : ℕ) → x2.val ≠ (0 : ℕ) → x2.val ≠ (7 : ℕ) →
        x1 ≠ x2 →
        Nat.testBit (365118556550 : ℕ) ((14 : ℕ) * Min.min ↑x1 ↑x2 + Max.max ↑x1 ↑x2) = Bool.true →
        x3.size ≤ (26 : ℕ) →
        PEqualNP.TopForm.IsAO2 (15 : ℕ) x3 →
        (∀ x9 < x3.size, PEqualNP.TopForm.opnd x3 x9 (0 : Fin (2 : ℕ)) ≠ PEqualNP.TopForm.opnd x3 x9 (1 : Fin (2 : ℕ))) →
        (∀ (x10 : Fin (14 : ℕ) → Bool), x3.eval (List.ofFn x10 ++ [x10 x1 || x10 x2]) = Bool.true ↔
          ∃ (x11 : Fin (7 : ℕ)) (x12 : Fin (7 : ℕ)), (x11 = x12 ∨ x11 = x12 + (1 : Fin (7 : ℕ)) ∨ x11 = x12 + (3 : Fin (7 : ℕ))) ∧
            x10 (Fin.castAdd (7 : ℕ) x11) = Bool.true ∧ x10 (Fin.natAdd (7 : ℕ) x12) = Bool.true) →
        ∃ (x11 : Bool), ((PEqualNP.ReadK.linearParts x3 (fun (x12 : ℕ) => x12 == if x11 = Bool.true then (7 : ℕ) else (0 : ℕ)) (List.map (fun (x12 : ℕ) => x12 == (0 : ℕ) || x12 == (7 : ℕ)) (List.range (14 : ℕ)) ++ [Bool.false])).getD x3.output (Bool.false, Bool.false)).2 = Bool.true) :
    ∀ (x1 x2 : Fin (14 : ℕ)) (x3 : PEqualNP.CircuitLowerBounds.Circuit), x1 ≠ x2 → Nat.testBit (365118556550 : ℕ) ((14 : ℕ) * Min.min ↑x1 ↑x2 + Max.max ↑x1 ↑x2) = Bool.true → ¬(Min.min ↑x1 ↑x2 = (0 : ℕ) ∧ Max.max ↑x1 ↑x2 = (7 : ℕ)) → x3.size ≤ (26 : ℕ) → PEqualNP.TopForm.IsAO2 (15 : ℕ) x3 → (∀ x9 < x3.size, PEqualNP.TopForm.opnd x3 x9 (0 : Fin (2 : ℕ)) ≠ PEqualNP.TopForm.opnd x3 x9 (1 : Fin (2 : ℕ))) → (∀ (x10 : Fin (14 : ℕ) → Bool), x3.eval (List.ofFn x10 ++ [x10 x1 || x10 x2]) = Bool.true ↔ ∃ (x11 : Fin (7 : ℕ)) (x12 : Fin (7 : ℕ)), (x11 = x12 ∨ x11 = x12 + (1 : Fin (7 : ℕ)) ∨ x11 = x12 + (3 : Fin (7 : ℕ))) ∧ x10 (Fin.castAdd (7 : ℕ) x11) = Bool.true ∧ x10 (Fin.natAdd (7 : ℕ) x12) = Bool.true) → ∃ (x11 : Bool), ((PEqualNP.ReadK.linearParts x3 (fun (x12 : ℕ) => (x12 == if x11 = Bool.true then (7 : ℕ) else (0 : ℕ)) || x12 == (14 : ℕ) && ((↑x1 == if x11 = Bool.true then (7 : ℕ) else (0 : ℕ)) || ↑x2 == if x11 = Bool.true then (7 : ℕ) else (0 : ℕ))) (List.map (fun (x12 : ℕ) => x12 == (0 : ℕ) || x12 == (7 : ℕ)) (List.range (14 : ℕ)) ++ [↑x1 == (0 : ℕ) || ↑x1 == (7 : ℕ) || (↑x2 == (0 : ℕ) || ↑x2 == (7 : ℕ))])).getD x3.output (Bool.false, Bool.false)).2 = Bool.true := by
  intro x1 x2 x3 hne hbit hnot07 hsz hAO hdist hEval
  by_cases ht : x1.val = (0 : ℕ) ∨ x1.val = (7 : ℕ) ∨ x2.val = (0 : ℕ) ∨ x2.val = (7 : ℕ)
  · have hbool : (↑x1 == (0 : ℕ) || ↑x1 == (7 : ℕ) || (↑x2 == (0 : ℕ) || ↑x2 == (7 : ℕ))) = Bool.true := by
      rcases ht with h | h | h | h <;> simp [h]
    rw [hbool]
    exact hTouch x1 x2 x3 ht hne hbit hnot07 hsz hAO hdist hEval
  · push_neg at ht
    rcases ht with ⟨h10, h17, h20, h27⟩
    have hbool : (↑x1 == (0 : ℕ) || ↑x1 == (7 : ℕ) || (↑x2 == (0 : ℕ) || ↑x2 == (7 : ℕ))) = Bool.false := by
      simp [beq_eq_false_iff_ne.mpr h10, beq_eq_false_iff_ne.mpr h17,
            beq_eq_false_iff_ne.mpr h20, beq_eq_false_iff_ne.mpr h27]
    rw [hbool]
    obtain ⟨b, hb⟩ := hDisjoint x1 x2 x3 h10 h17 h20 h27 hne hbit hsz hAO hdist hEval
    refine ⟨b, ?_⟩
    have hfun : (fun (x12 : ℕ) => (x12 == if b = Bool.true then (7 : ℕ) else (0 : ℕ)) ||
        x12 == (14 : ℕ) && ((↑x1 == if b = Bool.true then (7 : ℕ) else (0 : ℕ)) ||
                            ↑x2 == if b = Bool.true then (7 : ℕ) else (0 : ℕ))) =
        (fun (x12 : ℕ) => x12 == if b = Bool.true then (7 : ℕ) else (0 : ℕ)) := by
      funext x12
      cases b <;> simp [beq_eq_false_iff_ne.mpr h10, beq_eq_false_iff_ne.mpr h17,
                        beq_eq_false_iff_ne.mpr h20, beq_eq_false_iff_ne.mpr h27]
    rw [hfun]
    exact hb

