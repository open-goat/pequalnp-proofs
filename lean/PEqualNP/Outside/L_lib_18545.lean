import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18545 :
    let edot : (ℤ × ℤ) → (ℤ × ℤ) → ℤ := fun p q => p.1 * q.1 + 3 * p.2 * q.2;
    let u : ℤ × ℤ := (2, 0);
    let anti : ℤ × ℤ := (-2, 0);
    let val : ℤ × ℤ := (-1, 1);
    let half : ℤ × ℤ := (1, 1);
    (edot u u = 4 ∧ edot anti anti = 4 ∧ edot val val = 4 ∧ edot half half = 4 ∧
      edot u anti = -4 ∧ edot u val = -2 ∧ edot u half = 2 ∧
      edot u anti + edot u half = edot u val ∧
      3 * edot u anti + edot u u = 4 * edot u val) ∧
    (∀ d : ℕ, 4 ≤ d →
      let w : Fin d → ℤ × ℤ := fun i => if i.val = 0 then u else if i.val < 4 then anti else val;
      (∀ i : Fin d, edot (w i) (w i) = 4) ∧
      (∃ i : Fin d, w i = u) ∧
      (Finset.univ : Finset (Fin d)).sum (fun i => edot u (w i)) + 2 * (d : ℤ) = 0) := by
  decide +kernel
