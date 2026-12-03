import Mathlib

set_option maxRecDepth 4096 in
theorem PEqualNP.Outside.L_lib_7550 :
    let N : Fin 3 → Finset (Fin 3) := fun v => (Finset.univ : Finset (Fin 3)).erase v;
    let α : Fin 3 → Fin 3 → ℚ := fun u v =>
      if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then (-1 : ℚ) else (2 : ℚ);
    let x : Fin 3 → ℚ := fun v => if v = 0 then (2 : ℚ) else (-1 : ℚ);
    let y : Fin 3 → ℚ := fun v =>
      if v = 0 then (0 : ℚ) else if v = 1 then (1 : ℚ) else (-1 : ℚ);
    let wbh : (Fin 3 → ℚ) → Fin 3 → ℚ := fun f u =>
      (1 + (N u).sum (fun v => (α u v) ^ 2 / ((3 : ℚ) ^ 2 - (α u v) ^ 2))) * f u +
      (N u).sum (fun v => ((3 : ℚ) * α u v / ((3 : ℚ) ^ 2 - (α u v) ^ 2)) * f v);
    let wQuad : ℚ := (Finset.univ : Finset (Fin 3)).sum
      (fun u => x u * wbh x u + 3 * (y u * wbh y u));
    let uQuad : ℚ := 4 * (3 : ℚ) + 2 * (6 : ℚ) * ((2 - (3 : ℚ)) / ((3 : ℚ) ^ 2 - 1));
    (∀ u v, α u v = α v u) ∧
    (∀ u v, v ∈ N u → -(3 : ℚ) < α u v ∧ α u v < (3 : ℚ)) ∧
    (Finset.univ : Finset (Fin 3)).sum (fun u => (N u).sum (fun v => α u v)) = 6 ∧
    uQuad = (21 : ℚ) / 2 ∧
    wQuad = (177 : ℚ) / 10 ∧
    wQuad - uQuad = (36 : ℚ) / 5 ∧
    uQuad < wQuad := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    fin_cases u <;> fin_cases v <;> decide
  · intro u v _
    fin_cases u <;> fin_cases v <;> decide
  · have h0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by
      ext i
      fin_cases i <;> decide
    have h1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by
      ext i
      fin_cases i <;> decide
    have h2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by
      ext i
      fin_cases i <;> decide
    simp only [Fin.sum_univ_three, h0, h1, h2,
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    norm_num [show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
