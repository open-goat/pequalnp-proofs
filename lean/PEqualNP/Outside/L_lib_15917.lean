import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_15917 :
  ∀ c : Fin 9 → ZMod 3,
    (∀ k : ZMod 3, (Finset.univ.filter (fun i : Fin 9 => c i = k)).card ≤ 3) →
    let e1 : ZMod 3 := (Finset.univ : Finset (Fin 9)).sum c;
    let p2 : ZMod 3 := (Finset.univ : Finset (Fin 9)).sum (fun i => c i * c i);
    let e2 : ZMod 3 := (Finset.univ : Finset (Fin 9)).sum (fun i =>
      (Finset.univ.filter (fun j : Fin 9 => i < j)).sum (fun j => c i * c j));
    let e3 : ZMod 3 := (Finset.univ : Finset (Fin 9)).sum (fun i =>
      (Finset.univ.filter (fun j : Fin 9 => i < j)).sum (fun j =>
        (Finset.univ.filter (fun k : Fin 9 => j < k)).sum (fun k => c i * c j * c k)));
    (∀ k : ZMod 3, (Finset.univ.filter (fun i : Fin 9 => c i = k)).card = 3) ∧
    (Finset.univ : Finset (Fin 9)).prod (fun i => Polynomial.X - Polynomial.C (c i)) =
      (Polynomial.X : Polynomial (ZMod 3)) ^ 9 - Polynomial.X ^ 3 ∧
    e1 = 0 ∧ p2 = 0 ∧ e2 = 0 ∧ e3 = 0 := by
  first
  | (decide +kernel; done)
  | (intros; ring; done)
  | (norm_num; done)
  | (simp; done)
  | (intros; omega; done)
  | (rfl; done)
