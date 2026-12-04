import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_15309 :
    let e1f : (Fin 9 → ZMod 3) → ZMod 3 := fun c => (Finset.univ : Finset (Fin 9)).sum c;
    let e2f : (Fin 9 → ZMod 3) → ZMod 3 := fun c => (Finset.univ : Finset (Fin 9)).sum (fun i =>
      (Finset.univ.filter (fun j : Fin 9 => i < j)).sum (fun j => c i * c j));
    let e3f : (Fin 9 → ZMod 3) → ZMod 3 := fun c => (Finset.univ : Finset (Fin 9)).sum (fun i =>
      (Finset.univ.filter (fun j : Fin 9 => i < j)).sum (fun j =>
        (Finset.univ.filter (fun k : Fin 9 => j < k)).sum (fun k => c i * c j * c k)));
    let e4f : (Fin 9 → ZMod 3) → ZMod 3 := fun c => (Finset.univ : Finset (Fin 9)).sum (fun i =>
      (Finset.univ.filter (fun j : Fin 9 => i < j)).sum (fun j =>
        (Finset.univ.filter (fun k : Fin 9 => j < k)).sum (fun k =>
          (Finset.univ.filter (fun l : Fin 9 => k < l)).sum (fun l => c i * c j * c k * c l))));
    (∀ c : Fin 9 → ZMod 3,
      (∀ k : ZMod 3, (Finset.univ.filter (fun i : Fin 9 => c i = k)).card ≤ 4) →
      e4f c + e1f c * e3f c - e2f c * e2f c - e2f c = 0) ∧
    (∀ c : Fin 9 → ZMod 3, (∀ i : Fin 9, c i ≠ c (i + 1)) →
      (∀ k : ZMod 3, (Finset.univ.filter (fun i : Fin 9 => c i = k)).card ≤ 4) ∧
      e4f c + e1f c * e3f c - e2f c * e2f c - e2f c = 0) ∧
    (let w : Fin 9 → ZMod 3 := fun i => if i.val < 5 then 0 else if i.val < 7 then 1 else 2;
     (Finset.univ.filter (fun i : Fin 9 => w i = 0)).card = 5 ∧
     e4f w + e1f w * e3f w - e2f w * e2f w - e2f w = 2) := by
  decide +kernel
