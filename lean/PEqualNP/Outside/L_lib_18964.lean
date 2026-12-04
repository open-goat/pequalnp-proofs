import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_18964 :
  ∀ (c : Fin 5 → Fin 3),
    ∃ (ι : Fin 4 ↪ Fin 5),
      (∃ a : Fin 3, 3 ≤ ((Finset.univ : Finset (Fin 4)).filter (fun i => c (ι i) = a)).card) ∨
      (∀ a : Fin 3, ∃ i : Fin 4, c (ι i) = a) := by
  first
  | (decide +kernel; done)
  | (intros; ring; done)
  | (norm_num; done)
  | (simp; done)
  | (intros; omega; done)
  | (rfl; done)
