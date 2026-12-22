import Mathlib

theorem OG.Sf8c26bccf16b6a4d17ec76876b5748fe : let I := Fin 3; let V := I → ℤ; ∀ (C : I → I → ℤ) (u v y : V), let S := fun x : V => ∑ i : I, ∑ j : I, C i j * x i * y j; ∀ t : ℤ, S (fun i => u i + t * v i) = S u + t * S v := by
  intro I V C u v y S t
  simp only [show ∀ x : V, S x = ∑ i : I, ∑ j : I, C i j * x i * y j from fun x => rfl]
  have himp : ∀ i : I, ∀ j : I,
      C i j * (u i + t * v i) * y j = C i j * u i * y j + t * (C i j * v i * y j) := by
    intro i j
    ring
  simp only [himp, Finset.sum_add_distrib, Finset.mul_sum]
