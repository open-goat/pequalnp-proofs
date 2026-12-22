import Mathlib

theorem OG.S00460d3d70a8aa88efadd83313fd1488 : let I := Fin 3; let M := I → I → ℤ; let s := fun (E : M) (x y : I → ℤ) ↦ ∑ i : I, ∑ j : I, E i j * (x i * y j); ∀ (L R C D E : M) (a b : ℤ), (∀ x y : I → ℤ, s E (fun i ↦ ∑ u : I, L i u * x u) (fun j ↦ ∑ v : I, y v * R v j) = a*s C x y + b*s D x y) → ∀ u v : I, (∑ i : I, ∑ j : I, E i j * L i u * R v j) = a*C u v + b*D u v := by
  intro I M s
  have sdef : ∀ (E : M) (x y : I → ℤ), s E x y = ∑ i : I, ∑ j : I, E i j * (x i * y j) :=
    fun E x y => rfl
  intro L R C D E a b hyp u v
  have sL : ∀ (L : M) (p i : I),
      (∑ q : I, L i q * (if q = p then (1 : ℤ) else 0)) = L i p := by
    intro L p i
    simp [Finset.sum_ite_eq']
  have sR : ∀ (R : M) (p j : I),
      (∑ q : I, (if q = p then (1 : ℤ) else 0) * R q j) = R p j := by
    intro R p j
    simp [Finset.sum_ite_eq']
  have basis : ∀ (F : M) (u v : I),
      (∑ i : I, ∑ j : I,
        F i j * ((if i = u then (1 : ℤ) else 0) * (if j = v then (1 : ℤ) else 0))) = F u v := by
    intro F u v
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single v]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    · intro b _ hb
      simp [hb]
    · simp
  have h := hyp (fun i : I => if i = u then (1 : ℤ) else 0)
    (fun j : I => if j = v then (1 : ℤ) else 0)
  simp only [sdef] at h
  simp only [sL L u, sR R v, basis C u v, basis D u v] at h
  have heq : (∑ i : I, ∑ j : I, E i j * L i u * R v j)
      = ∑ i : I, ∑ j : I, E i j * (L i u * R v j) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_assoc]
  rw [heq]
  exact h
