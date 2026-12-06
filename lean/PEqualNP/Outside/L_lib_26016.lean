import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.L_lib_26016

def litv (A : ℕ → Bool) (l : ℕ) : Bool := A (l / 2) != (l % 2 == 1)

def naeB (A : ℕ → Bool) (cl : List ℕ) : Bool :=
  cl.any (fun a => cl.any (fun b => litv A a != litv A b))

theorem naeB_sound (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ)
    (h : naeB A (F.getD c []) = true) :
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1)) := by
  generalize F.getD c [] = cl at h ⊢
  simp only [naeB, List.any_eq_true] at h
  obtain ⟨a, ha, b, hb, hab⟩ := h
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hb
  refine ⟨p, hp, q, hq, ?_⟩
  rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hq]
  exact bne_iff_ne.mp hab

def valO (ρ : List (ℕ × Bool)) (l : ℕ) : Option Bool :=
  (ρ.lookup (l / 2)).map (fun b => b != (l % 2 == 1))

def leafOk (F : List (List ℕ)) (ρ : List (ℕ × Bool)) (c : ℕ) : Bool :=
  decide (c < F.length) &&
  (match F.getD c [] with
   | [] => false
   | l0 :: rest => (valO ρ l0).isSome && (l0 :: rest).all (fun l => valO ρ l == valO ρ l0))

inductive T where
  | leaf (c : ℕ)
  | node (x : ℕ) (t0 t1 : T)

def chk (F : List (List ℕ)) : List (ℕ × Bool) → T → Bool
  | ρ, .leaf c => leafOk F ρ c
  | ρ, .node x t0 t1 => chk F ((x, false) :: ρ) t0 && chk F ((x, true) :: ρ) t1

def Agree (ρ : List (ℕ × Bool)) (A : ℕ → Bool) : Prop :=
  ∀ x b, ρ.lookup x = some b → A x = b

theorem valO_agree {ρ : List (ℕ × Bool)} {A : ℕ → Bool} (h : Agree ρ A) (l : ℕ) (b : Bool)
    (hv : valO ρ l = some b) : litv A l = b := by
  unfold valO at hv
  cases hl : ρ.lookup (l / 2) with
  | none => simp [hl] at hv
  | some a =>
    simp [hl] at hv
    have := h _ _ hl
    simp [litv, this, ← hv]

theorem leaf_sound (F : List (List ℕ)) (ρ : List (ℕ × Bool)) (A : ℕ → Bool) (c : ℕ)
    (hA : Agree ρ A) (hl : leafOk F ρ c = true) :
    ¬ (∀ c : ℕ, c < F.length →
      ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))) := by
  intro hall
  unfold leafOk at hl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨hc, hm⟩ := hl
  obtain ⟨p, hp, q, hq, hne⟩ := hall c hc
  generalize F.getD c [] = cl at hm hp hq hne
  match cl, hm with
  | l0 :: rest, hm =>
    simp only [Bool.and_eq_true, Option.isSome_iff_exists, List.all_eq_true, beq_iff_eq] at hm
    obtain ⟨⟨b, hb⟩, hall'⟩ := hm
    have key : ∀ l ∈ l0 :: rest, litv A l = b := fun l hl =>
      valO_agree hA l b ((hall' l hl).trans hb)
    apply hne
    rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hq]
    have e1 := key _ (List.getElem_mem hp)
    have e2 := key _ (List.getElem_mem hq)
    simp only [litv] at e1 e2
    rw [e1, e2]

theorem chk_sound (F : List (List ℕ)) (t : T) : ∀ (ρ : List (ℕ × Bool)) (A : ℕ → Bool),
    Agree ρ A → chk F ρ t = true →
    ¬ (∀ c : ℕ, c < F.length →
      ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))) := by
  induction t with
  | leaf c => intro ρ A hA h; exact leaf_sound F ρ A c hA h
  | node x t0 t1 ih0 ih1 =>
    intro ρ A hA h
    simp only [chk, Bool.and_eq_true] at h
    have ag : ∀ v, A x = v → Agree ((x, v) :: ρ) A := by
      intro v hv y b hy
      by_cases hyx : y = x
      · subst hyx
        simp [List.lookup] at hy
        rw [hv, hy]
      · have hb : (y == x) = false := by simpa using hyx
        simp [List.lookup, hb] at hy
        exact hA y b hy
    cases hx : A x with
    | false => exact ih0 _ A (ag false hx) h.1
    | true => exact ih1 _ A (ag true hx) h.2

def tree : T :=
  (.node 6 (.node 7 (.node 10 (.node 11 (.leaf 4) (.node 4 (.node 2 (.node 8 (.node 3 (.node 5 (.leaf 1) (.node 9 (.leaf 12) (.node 12 (.node 1 (.leaf 10) (.node 0 (.node 14 (.leaf 8) (.leaf 15)) (.leaf 0))) (.node 15 (.leaf 11) (.leaf 9))))) (.leaf 7)) (.node 9 (.leaf 3) (.node 12 (.node 1 (.leaf 10) (.node 0 (.node 14 (.leaf 8) (.leaf 15)) (.leaf 0))) (.leaf 5)))) (.leaf 13)) (.node 12 (.node 1 (.leaf 10) (.node 2 (.node 0 (.node 14 (.node 9 (.node 8 (.leaf 12) (.leaf 3)) (.leaf 8)) (.leaf 15)) (.leaf 0)) (.node 8 (.leaf 5) (.node 9 (.leaf 3) (.node 3 (.leaf 7) (.node 5 (.node 13 (.leaf 6) (.node 16 (.leaf 14) (.leaf 16))) (.leaf 1))))))) (.node 15 (.leaf 11) (.leaf 9))))) (.leaf 17)) (.node 4 (.node 2 (.node 8 (.node 3 (.node 5 (.leaf 1) (.node 13 (.node 16 (.leaf 16) (.leaf 14)) (.leaf 6))) (.leaf 7)) (.node 9 (.leaf 3) (.leaf 12))) (.leaf 13)) (.leaf 2))) (.node 7 (.node 4 (.leaf 2) (.node 2 (.leaf 13) (.node 8 (.node 9 (.leaf 12) (.leaf 3)) (.node 3 (.leaf 7) (.node 5 (.node 13 (.leaf 6) (.node 16 (.leaf 14) (.leaf 16))) (.leaf 1)))))) (.node 10 (.leaf 17) (.node 11 (.node 4 (.node 12 (.node 15 (.leaf 9) (.leaf 11)) (.node 1 (.node 2 (.node 8 (.node 9 (.node 3 (.node 5 (.leaf 1) (.node 13 (.node 16 (.leaf 16) (.leaf 14)) (.leaf 6))) (.leaf 7)) (.leaf 3)) (.leaf 5)) (.node 0 (.leaf 0) (.node 14 (.leaf 15) (.node 9 (.leaf 8) (.node 8 (.leaf 3) (.leaf 12)))))) (.leaf 10))) (.node 2 (.leaf 13) (.node 8 (.node 9 (.node 12 (.leaf 5) (.node 1 (.node 0 (.leaf 0) (.node 14 (.leaf 15) (.leaf 8))) (.leaf 10))) (.leaf 3)) (.node 3 (.leaf 7) (.node 5 (.node 9 (.node 12 (.node 15 (.leaf 9) (.leaf 11)) (.node 1 (.node 0 (.leaf 0) (.node 14 (.leaf 15) (.leaf 8))) (.leaf 10))) (.leaf 12)) (.leaf 1)))))) (.leaf 4)))))
end PEqualNP.Outside.L_lib_26016


theorem PEqualNP.Outside.L_lib_26016 : ∀ (Cl : List (List ℕ)),
  Cl = [[1, 3, 4], [6, 8, 10], [13, 14, 8], [13, 16, 19], [13, 21, 23], [16, 5, 24], [27, 11, 15], [4, 16, 7], [29, 18, 1], [24, 30, 22], [25, 15, 3], [31, 22, 24], [19, 15, 17], [8, 12, 5], [27, 9, 32], [1, 21, 28], [32, 11, 26], [20, 15, 13]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  bad Cl := by

  intro Cl hCl naeL bad
  subst hCl
  rintro ⟨A, hA⟩
  exact PEqualNP.Outside.L_lib_26016.chk_sound _ PEqualNP.Outside.L_lib_26016.tree [] A (by intro x b h; simp at h) (by decide +kernel) hA
