import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.L_lib_26024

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

def F0 : List (List ℕ) := [[0, 3, 5], [7, 9, 11], [13, 14, 0], [16, 18, 20], [22, 24, 27], [28, 30, 32], [0, 35, 10], [37, 38, 1], [27, 40, 38], [43, 45, 46], [29, 41, 18], [48, 18, 50], [44, 52, 15], [52, 31, 18], [53, 55, 57], [59, 6, 40], [47, 55, 60], [63, 65, 35], [61, 50, 67], [68, 70, 73], [33, 37, 72], [74, 16, 18], [57, 28, 53], [77, 42, 73], [77, 50, 78], [63, 13, 19], [56, 21, 34], [53, 70, 30], [11, 75, 79], [40, 53, 68], [43, 80, 14], [47, 31, 73], [82, 85, 45], [47, 87, 89], [91, 6, 0], [48, 27, 84], [36, 47, 45], [53, 92, 51], [94, 21, 51], [0, 4, 35], [59, 5, 17], [57, 5, 95], [19, 90, 75], [60, 45, 22], [11, 80, 23], [29, 96, 88], [86, 4, 48], [36, 56, 44], [32, 41, 95], [77, 75, 57], [18, 56, 61], [25, 2, 12], [67, 60, 99], [31, 39, 1], [25, 11, 73], [0, 40, 100], [91, 18, 100], [89, 99, 22], [53, 101, 82], [100, 77, 52], [94, 92, 1], [94, 69, 48], [80, 22, 41], [50, 0, 81], [60, 1, 37], [58, 21, 82], [26, 12, 96], [6, 90, 68], [56, 96, 9], [17, 37, 0], [46, 58, 30], [64, 28, 46], [7, 19, 5]]

def tree0 : T := (.node 0 (.node 18 (.node 19 (.node 15 (.leaf 53) (.node 30 (.node 23 (.node 9 (.node 26 (.leaf 13) (.node 20 (.node 13 (.node 34 (.leaf 29) (.node 50 (.leaf 55) (.node 41 (.leaf 58) (.node 38 (.leaf 59) (.node 25 (.node 24 (.leaf 11) (.node 39 (.leaf 24) (.node 42 (.node 22 (.leaf 32) (.node 21 (.node 7 (.leaf 12) (.node 36 (.node 35 (.node 40 (.node 11 (.leaf 43) (.node 12 (.node 5 (.leaf 54) (.leaf 44)) (.leaf 4))) (.leaf 30)) (.leaf 19)) (.leaf 23))) (.leaf 9))) (.leaf 35)))) (.node 33 (.leaf 18) (.node 46 (.leaf 37) (.node 49 (.node 47 (.node 10 (.node 8 (.leaf 3) (.node 16 (.node 36 (.node 35 (.node 24 (.leaf 61) (.node 42 (.node 22 (.leaf 32) (.node 21 (.node 7 (.leaf 12) (.node 40 (.node 11 (.leaf 43) (.node 12 (.node 5 (.leaf 54) (.leaf 44)) (.leaf 4))) (.leaf 30))) (.leaf 9))) (.leaf 35))) (.leaf 19)) (.leaf 20)) (.leaf 48))) (.leaf 38)) (.leaf 60)) (.leaf 52))))))))) (.leaf 8)) (.node 14 (.node 28 (.node 22 (.leaf 47) (.node 21 (.node 7 (.leaf 12) (.node 40 (.node 11 (.leaf 43) (.node 5 (.node 17 (.node 10 (.node 8 (.leaf 3) (.node 32 (.leaf 71) (.node 2 (.node 47 (.leaf 41) (.node 25 (.leaf 38) (.node 33 (.leaf 18) (.node 46 (.leaf 37) (.leaf 60))))) (.node 1 (.node 29 (.node 3 (.node 4 (.leaf 1) (.node 45 (.node 34 (.leaf 67) (.node 48 (.leaf 68) (.node 44 (.node 43 (.leaf 33) (.node 24 (.node 25 (.leaf 11) (.node 33 (.leaf 18) (.node 46 (.leaf 37) (.node 49 (.leaf 57) (.leaf 52))))) (.leaf 46))) (.leaf 45)))) (.leaf 34))) (.leaf 15)) (.leaf 40)) (.leaf 0))))) (.leaf 26)) (.leaf 6)) (.leaf 44))) (.leaf 30))) (.leaf 9))) (.leaf 22)) (.leaf 10)))) (.node 28 (.node 22 (.leaf 47) (.node 21 (.node 11 (.leaf 43) (.node 26 (.node 27 (.leaf 14) (.node 14 (.node 20 (.leaf 10) (.node 35 (.node 34 (.node 36 (.node 32 (.leaf 71) (.node 2 (.node 17 (.node 10 (.node 47 (.leaf 41) (.node 25 (.leaf 38) (.node 24 (.node 33 (.leaf 18) (.node 43 (.leaf 46) (.node 16 (.leaf 48) (.node 49 (.node 44 (.leaf 57) (.node 48 (.node 46 (.node 4 (.node 3 (.node 5 (.leaf 1) (.node 45 (.leaf 67) (.leaf 34))) (.node 29 (.leaf 15) (.node 41 (.node 42 (.node 13 (.node 12 (.node 5 (.leaf 54) (.node 40 (.leaf 44) (.node 7 (.node 6 (.leaf 66) (.leaf 2)) (.leaf 30)))) (.leaf 4)) (.leaf 35)) (.leaf 32)) (.leaf 65)))) (.leaf 68)) (.leaf 60)) (.leaf 45))) (.leaf 52))))) (.leaf 11)))) (.leaf 26)) (.leaf 39)) (.node 1 (.node 3 (.node 45 (.leaf 67) (.leaf 34)) (.leaf 72)) (.leaf 0)))) (.leaf 19)) (.leaf 29)) (.leaf 27))) (.leaf 22))) (.node 7 (.leaf 12) (.node 40 (.node 5 (.node 17 (.node 10 (.node 20 (.node 13 (.node 12 (.node 14 (.leaf 10) (.node 16 (.node 36 (.leaf 54) (.leaf 20)) (.leaf 5))) (.leaf 4)) (.leaf 8)) (.node 3 (.node 4 (.leaf 1) (.node 45 (.node 37 (.node 39 (.leaf 28) (.node 38 (.leaf 49) (.node 36 (.node 12 (.leaf 54) (.node 13 (.leaf 4) (.node 50 (.node 34 (.leaf 67) (.node 35 (.node 48 (.leaf 68) (.node 6 (.node 1 (.leaf 51) (.node 2 (.node 47 (.leaf 41) (.node 25 (.leaf 38) (.node 24 (.node 33 (.leaf 18) (.node 42 (.leaf 35) (.node 41 (.leaf 32) (.node 46 (.leaf 37) (.leaf 60))))) (.leaf 11)))) (.leaf 0))) (.leaf 66))) (.leaf 19))) (.leaf 56)))) (.leaf 23)))) (.leaf 42)) (.leaf 34))) (.node 29 (.leaf 15) (.node 41 (.node 42 (.node 50 (.node 2 (.node 47 (.leaf 41) (.node 25 (.leaf 38) (.node 24 (.node 33 (.leaf 18) (.node 13 (.node 12 (.node 46 (.leaf 37) (.leaf 60)) (.leaf 4)) (.leaf 35))) (.leaf 11)))) (.leaf 72)) (.leaf 58)) (.leaf 32)) (.leaf 65))))) (.leaf 26)) (.leaf 6)) (.leaf 44)) (.leaf 30))))) (.leaf 9))) (.leaf 50))) (.node 27 (.node 36 (.node 22 (.node 21 (.leaf 9) (.node 38 (.leaf 23) (.node 28 (.leaf 47) (.node 37 (.node 9 (.node 26 (.leaf 13) (.node 8 (.leaf 21) (.node 14 (.leaf 22) (.node 16 (.node 20 (.node 13 (.node 34 (.leaf 29) (.node 35 (.node 45 (.node 50 (.leaf 55) (.node 41 (.leaf 58) (.node 42 (.leaf 32) (.node 24 (.node 25 (.leaf 11) (.node 33 (.leaf 18) (.node 46 (.leaf 37) (.node 49 (.node 47 (.leaf 61) (.leaf 60)) (.leaf 52))))) (.leaf 35))))) (.leaf 42)) (.leaf 19))) (.leaf 8)) (.leaf 10)) (.leaf 5))))) (.leaf 50)) (.leaf 49))))) (.leaf 36)) (.leaf 31)) (.leaf 16))) (.leaf 64))) (.leaf 7)) (.node 8 (.node 9 (.node 10 (.leaf 3) (.node 37 (.leaf 21) (.node 28 (.node 17 (.leaf 26) (.node 5 (.leaf 6) (.node 39 (.node 2 (.leaf 39) (.node 1 (.node 30 (.node 25 (.node 24 (.leaf 11) (.node 38 (.node 43 (.node 40 (.node 11 (.node 22 (.node 23 (.leaf 36) (.node 21 (.leaf 9) (.node 27 (.node 26 (.leaf 14) (.node 36 (.leaf 23) (.node 7 (.leaf 30) (.node 15 (.node 35 (.leaf 27) (.node 19 (.leaf 53) (.node 12 (.node 13 (.node 20 (.node 34 (.leaf 29) (.node 42 (.node 41 (.node 50 (.leaf 55) (.leaf 58)) (.leaf 32)) (.leaf 35))) (.leaf 8)) (.leaf 4)) (.leaf 54)))) (.leaf 31))))) (.leaf 16)))) (.leaf 43)) (.leaf 44)) (.leaf 63)) (.leaf 46)) (.leaf 24))) (.node 33 (.leaf 18) (.node 47 (.leaf 38) (.node 49 (.node 46 (.node 26 (.node 15 (.node 27 (.leaf 14) (.node 23 (.node 14 (.node 16 (.leaf 5) (.node 36 (.leaf 20) (.node 22 (.leaf 36) (.node 21 (.node 38 (.node 11 (.leaf 43) (.node 40 (.leaf 44) (.node 7 (.node 6 (.node 31 (.leaf 25) (.node 32 (.leaf 71) (.leaf 17))) (.leaf 2)) (.leaf 30)))) (.leaf 23)) (.leaf 9))))) (.leaf 22)) (.leaf 16))) (.leaf 13)) (.leaf 37)) (.leaf 60)) (.leaf 52))))) (.leaf 50)) (.leaf 0))) (.leaf 28)))) (.node 22 (.node 23 (.leaf 36) (.node 21 (.leaf 9) (.node 38 (.node 36 (.leaf 23) (.node 15 (.node 19 (.leaf 53) (.node 26 (.node 7 (.node 6 (.node 31 (.leaf 25) (.node 40 (.leaf 30) (.node 25 (.leaf 63) (.node 39 (.node 47 (.leaf 38) (.node 2 (.node 17 (.node 29 (.leaf 40) (.node 46 (.node 3 (.leaf 72) (.node 20 (.node 50 (.leaf 55) (.node 11 (.node 5 (.leaf 44) (.node 4 (.node 12 (.node 13 (.node 48 (.leaf 66) (.leaf 68)) (.leaf 4)) (.leaf 54)) (.leaf 1))) (.leaf 62))) (.node 13 (.leaf 8) (.node 14 (.node 16 (.leaf 5) (.node 34 (.node 35 (.leaf 19) (.node 24 (.node 42 (.leaf 35) (.node 43 (.leaf 46) (.node 44 (.node 11 (.node 12 (.leaf 4) (.node 5 (.leaf 44) (.leaf 54))) (.node 30 (.node 27 (.node 33 (.leaf 18) (.node 49 (.leaf 57) (.leaf 52))) (.leaf 16)) (.leaf 43))) (.leaf 33)))) (.leaf 61))) (.leaf 29))) (.leaf 10))))) (.leaf 60))) (.leaf 39)) (.leaf 41))) (.leaf 24))))) (.leaf 2)) (.leaf 12)) (.node 27 (.node 14 (.leaf 22) (.node 20 (.node 35 (.leaf 27) (.node 34 (.leaf 29) (.node 50 (.leaf 55) (.leaf 59)))) (.leaf 10))) (.leaf 14)))) (.leaf 31))) (.leaf 49)))) (.leaf 47))))) (.node 2 (.node 17 (.node 29 (.leaf 40) (.node 28 (.node 10 (.node 47 (.leaf 41) (.node 25 (.leaf 38) (.node 24 (.node 43 (.leaf 46) (.node 46 (.node 26 (.node 27 (.leaf 14) (.node 14 (.node 20 (.leaf 10) (.node 34 (.node 16 (.leaf 48) (.node 36 (.leaf 20) (.node 35 (.leaf 19) (.node 15 (.node 19 (.leaf 53) (.node 13 (.leaf 8) (.node 42 (.leaf 35) (.node 41 (.node 22 (.node 7 (.node 6 (.node 23 (.leaf 36) (.node 21 (.leaf 9) (.node 30 (.leaf 16) (.node 40 (.leaf 30) (.node 44 (.node 11 (.node 12 (.leaf 4) (.node 5 (.leaf 44) (.leaf 54))) (.leaf 43)) (.leaf 33)))))) (.leaf 2)) (.leaf 12)) (.leaf 32)) (.leaf 65))))) (.leaf 27))))) (.leaf 29))) (.leaf 22))) (.leaf 37)) (.leaf 60))) (.leaf 11)))) (.leaf 26)) (.node 22 (.node 23 (.leaf 36) (.node 21 (.leaf 9) (.node 30 (.leaf 50) (.node 11 (.node 15 (.node 26 (.node 7 (.node 6 (.node 40 (.leaf 30) (.node 5 (.leaf 44) (.node 19 (.leaf 53) (.node 25 (.leaf 63) (.node 24 (.node 43 (.leaf 46) (.node 44 (.node 20 (.node 14 (.leaf 10) (.node 3 (.leaf 15) (.node 4 (.node 48 (.leaf 45) (.leaf 68)) (.leaf 1)))) (.node 13 (.leaf 8) (.node 12 (.leaf 4) (.node 34 (.node 42 (.leaf 35) (.node 1 (.leaf 51) (.node 36 (.node 16 (.node 14 (.leaf 5) (.node 38 (.leaf 23) (.node 48 (.leaf 45) (.node 47 (.node 10 (.node 37 (.node 50 (.leaf 59) (.node 45 (.leaf 56) (.node 3 (.leaf 34) (.node 4 (.leaf 68) (.leaf 1))))) (.leaf 49)) (.leaf 38)) (.leaf 48))))) (.leaf 20)) (.leaf 54)))) (.leaf 29))))) (.leaf 33))) (.leaf 11)))))) (.leaf 2)) (.leaf 12)) (.leaf 13)) (.leaf 70)) (.leaf 43))))) (.leaf 47)))) (.leaf 39)) (.node 1 (.node 3 (.node 45 (.node 37 (.node 50 (.node 20 (.leaf 55) (.node 34 (.leaf 67) (.node 26 (.leaf 29) (.node 15 (.leaf 13) (.node 28 (.node 38 (.leaf 49) (.node 25 (.node 39 (.leaf 24) (.node 40 (.node 11 (.leaf 62) (.node 5 (.node 4 (.leaf 1) (.node 17 (.node 10 (.node 47 (.node 24 (.leaf 61) (.node 43 (.node 48 (.leaf 68) (.node 36 (.node 35 (.node 16 (.node 12 (.leaf 54) (.node 13 (.leaf 4) (.node 6 (.leaf 51) (.leaf 66)))) (.leaf 20)) (.leaf 19)) (.node 21 (.leaf 23) (.node 7 (.leaf 30) (.node 23 (.node 22 (.leaf 36) (.leaf 9)) (.leaf 31)))))) (.leaf 46))) (.leaf 38)) (.leaf 26)) (.leaf 6))) (.leaf 44))) (.leaf 63))) (.node 24 (.node 46 (.leaf 37) (.node 47 (.leaf 61) (.leaf 60))) (.leaf 11)))) (.node 27 (.node 14 (.leaf 22) (.node 16 (.node 47 (.node 22 (.node 23 (.leaf 36) (.node 21 (.leaf 9) (.node 36 (.node 35 (.node 38 (.leaf 23) (.node 30 (.leaf 50) (.node 11 (.node 24 (.leaf 61) (.node 25 (.node 33 (.node 39 (.leaf 24) (.node 43 (.node 49 (.leaf 52) (.node 44 (.node 48 (.leaf 45) (.node 40 (.leaf 62) (.leaf 63))) (.leaf 57))) (.leaf 46))) (.leaf 18)) (.leaf 11))) (.leaf 43)))) (.leaf 19)) (.leaf 31)))) (.leaf 47)) (.leaf 41)) (.leaf 5))) (.leaf 14))))))) (.leaf 56)) (.leaf 42)) (.leaf 34)) (.leaf 72)) (.leaf 0)))) (.leaf 69))) (.node 18 (.node 8 (.leaf 69) (.node 9 (.node 2 (.node 1 (.leaf 0) (.node 3 (.leaf 72) (.node 45 (.leaf 34) (.node 37 (.leaf 42) (.node 50 (.leaf 56) (.node 20 (.node 34 (.node 26 (.node 15 (.node 28 (.node 27 (.leaf 14) (.node 14 (.node 16 (.leaf 5) (.node 47 (.leaf 41) (.node 22 (.leaf 47) (.node 23 (.node 21 (.node 36 (.leaf 31) (.node 35 (.leaf 19) (.node 38 (.node 30 (.node 11 (.leaf 43) (.node 24 (.node 25 (.leaf 11) (.node 33 (.leaf 18) (.node 39 (.node 43 (.leaf 46) (.node 49 (.node 44 (.leaf 57) (.node 48 (.node 40 (.leaf 63) (.leaf 62)) (.leaf 45))) (.leaf 52))) (.leaf 24)))) (.leaf 61))) (.leaf 50)) (.leaf 23)))) (.leaf 9)) (.leaf 36))))) (.leaf 22))) (.node 38 (.node 25 (.node 24 (.leaf 11) (.node 46 (.node 47 (.leaf 60) (.leaf 61)) (.leaf 37))) (.node 39 (.node 40 (.leaf 63) (.node 11 (.node 5 (.leaf 44) (.node 4 (.node 17 (.leaf 6) (.node 10 (.leaf 26) (.node 47 (.leaf 38) (.node 24 (.node 43 (.leaf 46) (.node 48 (.node 36 (.node 21 (.node 7 (.node 23 (.leaf 31) (.node 22 (.leaf 9) (.leaf 36))) (.leaf 30)) (.leaf 23)) (.node 35 (.leaf 19) (.node 16 (.leaf 20) (.node 12 (.node 13 (.node 6 (.leaf 66) (.leaf 51)) (.leaf 4)) (.leaf 54))))) (.leaf 68))) (.leaf 61))))) (.leaf 1))) (.leaf 62))) (.leaf 24))) (.leaf 49))) (.leaf 13)) (.leaf 29)) (.leaf 67)) (.leaf 55))))))) (.node 17 (.leaf 39) (.node 29 (.node 28 (.node 22 (.leaf 47) (.node 23 (.node 21 (.node 30 (.node 11 (.leaf 43) (.node 15 (.leaf 70) (.node 26 (.leaf 13) (.node 7 (.leaf 12) (.node 6 (.leaf 2) (.node 40 (.node 5 (.node 19 (.node 25 (.node 24 (.leaf 11) (.node 43 (.node 44 (.leaf 33) (.node 20 (.node 13 (.node 12 (.node 34 (.leaf 29) (.node 42 (.node 1 (.node 36 (.leaf 54) (.node 16 (.leaf 20) (.node 14 (.node 38 (.node 48 (.node 47 (.leaf 48) (.node 10 (.leaf 38) (.node 37 (.leaf 49) (.node 50 (.node 45 (.node 3 (.node 4 (.leaf 1) (.leaf 68)) (.leaf 34)) (.leaf 56)) (.leaf 59))))) (.leaf 45)) (.leaf 23)) (.leaf 5)))) (.leaf 51)) (.leaf 35))) (.leaf 4)) (.leaf 8)) (.node 14 (.node 3 (.node 4 (.leaf 1) (.node 48 (.leaf 68) (.leaf 45))) (.leaf 15)) (.leaf 10)))) (.leaf 46))) (.leaf 63)) (.leaf 53)) (.leaf 44)) (.leaf 30))))))) (.leaf 50)) (.leaf 9)) (.leaf 36))) (.node 10 (.leaf 26) (.node 47 (.node 25 (.node 24 (.leaf 11) (.node 43 (.node 46 (.leaf 60) (.node 26 (.leaf 37) (.node 27 (.node 14 (.leaf 22) (.node 20 (.node 34 (.leaf 29) (.node 16 (.node 36 (.node 35 (.node 15 (.leaf 27) (.node 19 (.node 13 (.node 42 (.node 41 (.leaf 65) (.node 22 (.leaf 32) (.node 7 (.leaf 12) (.node 6 (.leaf 2) (.node 23 (.node 21 (.node 30 (.node 40 (.node 44 (.leaf 33) (.node 11 (.leaf 43) (.node 12 (.node 5 (.leaf 54) (.leaf 44)) (.leaf 4)))) (.leaf 30)) (.leaf 16)) (.leaf 9)) (.leaf 36)))))) (.leaf 35)) (.leaf 8)) (.leaf 53))) (.leaf 19)) (.leaf 20)) (.leaf 48))) (.leaf 10))) (.leaf 14)))) (.leaf 46))) (.leaf 38)) (.leaf 41)))) (.leaf 40)))) (.node 10 (.node 37 (.node 28 (.node 22 (.leaf 47) (.node 23 (.node 21 (.node 38 (.leaf 49) (.node 36 (.node 15 (.leaf 31) (.node 19 (.node 26 (.node 27 (.leaf 14) (.node 14 (.node 20 (.leaf 10) (.node 35 (.node 34 (.node 50 (.leaf 59) (.leaf 55)) (.leaf 29)) (.leaf 27))) (.leaf 22))) (.node 7 (.leaf 12) (.node 6 (.leaf 2) (.node 31 (.node 40 (.node 25 (.node 39 (.leaf 24) (.node 47 (.node 2 (.leaf 41) (.node 17 (.leaf 39) (.node 29 (.node 46 (.leaf 60) (.node 3 (.node 20 (.node 13 (.node 14 (.leaf 10) (.node 16 (.node 34 (.leaf 29) (.node 35 (.node 24 (.leaf 61) (.node 42 (.node 43 (.node 44 (.leaf 33) (.node 11 (.node 30 (.leaf 43) (.node 27 (.leaf 16) (.node 33 (.node 49 (.leaf 52) (.leaf 57)) (.leaf 18)))) (.node 12 (.node 5 (.leaf 54) (.leaf 44)) (.leaf 4)))) (.leaf 46)) (.leaf 35))) (.leaf 19))) (.leaf 5))) (.leaf 8)) (.node 50 (.node 11 (.leaf 62) (.node 5 (.node 4 (.leaf 1) (.node 12 (.leaf 54) (.node 13 (.leaf 4) (.node 48 (.leaf 68) (.leaf 66))))) (.leaf 44))) (.leaf 55))) (.leaf 72))) (.leaf 40)))) (.leaf 38))) (.leaf 63)) (.leaf 30)) (.leaf 25))))) (.leaf 53))) (.leaf 23))) (.leaf 9)) (.leaf 36))) (.node 17 (.node 5 (.node 39 (.leaf 28) (.node 2 (.node 1 (.leaf 0) (.node 30 (.leaf 50) (.node 25 (.node 33 (.node 47 (.node 49 (.leaf 52) (.node 46 (.leaf 60) (.node 26 (.leaf 37) (.node 15 (.leaf 13) (.node 27 (.node 23 (.leaf 16) (.node 14 (.leaf 22) (.node 16 (.node 36 (.node 22 (.node 21 (.leaf 9) (.node 38 (.leaf 23) (.node 11 (.node 40 (.node 7 (.leaf 30) (.node 6 (.leaf 2) (.node 31 (.node 32 (.leaf 17) (.leaf 71)) (.leaf 25)))) (.leaf 44)) (.leaf 43)))) (.leaf 36)) (.leaf 20)) (.leaf 5)))) (.leaf 14)))))) (.leaf 38)) (.leaf 18)) (.node 24 (.node 38 (.leaf 24) (.node 43 (.leaf 46) (.node 40 (.leaf 63) (.node 11 (.leaf 44) (.node 22 (.leaf 43) (.node 23 (.node 21 (.node 27 (.leaf 16) (.node 26 (.node 36 (.node 7 (.node 15 (.leaf 31) (.node 35 (.node 19 (.node 12 (.leaf 54) (.node 13 (.leaf 4) (.node 20 (.leaf 8) (.node 34 (.node 42 (.leaf 35) (.node 41 (.leaf 32) (.node 50 (.leaf 58) (.leaf 55)))) (.leaf 29))))) (.leaf 53)) (.leaf 27))) (.leaf 30)) (.leaf 23)) (.leaf 14))) (.leaf 9)) (.leaf 36))))))) (.leaf 11))))) (.leaf 39))) (.leaf 6)) (.leaf 26))) (.leaf 21)) (.leaf 3)))) (.node 19 (.leaf 7) (.node 15 (.node 30 (.leaf 64) (.node 23 (.node 27 (.leaf 16) (.node 36 (.leaf 31) (.node 22 (.leaf 36) (.node 21 (.node 38 (.node 28 (.node 37 (.leaf 49) (.node 9 (.leaf 50) (.node 26 (.node 8 (.node 14 (.node 16 (.leaf 5) (.node 20 (.leaf 10) (.node 13 (.leaf 8) (.node 34 (.node 35 (.leaf 19) (.node 45 (.leaf 42) (.node 50 (.node 41 (.node 42 (.node 24 (.leaf 35) (.node 25 (.node 33 (.node 46 (.node 49 (.leaf 52) (.node 47 (.leaf 60) (.leaf 61))) (.leaf 37)) (.leaf 18)) (.leaf 11))) (.leaf 32)) (.leaf 58)) (.leaf 55)))) (.leaf 29))))) (.leaf 22)) (.leaf 21)) (.leaf 13)))) (.leaf 47)) (.leaf 23)) (.leaf 9))))) (.node 9 (.node 28 (.leaf 50) (.node 22 (.node 21 (.leaf 9) (.node 11 (.node 26 (.node 7 (.node 40 (.leaf 30) (.node 5 (.leaf 44) (.node 17 (.leaf 6) (.node 10 (.leaf 26) (.node 20 (.node 3 (.node 29 (.node 41 (.leaf 65) (.node 42 (.leaf 32) (.node 50 (.leaf 58) (.node 2 (.leaf 72) (.node 47 (.node 25 (.node 24 (.leaf 11) (.node 33 (.node 13 (.leaf 35) (.node 12 (.leaf 4) (.node 46 (.leaf 60) (.leaf 37)))) (.leaf 18))) (.leaf 38)) (.leaf 41)))))) (.leaf 15)) (.node 4 (.node 45 (.leaf 34) (.node 37 (.leaf 42) (.node 39 (.node 38 (.node 36 (.leaf 23) (.node 12 (.node 13 (.node 50 (.leaf 56) (.node 34 (.node 35 (.leaf 19) (.node 48 (.node 6 (.leaf 66) (.node 1 (.node 2 (.leaf 0) (.node 47 (.node 25 (.node 24 (.leaf 11) (.node 33 (.node 42 (.node 41 (.node 46 (.leaf 60) (.leaf 37)) (.leaf 32)) (.leaf 35)) (.leaf 18))) (.leaf 38)) (.leaf 41))) (.leaf 51))) (.leaf 68))) (.leaf 67))) (.leaf 4)) (.leaf 54))) (.leaf 49)) (.leaf 28)))) (.leaf 1))) (.node 13 (.leaf 8) (.node 12 (.leaf 4) (.node 14 (.node 16 (.leaf 5) (.node 36 (.leaf 20) (.leaf 54))) (.leaf 10))))))))) (.leaf 12)) (.node 27 (.node 14 (.leaf 22) (.node 20 (.node 35 (.leaf 27) (.node 34 (.leaf 29) (.node 36 (.leaf 19) (.node 32 (.node 2 (.node 1 (.leaf 0) (.node 3 (.leaf 72) (.node 45 (.leaf 34) (.leaf 67)))) (.node 17 (.leaf 39) (.node 10 (.leaf 26) (.node 47 (.node 25 (.node 24 (.leaf 11) (.node 33 (.node 43 (.node 16 (.node 49 (.leaf 52) (.node 44 (.node 48 (.leaf 45) (.node 46 (.leaf 60) (.node 4 (.leaf 68) (.node 3 (.node 29 (.node 41 (.leaf 65) (.node 42 (.leaf 32) (.node 13 (.leaf 35) (.node 12 (.leaf 4) (.node 5 (.node 40 (.node 7 (.leaf 30) (.node 6 (.leaf 2) (.leaf 66))) (.leaf 44)) (.leaf 54)))))) (.leaf 15)) (.node 5 (.node 45 (.leaf 34) (.leaf 67)) (.leaf 1)))))) (.leaf 57))) (.leaf 48)) (.leaf 46)) (.leaf 18))) (.leaf 38)) (.leaf 41))))) (.leaf 71))))) (.leaf 10))) (.leaf 14))) (.leaf 43))) (.leaf 47))) (.node 26 (.node 20 (.node 14 (.leaf 10) (.node 28 (.leaf 22) (.node 22 (.node 21 (.leaf 9) (.node 7 (.node 40 (.leaf 30) (.node 11 (.node 5 (.leaf 44) (.node 17 (.leaf 6) (.node 10 (.leaf 26) (.node 8 (.node 32 (.node 2 (.node 1 (.leaf 0) (.node 29 (.leaf 40) (.node 3 (.leaf 15) (.node 4 (.node 45 (.leaf 34) (.node 34 (.node 48 (.node 44 (.leaf 45) (.node 43 (.node 24 (.leaf 46) (.node 25 (.node 33 (.node 46 (.node 49 (.leaf 52) (.leaf 57)) (.leaf 37)) (.leaf 18)) (.leaf 11))) (.leaf 33))) (.leaf 68)) (.leaf 67))) (.leaf 1))))) (.node 47 (.node 25 (.node 33 (.node 46 (.leaf 60) (.leaf 37)) (.leaf 18)) (.leaf 38)) (.leaf 41))) (.leaf 71)) (.leaf 3))))) (.leaf 43))) (.leaf 12))) (.leaf 47)))) (.node 13 (.leaf 8) (.node 34 (.node 50 (.node 41 (.node 38 (.node 25 (.node 33 (.node 46 (.node 49 (.leaf 52) (.node 47 (.leaf 60) (.node 10 (.leaf 38) (.node 8 (.node 16 (.leaf 48) (.node 36 (.leaf 20) (.node 35 (.leaf 19) (.node 24 (.node 42 (.leaf 35) (.node 22 (.node 21 (.leaf 9) (.node 7 (.node 40 (.leaf 30) (.node 11 (.node 12 (.leaf 4) (.node 5 (.leaf 44) (.leaf 54))) (.leaf 43))) (.leaf 12))) (.leaf 32))) (.leaf 61))))) (.leaf 3))))) (.leaf 37)) (.leaf 18)) (.node 24 (.node 39 (.node 42 (.leaf 35) (.node 22 (.node 21 (.leaf 9) (.node 7 (.node 36 (.leaf 23) (.node 35 (.leaf 19) (.node 40 (.leaf 30) (.node 11 (.node 12 (.leaf 4) (.node 5 (.leaf 44) (.leaf 54))) (.leaf 43))))) (.leaf 12))) (.leaf 32))) (.leaf 24)) (.leaf 11))) (.leaf 59)) (.leaf 58)) (.leaf 55)) (.leaf 29)))) (.leaf 13))))) (.leaf 53)))))

theorem chk0 : chk F0 [] tree0 = true := by decide +kernel

end PEqualNP.Outside.L_lib_26024

theorem PEqualNP.Outside.L_lib_26024 : (
  ∀ (Cl : List (List ℕ)),
    Cl = [[0, 3, 5], [7, 9, 11], [13, 14, 0], [16, 18, 20], [22, 24, 27], [28, 30, 32], [0, 35, 10], [37, 38, 1], [27, 40, 38], [43, 45, 46], [29, 41, 18], [48, 18, 50], [44, 52, 15], [52, 31, 18], [53, 55, 57], [59, 6, 40], [47, 55, 60], [63, 65, 35], [61, 50, 67], [68, 70, 73], [33, 37, 72], [74, 16, 18], [57, 28, 53], [77, 42, 73], [77, 50, 78], [63, 13, 19], [56, 21, 34], [53, 70, 30], [11, 75, 79], [40, 53, 68], [43, 80, 14], [47, 31, 73], [82, 85, 45], [47, 87, 89], [91, 6, 0], [48, 27, 84], [36, 47, 45], [53, 92, 51], [94, 21, 51], [0, 4, 35], [59, 5, 17], [57, 5, 95], [19, 90, 75], [60, 45, 22], [11, 80, 23], [29, 96, 88], [86, 4, 48], [36, 56, 44], [32, 41, 95], [77, 75, 57], [18, 56, 61], [25, 2, 12], [67, 60, 99], [31, 39, 1], [25, 11, 73], [0, 40, 100], [91, 18, 100], [89, 99, 22], [53, 101, 82], [100, 77, 52], [94, 92, 1], [94, 69, 48], [80, 22, 41], [50, 0, 81], [60, 1, 37], [58, 21, 82], [26, 12, 96], [6, 90, 68], [56, 96, 9], [17, 37, 0], [46, 58, 30], [64, 28, 46], [7, 19, 5]] →
    let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
      ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
        (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
    let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
    bad Cl
  ) := by
  intro Cl hCl naeL bad
  subst hCl
  rintro ⟨A, hA⟩
  exact PEqualNP.Outside.L_lib_26024.chk_sound PEqualNP.Outside.L_lib_26024.F0 PEqualNP.Outside.L_lib_26024.tree0 [] A
    (fun x b h => by simp at h) PEqualNP.Outside.L_lib_26024.chk0 hA
