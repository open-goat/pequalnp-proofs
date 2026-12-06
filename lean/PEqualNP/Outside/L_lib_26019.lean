import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26019

def lk : List (ℕ × Bool) → ℕ → Option Bool
  | [], _ => none
  | (w, b) :: ρ, v => if w = v then some b else lk ρ v

def plv (ρ : List (ℕ × Bool)) (l : ℕ) : Option Bool :=
  match lk ρ (l / 2) with
  | some a => some (a != (l % 2 == 1))
  | none => none

def conf (F : List (List ℕ)) (ρ : List (ℕ × Bool)) (c : ℕ) (b : Bool) : Bool :=
  decide (c < F.length) && (F.getD c []).all (fun x => plv ρ x == some b)

def impl (F : List (List ℕ)) (ρ : List (ℕ × Bool)) (c l : ℕ) (b : Bool) : Bool :=
  decide (c < F.length) && (F.getD c []).all (fun x => x == l || plv ρ x == some b)

def chk (F : List (List ℕ)) : ℕ → List ℕ → List (ℕ × Bool) → Option (List ℕ)
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | n + 1, x :: rest, ρ =>
    if x % 3 = 0 then
      (if conf F ρ (x / 3 / 2) (x / 3 % 2 == 1) then some rest else none)
    else if x % 3 = 1 then
      (if impl F ρ (x / 3 / 2 % 1024) (x / 3 / 2 / 1024) (x / 3 % 2 == 1) then
        chk F n rest ((x / 3 / 2 / 1024 / 2, (!(x / 3 % 2 == 1)) != (x / 3 / 2 / 1024 % 2 == 1)) :: ρ)
      else none)
    else
      match chk F n rest ((x / 3, false) :: ρ) with
      | some r => chk F n r ((x / 3, true) :: ρ)
      | none => none

def lv (A : ℕ → Bool) (l : ℕ) : Bool := A (l / 2) != (l % 2 == 1)

def Ag (A : ℕ → Bool) (ρ : List (ℕ × Bool)) : Prop := ∀ p ∈ ρ, A p.1 = p.2

def Sat (F : List (List ℕ)) (A : ℕ → Bool) : Prop :=
  ∀ c : ℕ, c < F.length → ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
    (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
    (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))

theorem lk_mem : ∀ (ρ : List (ℕ × Bool)) (v : ℕ) (b : Bool), lk ρ v = some b → (v, b) ∈ ρ
  | [], _, _, h => by simp [lk] at h
  | (w, a) :: ρ, v, b, h => by
    unfold lk at h
    by_cases hw : w = v
    · rw [if_pos hw] at h
      cases h
      subst hw
      exact List.Mem.head _
    · rw [if_neg hw] at h
      exact List.Mem.tail _ (lk_mem ρ v b h)

theorem plv_ok (A : ℕ → Bool) (ρ : List (ℕ × Bool)) (hA : Ag A ρ) (l : ℕ) (b : Bool)
    (h : plv ρ l = some b) : lv A l = b := by
  unfold plv at h
  unfold lv
  cases hl : lk ρ (l / 2) with
  | none => rw [hl] at h; cases h
  | some a =>
    rw [hl] at h
    have hm : A (l / 2) = a := hA _ (lk_mem ρ _ a hl)
    simp only [Option.some.injEq] at h
    rw [hm]
    exact h

theorem getD_mem : ∀ (L : List ℕ) (p : ℕ), p < L.length → L.getD p 0 ∈ L
  | [], p, h => absurd h (Nat.not_lt_zero _)
  | a :: L, 0, _ => List.Mem.head _
  | a :: L, p + 1, h => List.Mem.tail _ (getD_mem L p (Nat.lt_of_succ_lt_succ h))

theorem allsame (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) (hc : c < F.length) (b : Bool)
    (hall : ∀ x ∈ F.getD c [], lv A x = b) (hS : Sat F A) : False := by
  obtain ⟨p, hp, q, hq, hne⟩ := hS c hc
  apply hne
  have h1 := hall _ (getD_mem _ p hp)
  have h2 := hall _ (getD_mem _ q hq)
  unfold lv at h1 h2
  rw [h1, h2]

theorem bool_fix (a s t : Bool) (h : (a != s) = t) : a = (t != s) := by
  cases a <;> cases s <;> cases t <;> simp_all

theorem bool_ne (a b : Bool) (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

theorem chk_sound (F : List (List ℕ)) : ∀ (n : ℕ) (t : List ℕ) (ρ : List (ℕ × Bool)) (r : List ℕ),
    chk F n t ρ = some r → ∀ A : ℕ → Bool, Ag A ρ → Sat F A → False := by
  intro n
  induction n with
  | zero => intro t ρ r h; simp [chk] at h
  | succ n ih =>
    intro t ρ r h A hA hS
    cases t with
    | nil => simp [chk] at h
    | cons x rest =>
      simp only [chk] at h
      by_cases h0 : x % 3 = 0
      · rw [if_pos h0] at h
        by_cases h1 : conf F ρ (x / 3 / 2) (x / 3 % 2 == 1) = true
        · simp only [conf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h1
          exact allsame F A _ h1.1 _ (fun z hz => plv_ok A ρ hA z _ (h1.2 z hz)) hS
        · rw [if_neg h1] at h; cases h
      rw [if_neg h0] at h
      by_cases h2 : x % 3 = 1
      · rw [if_pos h2] at h
        by_cases h3 : impl F ρ (x / 3 / 2 % 1024) (x / 3 / 2 / 1024) (x / 3 % 2 == 1) = true
        · rw [if_pos h3] at h
          simp only [impl, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
            beq_iff_eq] at h3
          have key : lv A (x / 3 / 2 / 1024) ≠ (x / 3 % 2 == 1) := by
            intro hl
            refine allsame F A _ h3.1 (x / 3 % 2 == 1) ?_ hS
            intro z hz
            rcases h3.2 z hz with e | e
            · rw [e]; exact hl
            · exact plv_ok A ρ hA z _ e
          have k2 := bool_fix _ _ _ (bool_ne _ _ key)
          apply ih rest _ r h A _ hS
          intro p hp
          rcases List.mem_cons.mp hp with e | e
          · rw [e]; exact k2
          · exact hA p e
        · rw [if_neg h3] at h; cases h
      · rw [if_neg h2] at h
        split at h
        · rename_i r1 hr1
          cases hv : A (x / 3) with
          | false =>
            apply ih rest _ r1 hr1 A _ hS
            intro p hp
            rcases List.mem_cons.mp hp with e | e
            · rw [e]; exact hv
            · exact hA p e
          | true =>
            apply ih r1 _ r h A _ hS
            intro p hp
            rcases List.mem_cons.mp hp with e | e
            · rw [e]; exact hv
            · exact hA p e
        · cases h

theorem bad_of (F : List (List ℕ)) (n : ℕ) (t : List ℕ) (h : (chk F n t []).isSome = true) :
    ¬ ∃ A : ℕ → Bool, Sat F A := by
  rintro ⟨A, hS⟩
  cases e : chk F n t [] with
  | none => rw [e] at h; cases h
  | some r => exact chk_sound F n t [] r e A (fun p hp => by cases hp) hS

def cl : List (List ℕ) := [[0, 2, 5], [6, 9, 10], [7, 12, 14], [14, 16, 19], [8, 6, 21], [10, 22, 25], [27, 23, 29], [30, 3, 32], [31, 34, 29], [31, 16, 11], [4, 36, 7], [39, 18, 24], [39, 41, 43], [28, 8, 3], [44, 46, 49], [46, 48, 25], [39, 42, 16], [50, 2, 34], [45, 21, 23], [20, 13, 51], [48, 23, 44], [19, 4, 7], [6, 29, 46], [53, 1, 32], [13, 54, 30], [6, 31, 53], [54, 45, 12], [28, 27, 34], [51, 5, 36], [9, 48, 28], [24, 16, 48], [12, 28, 43], [29, 40, 43], [9, 53, 30]]

set_option maxRecDepth 100000 in
def tk : List ℕ := [2, 5, 30721, 11, 44, 47, 208948, 307303, 166051, 141352, 20, 264379, 245956, 239692, 98401, 67642, 153634, 295096, 282715, 270457, 331933, 55471, 129049, 87, 86032, 122995, 331921, 276640, 49177, 108, 196654, 325783, 55498, 61447, 98359, 295087, 147640, 135202, 165928, 282718, 270460, 209059, 84, 49234, 282757, 295090, 129049, 270424, 141424, 120, 221245, 116863, 313516, 14, 61450, 71, 74, 153691, 98485, 86038, 190522, 239683, 258148, 325834, 73741, 196654, 251980, 122995, 172222, 195, 270421, 141436, 172210, 129133, 79987, 331933, 264379, 245956, 86029, 98326, 239692, 96, 178312, 295090, 270424, 141433, 153631, 239683, 129136, 98485, 86038, 190522, 258148, 73918, 325834, 12, 129052, 172114, 282760, 295087, 270421, 141421, 123, 47, 196651, 325774, 55495, 172111, 295090, 11, 129049, 282757, 270424, 141424, 120, 61450, 98362, 147637, 135199, 165925, 282715, 270457, 209062, 87, 14, 172111, 295090, 325834, 208945, 307306, 37015, 166054, 61450, 141349, 153631, 98485, 20, 86029, 116758, 122998, 24703, 331924, 276637, 111, 264382, 245953, 239689, 99, 11, 61447, 98359, 325783, 196750, 74, 172207, 208945, 307306, 282757, 166054, 141349, 270424, 129136, 79990, 331936, 264382, 245953, 86032, 239689, 99, 147640, 135202, 282718, 270460, 178309, 165928, 84, 129052, 44, 282760, 295087, 270421, 141421, 123, 208945, 307306, 79990, 166054, 264382, 245953, 141349, 239689, 98404, 67639, 153631, 295093, 282718, 270460, 331936, 84, 5, 47, 14, 11, 129049, 44, 208948, 307303, 79987, 166051, 264379, 245956, 141352, 239692, 98401, 67642, 153634, 295096, 282715, 270457, 331933, 87, 282757, 295090, 270424, 141424, 120, 61450, 98362, 325786, 196747, 74, 147637, 135199, 282715, 270457, 178312, 165925, 87, 172210, 208948, 307303, 282760, 166051, 141352, 270421, 129133, 79987, 331933, 264379, 245956, 86029, 239692, 96, 172114, 295087, 325831, 208948, 307303, 37018, 166051, 61447, 141352, 153634, 98488, 20, 264379, 245956, 239692, 96, 86032, 116755, 122995, 24706, 331921, 276640, 108, 196654, 325771, 55498, 172114, 295087, 11, 61447, 98359, 147640, 135202, 165928, 282718, 270460, 209059, 84, 129052, 282760, 270421, 141421, 123, 30724, 11, 221248, 116866, 313513, 14, 129049, 172111, 282757, 295090, 270424, 141424, 120, 61447, 71, 178309, 295087, 270421, 141436, 153634, 239686, 129133, 98488, 86035, 190519, 258145, 73915, 325831, 15, 74, 270424, 141433, 172207, 129136, 79990, 331936, 264382, 245953, 86032, 98323, 239689, 99, 153694, 98488, 86035, 190519, 239686, 258145, 325831, 73744, 196651, 251977, 122998, 172219, 192, 44, 49231, 282760, 295087, 129052, 270421, 141421, 123, 47, 196651, 325786, 55495, 61450, 98362, 295090, 147637, 135199, 165925, 282715, 270457, 209062, 87, 208945, 307306, 166054, 141349, 20, 86029, 122998, 331924, 276637, 49180, 111, 264382, 245953, 239689, 98404, 67639, 153631, 295093, 282718, 270460, 331936, 55474, 129052, 84]

set_option maxRecDepth 100000 in
theorem tkOK : (chk cl 26 tk []).isSome = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_26019

theorem PEqualNP.Outside.L_lib_26019 :
    ∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 5], [6, 9, 10], [7, 12, 14], [14, 16, 19], [8, 6, 21], [10, 22, 25], [27, 23, 29], [30, 3, 32], [31, 34, 29], [31, 16, 11], [4, 36, 7], [39, 18, 24], [39, 41, 43], [28, 8, 3], [44, 46, 49], [46, 48, 25], [39, 42, 16], [50, 2, 34], [45, 21, 23], [20, 13, 51], [48, 23, 44], [19, 4, 7], [6, 29, 46], [53, 1, 32], [13, 54, 30], [6, 31, 53], [54, 45, 12], [28, 27, 34], [51, 5, 36], [9, 48, 28], [24, 16, 48], [12, 28, 43], [29, 40, 43], [9, 53, 30]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  bad Cl := by
  intro Cl hCl
  subst hCl
  exact PEqualNP.Outside.L_lib_26019.bad_of PEqualNP.Outside.L_lib_26019.cl 26 PEqualNP.Outside.L_lib_26019.tk PEqualNP.Outside.L_lib_26019.tkOK
