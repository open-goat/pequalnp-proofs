import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26028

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

def cl : List (List ℕ) := [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 4, 20], [22, 8, 4], [24, 26, 28], [24, 20, 8], [22, 28, 16], [0, 6, 28], [0, 26, 8], [4, 30, 6], [2, 28, 30], [4, 32, 26], [0, 12, 22], [2, 14, 18], [4, 16, 24], [10, 30, 12], [6, 20, 34], [10, 32, 24], [34, 36, 18], [26, 38, 36], [30, 32, 20], [26, 12, 2], [34, 14, 4], [36, 28, 4], [38, 12, 8]]

set_option maxRecDepth 100000 in
def tk : List ℕ := [2, 5, 24577, 29, 86101, 209038, 221299, 172180, 36913, 184384, 66, 122902, 41, 49207, 73861, 233626, 135196, 221305, 172180, 147487, 98347, 36913, 184384, 66, 196684, 184447, 36928, 208999, 221302, 86158, 172081, 147490, 49189, 61549, 135196, 73807, 99, 14, 159799, 73864, 233623, 135247, 221308, 23, 98317, 172078, 36913, 24721, 184384, 196684, 147550, 61537, 123007, 110614, 209002, 114, 110680, 209011, 24718, 172177, 122899, 147490, 98350, 184390, 90, 11, 172081, 184390, 24637, 221332, 135196, 73807, 159880, 233626, 120, 61450, 8, 23, 209035, 122986, 110611, 221302, 172177, 184390, 73825, 196735, 159880, 233626, 120, 110680, 122899, 147496, 98395, 209002, 196717, 221299, 184450, 73744, 135247, 96, 135196, 184384, 73807, 159880, 233626, 221305, 172180, 147487, 122920, 98347, 93, 5, 14, 11, 61447, 8, 135193, 184381, 73810, 159877, 233623, 221308, 172177, 147490, 122917, 98350, 90, 23, 110677, 122902, 147493, 98398, 208999, 196720, 221302, 184447, 73741, 135250, 99, 209038, 122983, 110614, 221299, 172180, 184387, 73828, 196738, 159877, 233623, 123, 172084, 184387, 24640, 221329, 135193, 73810, 159877, 233623, 123, 159802, 73861, 233626, 135250, 221305, 23, 110677, 209014, 24715, 172180, 122902, 147487, 98347, 184387, 93, 98320, 172075, 36916, 24724, 184381, 196681, 147547, 61540, 123010, 110611, 208999, 117, 24580, 29, 122899, 41, 196681, 184450, 36925, 209002, 221299, 86155, 172084, 147487, 49192, 61552, 135193, 73810, 96, 49210, 73864, 233623, 135193, 221308, 172177, 147490, 98350, 36916, 184381, 69, 86104, 209035, 221302, 172177, 36916, 184381, 69]

set_option maxRecDepth 100000 in
theorem tkOK : (chk cl 22 tk []).isSome = true := by
  decide +kernel

end PEqualNP.Outside.L_lib_26028

theorem PEqualNP.Outside.L_lib_26028 :
    ∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 4, 20], [22, 8, 4], [24, 26, 28], [24, 20, 8], [22, 28, 16], [0, 6, 28], [0, 26, 8], [4, 30, 6], [2, 28, 30], [4, 32, 26], [0, 12, 22], [2, 14, 18], [4, 16, 24], [10, 30, 12], [6, 20, 34], [10, 32, 24], [34, 36, 18], [26, 38, 36], [30, 32, 20], [26, 12, 2], [34, 14, 4], [36, 28, 4], [38, 12, 8]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  bad Cl := by
  intro Cl hCl
  subst hCl
  exact PEqualNP.Outside.L_lib_26028.bad_of PEqualNP.Outside.L_lib_26028.cl 22 PEqualNP.Outside.L_lib_26028.tk PEqualNP.Outside.L_lib_26028.tkOK
