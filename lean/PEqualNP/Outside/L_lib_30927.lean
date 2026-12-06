import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30927

private def baseN : List (List ℕ) := [[1, 2], [2, 13], [14, 15], [16, 17, 18, 19, 20], [5, 6], [6, 21], [7, 8], [22, 23], [9, 24], [25, 26, 27], [28, 29, 30], [31, 32], [33, 34, 35, 36], [2, 3], [3, 4, 15], [3, 4], [4, 5, 17, 18, 19, 20], [4, 5, 18, 19, 20], [4, 5, 19, 20], [4, 5, 20], [4, 5], [6, 7], [8, 9, 23], [8, 9], [9, 10], [10, 11, 26, 27], [10, 11, 27], [10, 11], [11, 12, 29, 30], [11, 12, 30], [11, 12], [0, 12, 32], [0, 12], [0, 1, 34, 35, 36], [0, 1, 35, 36], [0, 1, 36], [0, 1]]

private inductive DT where
  | L (cm : ℕ)
  | B (u : ℕ) (cm1 : ℕ) (cm2 : ℕ) (sub : List (ℕ × DT))

private def anySame (cm : ℕ) (c : Bool) : List ℕ → Bool
  | [] => false
  | w :: ws => (cm.testBit w == c) || anySame cm c ws

private def extraHas (cm : ℕ) (v : ℕ) (c : Bool) : List (ℕ × ℕ) → Bool
  | [] => false
  | (a, b) :: ps => (a == v && cm.testBit b == c) || extraHas cm v c ps

private def checkRows (skip : ℕ) (extra : List (ℕ × ℕ)) (cm : ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | v, adj :: rest =>
    (v == skip || anySame cm (cm.testBit v) adj || extraHas cm v (cm.testBit v) extra) &&
    checkRows skip extra cm (v + 1) rest

private def checkLeafExcept (skip : ℕ) (extra : List (ℕ × ℕ)) (cm : ℕ) : Bool :=
  cm.testBit 9 && !cm.testBit 13 && checkRows skip extra cm 0 baseN

private def lookupSub (w : ℕ) : List (ℕ × DT) → Option DT
  | [] => none
  | (k, t) :: rest => if k == w then some t else lookupSub w rest

private def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | w + 1 => p w && allBelow p w

private def checkTree : ℕ → List (ℕ × ℕ) → DT → Bool
  | 0, _, _ => false
  | _ + 1, extra, DT.L cm => checkLeafExcept 37 extra cm
  | fuel + 1, extra, DT.B u cm1 cm2 sub =>
    (cm1 == 0 || checkLeafExcept u extra cm1) &&
    (cm2 == 0 || checkLeafExcept u extra cm2) &&
    Nat.blt u 37 &&
    Nat.ble (baseN.getD u []).length 2 &&
    allBelow (fun w =>
      if w == u || (baseN.getD u []).elem w then true
      else match lookupSub w sub with
        | some ch => checkTree fuel ((u, w) :: extra) ch
        | none =>
          ((cm1 != 0) && (cm1.testBit w == cm1.testBit u)) ||
          ((cm2 != 0) && (cm2.testBit w == cm2.testBit u))) 37

private lemma exists_extra (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 37 →
      (∀ w ∈ baseN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 37 ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card)
    (u : ℕ) (hu : u < 37) (hlen : (baseN.getD u []).length ≤ 2) :
    ∃ w, w ∈ M.getD u [] ∧ w < 37 ∧ w ≠ u ∧ (baseN.getD u []).elem w = false := by
  have ⟨_, hbd, hcard⟩ := hM u hu
  have hsub : ¬ ((M.getD u []).toFinset ⊆ (baseN.getD u []).toFinset) := by
    intro hs
    have h1 := Finset.card_le_card hs
    have h2 : (baseN.getD u []).toFinset.card ≤ (baseN.getD u []).length := List.toFinset_card_le _
    omega
  rw [Finset.not_subset] at hsub
  rcases hsub with ⟨w, hwM, hwN⟩
  rw [List.mem_toFinset] at hwM hwN
  refine ⟨w, hwM, (hbd w hwM).1, (hbd w hwM).2, ?_⟩
  cases h : (baseN.getD u []).elem w
  · rfl
  · exact absurd (List.mem_of_elem_eq_true h) hwN

private lemma anySame_spec (cm : ℕ) (c : Bool) :
    ∀ L : List ℕ, anySame cm c L = true → ∃ w ∈ L, cm.testBit w = c
  | [], h => by cases h
  | w :: ws, h => by
    unfold anySame at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with hw | hws
    · exact ⟨w, by simp, hw⟩
    · rcases anySame_spec cm c ws hws with ⟨y, hy, hcy⟩
      exact ⟨y, by simp [hy], hcy⟩

private lemma extraHas_spec (cm v : ℕ) (c : Bool) :
    ∀ E : List (ℕ × ℕ), extraHas cm v c E = true → ∃ p ∈ E, p.1 = v ∧ cm.testBit p.2 = c
  | [], h => by cases h
  | (a, b) :: ps, h => by
    unfold extraHas at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨ha, hb⟩ | hps
    · exact ⟨(a, b), by simp, ha, hb⟩
    · rcases extraHas_spec cm v c ps hps with ⟨p, hp, h1, h2⟩
      exact ⟨p, by simp [hp], h1, h2⟩

private lemma checkRows_spec (skip : ℕ) (extra : List (ℕ × ℕ)) (cm : ℕ) :
    ∀ (L : List (List ℕ)) (off : ℕ), checkRows skip extra cm off L = true →
      ∀ i : ℕ, i < L.length → off + i ≠ skip →
        anySame cm (cm.testBit (off + i)) (L.getD i []) = true ∨
        extraHas cm (off + i) (cm.testBit (off + i)) extra = true
  | [], _, _, i, hi, _ => by simp at hi
  | adj :: rest, off, h, i, hi, hne => by
    unfold checkRows at h
    simp only [Bool.and_eq_true] at h
    cases i with
    | zero =>
      have h0 := h.1
      simp only [Nat.add_zero] at hne ⊢
      have hsk : (off == skip) = false := beq_eq_false_iff_ne.mpr hne
      rw [hsk] at h0
      simp only [Bool.false_or, Bool.or_eq_true] at h0
      simpa using h0
    | succ k =>
      have hk : k < rest.length := by simpa using hi
      have hrec := checkRows_spec skip extra cm rest (off + 1) h.2 k hk (by omega)
      have heq : off + 1 + k = off + (k + 1) := by omega
      rw [heq] at hrec
      simpa using hrec

private lemma walks_of_valid (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 37 →
      (∀ w ∈ baseN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 37 ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card)
    (cm : ℕ) (hs : cm.testBit 9 = true) (ht : cm.testBit 13 = false)
    (hstep_ex : ∀ v, v < 37 → ∃ w, w ∈ M.getD v [] ∧ cm.testBit w = cm.testBit v) :
    ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  classical
  let step : ℕ → ℕ := fun v =>
    if hv : v < 37 then Classical.choose (hstep_ex v hv) else 0
  have hstep : ∀ v, v < 37 → step v < 37 ∧ cm.testBit (step v) = cm.testBit v ∧ step v ∈ M.getD v [] := by
    intro v hv
    have hsp := Classical.choose_spec (hstep_ex v hv)
    have hst : step v = Classical.choose (hstep_ex v hv) := by simp [step, hv]
    rw [hst]
    exact ⟨((hM v hv).2.1 _ hsp.1).1, hsp.2, hsp.1⟩
  let p : ℕ → ℕ := fun i => Nat.iterate step i 9
  let q : ℕ → ℕ := fun i => Nat.iterate step i 13
  have hp_inv : ∀ i, p i < 37 ∧ cm.testBit (p i) = true := by
    intro i
    induction i with
    | zero =>
      have hs_lt : 9 < 37 := by decide
      exact ⟨hs_lt, hs⟩
    | succ k ih =>
      have hk := hstep (p k) ih.1
      have heq : p (k + 1) = step (p k) := Function.iterate_succ_apply' step k 9
      rw [heq]
      exact ⟨hk.1, hk.2.1.trans ih.2⟩
  have hq_inv : ∀ i, q i < 37 ∧ cm.testBit (q i) = false := by
    intro i
    induction i with
    | zero =>
      have ht_lt : 13 < 37 := by decide
      exact ⟨ht_lt, ht⟩
    | succ k ih =>
      have hk := hstep (q k) ih.1
      have heq : q (k + 1) = step (q k) := Function.iterate_succ_apply' step k 13
      rw [heq]
      exact ⟨hk.1, hk.2.1.trans ih.2⟩
  refine ⟨p, q, rfl, rfl, ?_, ?_⟩
  · intro i
    have hp1 : p (i + 1) = step (p i) := Function.iterate_succ_apply' step i 9
    have hq1 : q (i + 1) = step (q i) := Function.iterate_succ_apply' step i 13
    rw [hp1, hq1]
    exact ⟨(hstep (p i) (hp_inv i).1).2.2, (hstep (q i) (hq_inv i).1).2.2⟩
  · intro i j hij
    have h1 := (hp_inv i).2
    have h2 := (hq_inv j).2
    rw [hij] at h1
    exact Bool.false_ne_true (h2.symm.trans h1)

private lemma walks_of_checkLeafExcept (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 37 →
      (∀ w ∈ baseN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 37 ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card)
    (extra : List (ℕ × ℕ))
    (hex : ∀ p ∈ extra, p.2 ∈ M.getD p.1 [])
    (skip cm : ℕ) (hok : checkLeafExcept skip extra cm = true)
    (hskip : skip < 37 → ∃ w, w ∈ M.getD skip [] ∧ cm.testBit w = cm.testBit skip) :
    ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  unfold checkLeafExcept at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
  rcases hok with ⟨⟨hs, ht⟩, hrows⟩
  have hlen : baseN.length = 37 := by decide
  apply walks_of_valid M hM cm hs ht
  intro v hv
  by_cases hvs : v = skip
  · subst hvs; exact hskip hv
  · have hv' : v < baseN.length := by omega
    have hrow := checkRows_spec skip extra cm baseN 0 hrows v hv' (by omega)
    simp only [Nat.zero_add] at hrow
    rcases hrow with ha | he
    · rcases anySame_spec cm (cm.testBit v) (baseN.getD v []) ha with ⟨w, hw, hcw⟩
      exact ⟨w, (hM v hv).1 w hw, hcw⟩
    · rcases extraHas_spec cm v (cm.testBit v) extra he with ⟨p, hp, hp1, hp2⟩
      have hpM := hex p hp
      rw [hp1] at hpM
      exact ⟨p.2, hpM, hp2⟩

private lemma allBelow_spec (p : ℕ → Bool) :
    ∀ k : ℕ, allBelow p k = true → ∀ w < k, p w = true
  | 0, _, w, hw => by omega
  | k + 1, h, w, hw => by
    unfold allBelow at h
    simp only [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hw with hlt | rfl
    · exact allBelow_spec p k h.2 w hlt
    · exact h.1

private lemma walks_of_checkTree (M : List (List ℕ))
    (hM : ∀ v : ℕ, v < 37 →
      (∀ w ∈ baseN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 37 ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card)
    (fuel : ℕ) :
    ∀ (T : DT) (extra : List (ℕ × ℕ)),
      (∀ p ∈ extra, p.2 ∈ M.getD p.1 []) →
      checkTree fuel extra T = true →
      ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 13 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  induction fuel with
  | zero =>
    intro T extra _ hok
    simp [checkTree] at hok
  | succ f ih =>
    intro T extra hex hok
    cases T with
    | L cm =>
      exact walks_of_checkLeafExcept M hM extra hex 37 cm (by simpa [checkTree] using hok) (by intro h; omega)
    | B u cm1 cm2 sub =>
      unfold checkTree at hok
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at hok
      rcases hok with ⟨⟨⟨⟨hok1, hok2⟩, hu⟩, hlen⟩, htarg⟩
      obtain ⟨w, hwM, hwn, hwu, hwnot⟩ := exists_extra M hM u hu hlen
      have hw_ok := allBelow_spec _ 37 htarg w hwn
      rw [beq_eq_false_iff_ne.mpr hwu, hwnot] at hw_ok
      simp only [Bool.false_eq_true, or_self, ↓reduceIte] at hw_ok
      have hex' : ∀ p ∈ ((u, w) :: extra), p.2 ∈ M.getD p.1 [] := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hwM
        · exact hex p hp'
      cases hfind : lookupSub w sub with
      | some ch =>
        rw [hfind] at hw_ok
        exact ih ch ((u, w) :: extra) hex' hw_ok
      | none =>
        rw [hfind] at hw_ok
        simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hw_ok
        rcases hw_ok with ⟨hne1, hcol1⟩ | ⟨hne2, hcol2⟩
        · have hcm1 : checkLeafExcept u extra cm1 = true := by
            rcases hok1 with h0 | h1
            · exact absurd (beq_iff_eq.mp h0) hne1
            · exact h1
          exact walks_of_checkLeafExcept M hM extra hex u cm1 hcm1 (fun _ => ⟨w, hwM, hcol1⟩)
        · have hcm2 : checkLeafExcept u extra cm2 = true := by
            rcases hok2 with h0 | h2
            · exact absurd (beq_iff_eq.mp h0) hne2
            · exact h2
          exact walks_of_checkLeafExcept M hM extra hex u cm2 hcm2 (fun _ => ⟨w, hwM, hcol2⟩)

private def proofTree : DT :=
  DT.B 23 67617409877 137427394391 [
   (0, DT.B 21 67621604053 137435783127 [
    (0, DT.B 36 137435799508 137436323796 [
     (3, DT.B 13 67628927661 137436782556 [
      (7, DT.L 137430556540),
      (9, DT.B 1 137435766738 67627846307 [
       (3, DT.B 32 67628911274 8586776532 [
        (13, DT.B 27 132053422763 265274324 [
         (13, DT.B 30 2144323540 136348392104 [
          (3, DT.B 0 67628911273 136345279190 [
           (4, DT.B 15 137434816454 137436749786 [
            (17, DT.L 137436684250),
            (18, DT.L 137436553178),
            (19, DT.L 137436291034),
            (20, DT.L 137435766746)
           ]),
           (6, DT.B 4 137427410710 137430523754 [
            (3, DT.L 137437847521),
            (20, DT.L 137437863915),
            (21, DT.L 137436815338)
           ]),
           (12, DT.L 136347327137),
           (15, DT.L 137435766742),
           (36, DT.L 68716322774)
          ]),
          (5, DT.B 20 137436815306 2146387952 [
           (21, DT.L 2144323572)
          ]),
          (20, DT.L 2144847828),
          (21, DT.B 5 137428426538 2145388480 [
           (7, DT.L 2138031956),
           (23, DT.L 2138032084)
          ]),
          (31, DT.L 134200908458),
          (32, DT.L 132053424811),
          (33, DT.L 127758457514),
          (34, DT.L 119168522922),
          (35, DT.L 101988653738),
          (36, DT.L 67628915370)
         ]),
         (30, DT.L 132590293675),
         (32, DT.L 134200906410)
        ]),
        (36, DT.L 101988649642)
       ]),
       (15, DT.L 137435783122),
       (20, DT.L 137436291026)
      ]),
      (11, DT.L 133143975932),
      (15, DT.L 67628911277),
      (17, DT.L 137436717020),
      (18, DT.L 137436585948),
      (19, DT.L 137436323804),
      (20, DT.L 137435799516),
      (22, DT.L 137426362236),
      (23, DT.L 137430556668),
      (25, DT.L 133110421500),
      (26, DT.L 133076867068),
      (27, DT.L 133009758204),
      (28, DT.L 68451028989),
      (29, DT.L 68182593533),
      (31, DT.L 66571980797),
      (32, DT.L 64424497149),
      (33, DT.L 128849010685),
      (34, DT.L 120259076093),
      (35, DT.L 103079206909)
     ]),
     (5, DT.B 20 67627895477 137425313652 [
      (2, DT.L 137437863920),
      (9, DT.B 13 67628927631 137426362236 [
       (9, DT.B 1 137436831690 67628911243 [
        (4, DT.L 137435766738),
        (5, DT.B 32 67628911274 8586776532 [
         (13, DT.B 27 132053422763 265274324 [
          (13, DT.B 30 2144323540 136348392104 [
           (3, DT.L 2145339336),
           (5, DT.B 24 62260201130 137421069987 [
            (1, DT.L 137422134952),
            (5, DT.B 4 137421119127 137437847523 [
             (8, DT.B 6 137410633303 137435799447 [
              (23, DT.L 137414827607),
              (24, DT.L 137421119383)
             ]),
             (24, DT.B 8 66570931863 137438912170 [
              (1, DT.L 137437896341),
              (7, DT.L 137429507607),
              (10, DT.L 136364153495),
              (11, DT.L 133142926999),
              (14, DT.L 137437879959),
              (16, DT.L 137438879383),
              (17, DT.L 137438813847),
              (18, DT.L 137438682775),
              (19, DT.L 137438420631),
              (21, DT.L 137435799191),
              (22, DT.L 137433702039),
              (23, DT.L 137429507735),
              (25, DT.L 137270124183),
              (26, DT.L 137236569751),
              (27, DT.L 137303678615),
              (28, DT.L 136095719063),
              (29, DT.L 135827283607),
              (30, DT.L 136364154519),
              (32, DT.L 133142929047),
              (33, DT.L 60128485015),
              (34, DT.L 51538550423),
              (35, DT.L 34358681239)
             ])
            ]),
            (7, DT.L 137413746219),
            (16, DT.L 137422069419),
            (17, DT.L 137422003883),
            (18, DT.L 137421872811),
            (19, DT.L 137421610667),
            (21, DT.B 4 137419021975 137420037866 [
             (3, DT.L 137437847523),
             (20, DT.L 137437847523)
            ]),
            (22, DT.L 137417940651),
            (23, DT.L 137413746347),
            (25, DT.L 137254362795),
            (26, DT.L 137220808363),
            (27, DT.L 137287917227),
            (28, DT.L 132858730155),
            (29, DT.L 132590294699),
            (30, DT.L 132053423787),
            (33, DT.L 128832200362),
            (34, DT.L 120242265770),
            (35, DT.L 103062396586)
           ]),
           (20, DT.L 2144847828),
           (21, DT.B 5 137428426538 2147436488 [
            (7, DT.L 2138031956),
            (23, DT.L 2138032084)
           ]),
           (31, DT.L 134200908458),
           (32, DT.L 132053424811),
           (33, DT.L 127758457514),
           (34, DT.L 119168522922),
           (35, DT.L 101988653738),
           (36, DT.L 67628915370)
          ]),
          (30, DT.L 132590293675),
          (32, DT.L 134200906410)
         ]),
         (36, DT.L 101988649642)
        ])
       ]),
       (11, DT.L 133143975932),
       (15, DT.L 67628911247),
       (16, DT.L 67628878479),
       (17, DT.L 67628812943),
       (18, DT.L 67628681871),
       (19, DT.L 67628419727),
       (20, DT.L 67627895469),
       (21, DT.L 137436848124),
       (25, DT.L 133110421500),
       (26, DT.L 133076867068),
       (27, DT.L 133009758204),
       (28, DT.L 68451028989),
       (29, DT.L 68182593533),
       (31, DT.L 66571980797),
       (32, DT.L 64424497149),
       (33, DT.L 128849010685),
       (34, DT.L 120259076093),
       (35, DT.L 103079206909)
      ]),
      (11, DT.L 133142927348),
      (14, DT.L 137437880311),
      (15, DT.L 137437863920),
      (16, DT.L 137437831159),
      (17, DT.L 137437765623),
      (18, DT.L 137437634551),
      (19, DT.L 137437372407),
      (21, DT.L 137435799540),
      (25, DT.L 133109372916),
      (26, DT.L 133075818484),
      (27, DT.L 133008709620),
      (28, DT.L 68449980405),
      (29, DT.L 68181544949),
      (31, DT.L 66570932213),
      (32, DT.L 64423448565),
      (33, DT.L 128847962101),
      (34, DT.L 120258027509),
      (35, DT.L 103078158325)
     ]),
     (13, DT.B 1 137435766738 67628911275 [
      (15, DT.L 137435783122)
     ]),
     (21, DT.B 5 137436864448 67627895509 [
      (7, DT.L 137429507924),
      (9, DT.B 20 67625798327 137425313652 [
       (2, DT.L 137437863920),
       (9, DT.B 13 67626846863 137426362236 [
        (9, DT.B 1 137435766738 67626814123 [
         (15, DT.L 137428442922),
         (21, DT.B 32 67628911274 8586776532 [
          (13, DT.B 30 2144323540 136348392104 [
           (3, DT.L 2136950568),
           (5, DT.L 2136950568),
           (20, DT.L 2144847828),
           (21, DT.B 27 132053422763 265274324 [
            (13, DT.B 24 62260201130 137421069987 [
             (1, DT.L 137422134952),
             (5, DT.L 137422134923),
             (7, DT.L 137413746219),
             (16, DT.L 137422069419),
             (17, DT.L 137422003883),
             (18, DT.L 137421872811),
             (19, DT.L 137421610667),
             (21, DT.B 8 62276978346 137437847203 [
              (1, DT.L 137438912168),
              (5, DT.L 137438912139),
              (7, DT.L 137430523435),
              (10, DT.B 6 137410633303 137437847459 [
               (5, DT.L 137438912395),
               (21, DT.B 4 137435799447 137437847523 [
                (21, DT.L 67644672661)
               ]),
               (23, DT.L 137414827607),
               (24, DT.L 136353667671)
              ]),
              (16, DT.L 137438846635),
              (17, DT.L 137438781099),
              (18, DT.L 137438650027),
              (19, DT.L 137438387883),
              (21, DT.B 6 137427410519 137437847459 [
               (5, DT.L 137438912395),
               (21, DT.B 4 137435799447 137437847523 [
                (21, DT.L 67627895445)
               ]),
               (23, DT.L 137431604823)
              ]),
              (22, DT.L 137434717867),
              (23, DT.L 137430523563),
              (25, DT.L 137271140011),
              (26, DT.L 137237585579),
              (27, DT.L 137304694443),
              (28, DT.L 132875507371),
              (29, DT.L 132607071915),
              (30, DT.L 132070201003),
              (33, DT.L 128848977578),
              (34, DT.L 120259042986),
              (35, DT.L 103079173802)
             ]),
             (22, DT.L 137417940651),
             (23, DT.L 137413746347),
             (25, DT.L 137254362795),
             (26, DT.L 137220808363),
             (27, DT.L 137287917227),
             (28, DT.L 132858730155),
             (29, DT.L 132590294699),
             (30, DT.L 132053423787),
             (33, DT.L 128832200362),
             (34, DT.L 120242265770),
             (35, DT.L 103062396586)
            ]),
            (30, DT.L 132590293675),
            (32, DT.L 134200906410)
           ]),
           (31, DT.L 134200908458),
           (32, DT.L 132053424811),
           (33, DT.L 127758457514),
           (34, DT.L 119168522922),
           (35, DT.L 101988653738),
           (36, DT.L 67628915370)
          ]),
          (36, DT.L 101988649642)
         ])
        ]),
        (11, DT.L 133143975932),
        (14, DT.L 67626830511),
        (15, DT.L 67626814127),
        (16, DT.L 67626781359),
        (17, DT.L 67626715823),
        (18, DT.L 67626584751),
        (19, DT.L 67626322607),
        (20, DT.L 67625798319),
        (25, DT.L 133110421500),
        (26, DT.L 133076867068),
        (27, DT.L 133009758204),
        (28, DT.L 68451028989),
        (29, DT.L 68182593533),
        (31, DT.L 66571980797),
        (32, DT.L 64424497149),
        (33, DT.L 128849010685),
        (34, DT.L 120259076093),
        (35, DT.L 103079206909)
       ]),
       (11, DT.L 133142927348),
       (14, DT.L 137437880311),
       (15, DT.L 137437863920),
       (16, DT.L 137437831159),
       (17, DT.L 137437765623),
       (18, DT.L 137437634551),
       (19, DT.L 137437372407),
       (25, DT.L 133109372916),
       (26, DT.L 133075818484),
       (27, DT.L 133008709620),
       (28, DT.L 68449980405),
       (29, DT.L 68181544949),
       (31, DT.L 66570932213),
       (32, DT.L 64423448565),
       (33, DT.L 128847962101),
       (34, DT.L 120258027509),
       (35, DT.L 103078158325)
      ]),
      (11, DT.L 133142927316),
      (22, DT.L 137425313620),
      (23, DT.L 137429508052),
      (25, DT.L 133109372884),
      (26, DT.L 133075818452),
      (27, DT.L 133008709588),
      (28, DT.L 68449980373),
      (29, DT.L 68181544917),
      (31, DT.L 66570932181),
      (32, DT.L 64423448533),
      (33, DT.L 128847962069),
      (34, DT.L 120258027477),
      (35, DT.L 103078158293)
     ])
    ]),
    (2, DT.B 0 137435766737 137427410774 [
     (15, DT.L 137435783121)
    ]),
    (4, DT.B 15 137434816455 67627895461 [
     (13, DT.B 1 137438912507 137427394386 []),
     (20, DT.L 67628419749)
    ]),
    (9, DT.B 36 137427410772 137430523688 [
     (7, DT.B 1 137430540074 137427378002 [
      (0, DT.L 67620522539),
      (7, DT.B 32 67628911274 8578387796 [
       (13, DT.B 30 2139047720 136348392104 [
        (7, DT.B 27 132053422763 256885588 [
         (13, DT.B 24 137417989763 62260201130 [
          (1, DT.L 137422134952),
          (7, DT.B 6 137410633303 137434767235 [
           (23, DT.L 137414827607),
           (24, DT.B 8 66560446039 137438912170 [
            (1, DT.L 137427410517),
            (10, DT.L 136353667671),
            (11, DT.L 133132441175),
            (14, DT.L 137427394135),
            (16, DT.L 137428393559),
            (17, DT.L 137428328023),
            (18, DT.L 137428196951),
            (19, DT.L 137427934807),
            (22, DT.L 137431604823),
            (25, DT.L 137259638359),
            (26, DT.L 137226083927),
            (27, DT.L 137293192791),
            (28, DT.L 136085233239),
            (29, DT.L 135816797783),
            (30, DT.L 136353668695),
            (32, DT.L 133132443223),
            (33, DT.L 60117999191),
            (34, DT.L 51528064599),
            (35, DT.L 34348195415)
           ])
          ]),
          (22, DT.L 137417940651),
          (23, DT.L 137413746347),
          (25, DT.L 137254362795),
          (26, DT.L 137220808363),
          (27, DT.L 137287917227),
          (28, DT.L 132858730155),
          (29, DT.L 132590294699),
          (30, DT.L 132053423787),
          (33, DT.L 128832200362),
          (34, DT.L 120242265770),
          (35, DT.L 103062396586)
         ]),
         (30, DT.L 132590293675),
         (32, DT.L 134200906410)
        ]),
        (23, DT.L 136340003499),
        (31, DT.L 134200908458),
        (32, DT.L 132053424811),
        (33, DT.L 127758457514),
        (34, DT.L 119168522922),
        (35, DT.L 101988653738),
        (36, DT.L 67628915370)
       ]),
       (36, DT.L 101988649642)
      ]),
      (23, DT.L 67624716843)
     ]),
     (13, DT.B 1 137430540074 67628911275 [
      (4, DT.L 137427378002),
      (6, DT.L 137427378002)
     ]),
     (23, DT.B 1 137430540074 67620522667 [
      (4, DT.L 137427378002),
      (6, DT.L 137427378002),
      (23, DT.B 32 67628911274 8578387796 [
       (13, DT.B 30 2139047720 136348392104 [
        (7, DT.L 136344197675),
        (23, DT.B 27 132053422763 256885588 [
         (13, DT.B 24 137417989763 62260201130 [
          (1, DT.L 137422134952),
          (7, DT.L 137417940523),
          (22, DT.L 137417940651),
          (23, DT.B 6 137410633303 137434767235 [
           (23, DT.L 67621603925),
           (24, DT.B 8 66560446039 137438912170 [
            (1, DT.L 137427410517),
            (10, DT.L 136353667671),
            (11, DT.L 133132441175),
            (14, DT.L 137427394135),
            (16, DT.L 137428393559),
            (17, DT.L 137428328023),
            (18, DT.L 137428196951),
            (19, DT.L 137427934807),
            (22, DT.L 137431604823),
            (25, DT.L 137259638359),
            (26, DT.L 137226083927),
            (27, DT.L 137293192791),
            (28, DT.L 136085233239),
            (29, DT.L 135816797783),
            (30, DT.L 136353668695),
            (32, DT.L 133132443223),
            (33, DT.L 60117999191),
            (34, DT.L 51528064599),
            (35, DT.L 34348195415)
           ])
          ]),
          (25, DT.L 137254362795),
          (26, DT.L 137220808363),
          (27, DT.L 137287917227),
          (28, DT.L 132858730155),
          (29, DT.L 132590294699),
          (30, DT.L 132053423787),
          (33, DT.L 128832200362),
          (34, DT.L 120242265770),
          (35, DT.L 103062396586)
         ]),
         (30, DT.L 132590293675),
         (32, DT.L 134200906410)
        ]),
        (31, DT.L 134200908458),
        (32, DT.L 132053424811),
        (33, DT.L 127758457514),
        (34, DT.L 119168522922),
        (35, DT.L 101988653738),
        (36, DT.L 67628915370)
       ]),
       (36, DT.L 101988649642)
      ])
     ])
    ]),
    (11, DT.B 32 8578387796 124550895573 [
     (7, DT.L 7499369128),
     (23, DT.L 7499369128),
     (34, DT.L 115960960981),
     (35, DT.L 98781091797),
     (36, DT.L 64421353429)
    ]),
    (15, DT.L 137435766743),
    (16, DT.L 137436782551),
    (17, DT.L 137436717015),
    (18, DT.L 137436585943),
    (19, DT.L 137436323799),
    (23, DT.L 67617409749),
    (25, DT.L 67609021397),
    (26, DT.L 67575466965),
    (27, DT.L 67508358101),
    (28, DT.L 68447883221),
    (29, DT.L 68179447765),
    (31, DT.L 66568835029),
    (32, DT.L 64421351381),
    (33, DT.L 128845864917),
    (34, DT.L 120255930325),
    (35, DT.L 103076061141)
   ]),
   (2, DT.B 0 137427378001 67628911273 [
    (13, DT.B 21 67621604053 133107275734 [
     (2, DT.B 20 67619506741 133109372918 [
      (2, DT.B 13 67626846861 133110421502 [
       (7, DT.L 67620555325),
       (9, DT.B 1 137437863923 137437880307 [
        (3, DT.B 36 137437863920 67628911275 [
         (3, DT.B 30 2146387952 136348392104 [
          (3, DT.B 32 67628911274 8588857328 [
           (2, DT.B 27 132053422763 267338736 [
            (2, DT.B 5 137428426539 137437863895 [
             (2, DT.B 24 62260201130 137254362795 [
              (1, DT.L 137422134952),
              (3, DT.B 15 137421119143 137438912507 [
               (6, DT.B 4 137421119127 137421119207 []),
               (8, DT.B 6 137410633303 137435799463 [
                (5, DT.L 137438420871),
                (23, DT.L 137414827607),
                (24, DT.L 137421119399)
               ]),
               (20, DT.L 137421643431),
               (24, DT.B 8 66570931879 133143942827 [
                (0, DT.L 137437896358),
                (1, DT.L 137437896357),
                (5, DT.L 137438420615),
                (7, DT.L 137429507623),
                (10, DT.L 136364153511),
                (14, DT.L 137437879975),
                (16, DT.L 137438879399),
                (17, DT.L 137438813863),
                (18, DT.L 137438682791),
                (19, DT.L 137438420647),
                (21, DT.L 137435799207),
                (22, DT.L 137433702055),
                (23, DT.L 137429507751),
                (25, DT.L 137271140011),
                (26, DT.L 137237585579),
                (27, DT.L 137304694443),
                (28, DT.L 136095719079),
                (29, DT.L 135827283623),
                (30, DT.L 136364154535),
                (33, DT.L 60128485031),
                (34, DT.L 51538550439),
                (35, DT.L 34358681255)
               ])
              ]),
              (5, DT.B 15 137421643399 137422135003 [
               (6, DT.B 4 137421119127 137428426523 [
                (13, DT.L 137437896679)
               ]),
               (19, DT.L 137421905543)
              ]),
              (7, DT.B 15 137412730407 137413746555 [
               (6, DT.B 4 137428426523 137430523755 [
                (21, DT.L 137412730391)
               ]),
               (8, DT.B 6 137410633303 137435799463 [
                (5, DT.L 137438420871),
                (23, DT.L 137414827607),
                (24, DT.L 136347376551)
               ]),
               (20, DT.L 137413254695)
              ]),
              (14, DT.L 137422151339),
              (16, DT.L 137422069419),
              (17, DT.L 137422003883),
              (18, DT.L 137421872811),
              (19, DT.L 137421610667),
              (20, DT.L 137421086379),
              (21, DT.B 15 137419021991 137420037883 [
               (6, DT.B 4 137419021975 137428426523 [
                (13, DT.L 137437896679),
                (21, DT.L 137436815339)
               ]),
               (20, DT.L 137419546279)
              ]),
              (22, DT.L 137417940651),
              (23, DT.L 137413746347),
              (26, DT.L 137220808363),
              (28, DT.L 132858730155),
              (29, DT.L 132590294699),
              (30, DT.L 132053423787),
              (33, DT.L 128832200362),
              (34, DT.L 120242265770),
              (35, DT.L 103062396586)
             ]),
             (4, DT.B 15 137438420935 137436815323 [
              (19, DT.L 137438683079)
             ]),
             (7, DT.B 24 62260201130 137254362795 [
              (1, DT.L 137422134952),
              (3, DT.B 15 137421119143 137438912507 [
               (6, DT.B 4 137421119127 137421119207 []),
               (8, DT.B 6 137412730455 137421119399 [
                (5, DT.L 137438420871),
                (23, DT.L 137416924759)
               ]),
               (20, DT.L 137421643431),
               (24, DT.B 8 66570931879 133143942827 [
                (0, DT.L 137437896358),
                (1, DT.L 137437896357),
                (5, DT.L 137438420615),
                (7, DT.L 137429507623),
                (10, DT.L 136364153511),
                (14, DT.L 137437879975),
                (16, DT.L 137438879399),
                (17, DT.L 137438813863),
                (18, DT.L 137438682791),
                (19, DT.L 137438420647),
                (21, DT.L 137435799207),
                (22, DT.L 137433702055),
                (23, DT.L 137429507751),
                (25, DT.L 137271140011),
                (26, DT.L 137237585579),
                (27, DT.L 137304694443),
                (28, DT.L 136095719079),
                (29, DT.L 135827283623),
                (30, DT.L 136364154535),
                (33, DT.L 60128485031),
                (34, DT.L 51538550439),
                (35, DT.L 34358681255)
               ])
              ]),
              (5, DT.B 15 137421643399 137420037851 [
               (6, DT.B 4 137421119127 137428426523 [
                (13, DT.L 137437896679)
               ]),
               (19, DT.L 137421905543)
              ]),
              (7, DT.B 15 137412730407 137413746555 [
               (6, DT.B 4 137428426523 137430523755 [
                (21, DT.L 137412730391)
               ]),
               (8, DT.B 6 137412730455 136347376551 [
                (5, DT.L 137438420871),
                (23, DT.L 137416924759)
               ]),
               (20, DT.L 137413254695)
              ]),
              (14, DT.L 137422151339),
              (16, DT.L 137422069419),
              (17, DT.L 137422003883),
              (18, DT.L 137421872811),
              (19, DT.L 137421610667),
              (20, DT.L 137421086379),
              (21, DT.L 137420037803),
              (22, DT.L 137417940651),
              (23, DT.L 137413746347),
              (26, DT.L 137220808363),
              (28, DT.L 132858730155),
              (29, DT.L 132590294699),
              (30, DT.L 132053423787),
              (33, DT.L 128832200362),
              (34, DT.L 120242265770),
              (35, DT.L 103062396586)
             ]),
             (23, DT.L 136338987735)
            ]),
            (13, DT.B 5 137428426539 137437863895 [
             (2, DT.B 24 62260201130 137254362795 [
              (1, DT.L 137422134952),
              (3, DT.B 15 137421119143 137438912507 [
               (6, DT.B 4 137421119127 137421119207 []),
               (8, DT.B 6 137410633303 137435799463 [
                (5, DT.L 137438420871),
                (23, DT.L 137414827607),
                (24, DT.L 137421119399)
               ]),
               (20, DT.L 137421643431),
               (24, DT.B 8 66570931879 133143942827 [
                (0, DT.L 137437896358),
                (1, DT.L 137437896357),
                (5, DT.L 137438420615),
                (7, DT.L 137429507623),
                (10, DT.L 136364153511),
                (14, DT.L 137437879975),
                (16, DT.L 137438879399),
                (17, DT.L 137438813863),
                (18, DT.L 137438682791),
                (19, DT.L 137438420647),
                (21, DT.L 137435799207),
                (22, DT.L 137433702055),
                (23, DT.L 137429507751),
                (25, DT.L 137270124199),
                (26, DT.L 137236569767),
                (27, DT.L 137303678631),
                (28, DT.L 136095719079),
                (29, DT.L 135827283623),
                (30, DT.L 136364154535),
                (33, DT.L 60128485031),
                (34, DT.L 51538550439),
                (35, DT.L 34358681255)
               ])
              ]),
              (5, DT.B 15 137421643399 137422135003 [
               (6, DT.B 4 137421119127 137428426523 [
                (13, DT.L 137437896679)
               ]),
               (19, DT.L 137421905543)
              ]),
              (7, DT.B 15 137412730407 137413746555 [
               (6, DT.B 4 137428426523 137430523755 [
                (21, DT.L 137412730391)
               ]),
               (8, DT.B 6 137410633303 137435799463 [
                (5, DT.L 137438420871),
                (23, DT.L 137414827607),
                (24, DT.L 136347376551)
               ]),
               (20, DT.L 137413254695)
              ]),
              (14, DT.L 137422151339),
              (16, DT.L 137422069419),
              (17, DT.L 137422003883),
              (18, DT.L 137421872811),
              (19, DT.L 137421610667),
              (20, DT.L 137421086379),
              (21, DT.B 15 137419021991 137420037883 [
               (6, DT.B 4 137419021975 137428426523 [
                (13, DT.L 137437896679),
                (21, DT.L 137436815339)
               ]),
               (20, DT.L 137419546279)
              ]),
              (22, DT.L 137417940651),
              (23, DT.L 137413746347),
              (26, DT.L 137220808363),
              (28, DT.L 132858730155),
              (29, DT.L 132590294699),
              (30, DT.L 132053423787),
              (33, DT.L 128832200362),
              (34, DT.L 120242265770),
              (35, DT.L 103062396586)
             ]),
             (4, DT.B 15 137438420935 137436815323 [
              (19, DT.L 137438683079)
             ]),
             (7, DT.B 24 62260201130 137254362795 [
              (1, DT.L 137422134952),
              (3, DT.B 15 137421119143 137438912507 [
               (6, DT.B 4 137421119127 137421119207 []),
               (8, DT.B 6 137412730455 137421119399 [
                (5, DT.L 137438420871),
                (23, DT.L 137416924759)
               ]),
               (20, DT.L 137421643431),
               (24, DT.B 8 66570931879 133143942827 [
                (0, DT.L 137437896358),
                (1, DT.L 137437896357),
                (5, DT.L 137438420615),
                (7, DT.L 137429507623),
                (10, DT.L 136364153511),
                (14, DT.L 137437879975),
                (16, DT.L 137438879399),
                (17, DT.L 137438813863),
                (18, DT.L 137438682791),
                (19, DT.L 137438420647),
                (21, DT.L 137435799207),
                (22, DT.L 137433702055),
                (23, DT.L 137429507751),
                (25, DT.L 137270124199),
                (26, DT.L 137236569767),
                (27, DT.L 137303678631),
                (28, DT.L 136095719079),
                (29, DT.L 135827283623),
                (30, DT.L 136364154535),
                (33, DT.L 60128485031),
                (34, DT.L 51538550439),
                (35, DT.L 34358681255)
               ])
              ]),
              (5, DT.B 15 137421643399 137420037851 [
               (6, DT.B 4 137421119127 137428426523 [
                (13, DT.L 137437896679)
               ]),
               (19, DT.L 137421905543)
              ]),
              (7, DT.B 15 137412730407 137413746555 [
               (6, DT.B 4 137428426523 137430523755 [
                (21, DT.L 137412730391)
               ]),
               (8, DT.B 6 137412730455 136347376551 [
                (5, DT.L 137438420871),
                (23, DT.L 137416924759)
               ]),
               (20, DT.L 137413254695)
              ]),
              (14, DT.L 137422151339),
              (16, DT.L 137422069419),
              (17, DT.L 137422003883),
              (18, DT.L 137421872811),
              (19, DT.L 137421610667),
              (20, DT.L 137421086379),
              (21, DT.L 137420037803),
              (22, DT.L 137417940651),
              (23, DT.L 137413746347),
              (26, DT.L 137220808363),
              (28, DT.L 132858730155),
              (29, DT.L 132590294699),
              (30, DT.L 132053423787),
              (33, DT.L 128832200362),
              (34, DT.L 120242265770),
              (35, DT.L 103062396586)
             ]),
             (23, DT.L 136338987735)
            ]),
            (15, DT.L 132053439147),
            (30, DT.L 132590293675),
            (32, DT.L 134200906410)
           ]),
           (13, DT.B 27 132053422763 267338736 [
            (2, DT.B 5 137428426539 137437863895 [
             (2, DT.B 24 62260201130 137254362795 [
              (1, DT.L 137422134952),
              (3, DT.B 15 137421119143 137438912507 [
               (6, DT.B 4 137421119127 137421119207 []),
               (8, DT.B 6 137410633303 137435799463 [
                (5, DT.L 137438420871),
                (23, DT.L 137414827607),
                (24, DT.L 137421119399)
               ]),
               (20, DT.L 137421643431),
               (24, DT.B 8 66570931879 137271140011 [
                (0, DT.L 137437896358),
                (1, DT.L 137437896357),
                (5, DT.L 137438420615),
                (7, DT.L 137429507623),
                (10, DT.L 136364153511),
                (11, DT.L 133142927015),
                (14, DT.L 137437879975),
                (16, DT.L 137438879399),
                (17, DT.L 137438813863),
                (18, DT.L 137438682791),
                (19, DT.L 137438420647),
                (21, DT.L 137435799207),
                (22, DT.L 137433702055),
                (23, DT.L 137429507751),
                (26, DT.L 137237585579),
                (28, DT.L 136095719079),
                (29, DT.L 135827283623),
                (30, DT.L 136364154535),
                (32, DT.L 133142929063),
                (33, DT.L 60128485031),
                (34, DT.L 51538550439),
                (35, DT.L 34358681255)
               ])
              ]),
              (5, DT.B 15 137421643399 137422135003 [
               (6, DT.B 4 137421119127 137428426523 [
                (13, DT.L 137437896679)
               ]),
               (19, DT.L 137421905543)
              ]),
              (7, DT.B 15 137412730407 137413746555 [
               (6, DT.B 4 137428426523 137430523755 [
                (21, DT.L 137412730391)
               ]),
               (8, DT.B 6 137410633303 137435799463 [
                (5, DT.L 137438420871),
                (23, DT.L 137414827607),
                (24, DT.L 136347376551)
               ]),
               (20, DT.L 137413254695)
              ]),
              (14, DT.L 137422151339),
              (16, DT.L 137422069419),
              (17, DT.L 137422003883),
              (18, DT.L 137421872811),
              (19, DT.L 137421610667),
              (20, DT.L 137421086379),
              (21, DT.B 15 137419021991 137420037883 [
               (6, DT.B 4 137419021975 137428426523 [
                (13, DT.L 137437896679),
                (21, DT.L 137436815339)
               ]),
               (20, DT.L 137419546279)
              ]),
              (22, DT.L 137417940651),
              (23, DT.L 137413746347),
              (26, DT.L 137220808363),
              (28, DT.L 132858730155),
              (29, DT.L 132590294699),
              (30, DT.L 132053423787),
              (33, DT.L 128832200362),
              (34, DT.L 120242265770),
              (35, DT.L 103062396586)
             ]),
             (4, DT.B 15 137438420935 137436815323 [
              (19, DT.L 137438683079)
             ]),
             (7, DT.B 24 62260201130 137254362795 [
              (1, DT.L 137422134952),
              (3, DT.B 15 137421119143 137438912507 [
               (6, DT.B 4 137421119127 137421119207 []),
               (8, DT.B 6 137412730455 137421119399 [
                (5, DT.L 137438420871),
                (23, DT.L 137416924759)
               ]),
               (20, DT.L 137421643431),
               (24, DT.B 8 66570931879 137271140011 [
                (0, DT.L 137437896358),
                (1, DT.L 137437896357),
                (5, DT.L 137438420615),
                (7, DT.L 137429507623),
                (10, DT.L 136364153511),
                (11, DT.L 133142927015),
                (14, DT.L 137437879975),
                (16, DT.L 137438879399),
                (17, DT.L 137438813863),
                (18, DT.L 137438682791),
                (19, DT.L 137438420647),
                (21, DT.L 137435799207),
                (22, DT.L 137433702055),
                (23, DT.L 137429507751),
                (26, DT.L 137237585579),
                (28, DT.L 136095719079),
                (29, DT.L 135827283623),
                (30, DT.L 136364154535),
                (32, DT.L 133142929063),
                (33, DT.L 60128485031),
                (34, DT.L 51538550439),
                (35, DT.L 34358681255)
               ])
              ]),
              (5, DT.B 15 137421643399 137420037851 [
               (6, DT.B 4 137421119127 137428426523 [
                (13, DT.L 137437896679)
               ]),
               (19, DT.L 137421905543)
              ]),
              (7, DT.B 15 137412730407 137413746555 [
               (6, DT.B 4 137428426523 137430523755 [
                (21, DT.L 137412730391)
               ]),
               (8, DT.B 6 137412730455 136347376551 [
                (5, DT.L 137438420871),
                (23, DT.L 137416924759)
               ]),
               (20, DT.L 137413254695)
              ]),
              (14, DT.L 137422151339),
              (16, DT.L 137422069419),
              (17, DT.L 137422003883),
              (18, DT.L 137421872811),
              (19, DT.L 137421610667),
              (20, DT.L 137421086379),
              (21, DT.L 137420037803),
              (22, DT.L 137417940651),
              (23, DT.L 137413746347),
              (26, DT.L 137220808363),
              (28, DT.L 132858730155),
              (29, DT.L 132590294699),
              (30, DT.L 132053423787),
              (33, DT.L 128832200362),
              (34, DT.L 120242265770),
              (35, DT.L 103062396586)
             ]),
             (23, DT.L 136338987735)
            ]),
            (13, DT.B 5 137428426539 137437863895 [
             (2, DT.B 24 62260201130 137254362795 [
              (1, DT.L 137422134952),
              (3, DT.B 15 137421119143 137438912507 [
               (6, DT.B 4 137421119127 137421119207 []),
               (8, DT.B 6 137410633303 137435799463 [
                (5, DT.L 137438420871),
                (23, DT.L 137414827607),
                (24, DT.L 137421119399)
               ]),
               (20, DT.L 137421643431),
               (24, DT.B 8 66570931879 137438912171 [
                (0, DT.L 137437896358),
                (1, DT.L 137437896357),
                (5, DT.L 137438420615),
                (7, DT.L 137429507623),
                (10, DT.L 136364153511),
                (11, DT.L 133142927015),
                (14, DT.L 137437879975),
                (16, DT.L 137438879399),
                (17, DT.L 137438813863),
                (18, DT.L 137438682791),
                (19, DT.L 137438420647),
                (21, DT.L 137435799207),
                (22, DT.L 137433702055),
                (23, DT.L 137429507751),
                (25, DT.L 137270124199),
                (26, DT.L 137236569767),
                (27, DT.L 137303678631),
                (28, DT.L 136095719079),
                (29, DT.L 135827283623),
                (30, DT.L 136364154535),
                (32, DT.L 133142929063),
                (33, DT.L 60128485031),
                (34, DT.L 51538550439),
                (35, DT.L 34358681255)
               ])
              ]),
              (5, DT.B 15 137421643399 137422135003 [
               (6, DT.B 4 137421119127 137428426523 [
                (13, DT.L 137437896679)
               ]),
               (19, DT.L 137421905543)
              ]),
              (7, DT.B 15 137412730407 137413746555 [
               (6, DT.B 4 137428426523 137430523755 [
                (21, DT.L 137412730391)
               ]),
               (8, DT.B 6 137410633303 137435799463 [
                (5, DT.L 137438420871),
                (23, DT.L 137414827607),
                (24, DT.L 136347376551)
               ]),
               (20, DT.L 137413254695)
              ]),
              (14, DT.L 137422151339),
              (16, DT.L 137422069419),
              (17, DT.L 137422003883),
              (18, DT.L 137421872811),
              (19, DT.L 137421610667),
              (20, DT.L 137421086379),
              (21, DT.B 15 137419021991 137420037883 [
               (6, DT.B 4 137419021975 137428426523 [
                (13, DT.L 137437896679),
                (21, DT.L 137436815339)
               ]),
               (20, DT.L 137419546279)
              ]),
              (22, DT.L 137417940651),
              (23, DT.L 137413746347),
              (26, DT.L 137220808363),
              (28, DT.L 132858730155),
              (29, DT.L 132590294699),
              (30, DT.L 132053423787),
              (33, DT.L 128832200362),
              (34, DT.L 120242265770),
              (35, DT.L 103062396586)
             ]),
             (4, DT.B 15 137438420935 137436815323 [
              (19, DT.L 137438683079)
             ]),
             (7, DT.B 24 62260201130 137254362795 [
              (1, DT.L 137422134952),
              (3, DT.B 15 137421119143 137438912507 [
               (6, DT.B 4 137421119127 137421119207 []),
               (8, DT.B 6 137412730455 137421119399 [
                (5, DT.L 137438420871),
                (23, DT.L 137416924759)
               ]),
               (20, DT.L 137421643431),
               (24, DT.B 8 66570931879 137438912171 [
                (0, DT.L 137437896358),
                (1, DT.L 137437896357),
                (5, DT.L 137438420615),
                (7, DT.L 137429507623),
                (10, DT.L 136364153511),
                (11, DT.L 133142927015),
                (14, DT.L 137437879975),
                (16, DT.L 137438879399),
                (17, DT.L 137438813863),
                (18, DT.L 137438682791),
                (19, DT.L 137438420647),
                (21, DT.L 137435799207),
                (22, DT.L 137433702055),
                (23, DT.L 137429507751),
                (25, DT.L 137270124199),
                (26, DT.L 137236569767),
                (27, DT.L 137303678631),
                (28, DT.L 136095719079),
                (29, DT.L 135827283623),
                (30, DT.L 136364154535),
                (32, DT.L 133142929063),
                (33, DT.L 60128485031),
                (34, DT.L 51538550439),
                (35, DT.L 34358681255)
               ])
              ]),
              (5, DT.B 15 137421643399 137420037851 [
               (6, DT.B 4 137421119127 137428426523 [
                (13, DT.L 137437896679)
               ]),
               (19, DT.L 137421905543)
              ]),
              (7, DT.B 15 137412730407 137413746555 [
               (6, DT.B 4 137428426523 137430523755 [
                (21, DT.L 137412730391)
               ]),
               (8, DT.B 6 137412730455 136347376551 [
                (5, DT.L 137438420871),
                (23, DT.L 137416924759)
               ]),
               (20, DT.L 137413254695)
              ]),
              (14, DT.L 137422151339),
              (16, DT.L 137422069419),
              (17, DT.L 137422003883),
              (18, DT.L 137421872811),
              (19, DT.L 137421610667),
              (20, DT.L 137421086379),
              (21, DT.L 137420037803),
              (22, DT.L 137417940651),
              (23, DT.L 137413746347),
              (26, DT.L 137220808363),
              (28, DT.L 132858730155),
              (29, DT.L 132590294699),
              (30, DT.L 132053423787),
              (33, DT.L 128832200362),
              (34, DT.L 120242265770),
              (35, DT.L 103062396586)
             ]),
             (23, DT.L 136338987735)
            ]),
            (15, DT.L 132053439147),
            (30, DT.L 132590293675),
            (32, DT.L 134200906410)
           ]),
           (36, DT.L 101988649642)
          ]),
          (20, DT.L 2144815056),
          (31, DT.L 134200908458),
          (32, DT.L 132053424810),
          (33, DT.L 127758457514),
          (34, DT.L 119168522922),
          (35, DT.L 101988653738),
          (36, DT.L 67628915370)
         ]),
         (20, DT.L 137436291024)
        ]),
        (20, DT.L 137436291027)
       ]),
       (14, DT.L 67628927661),
       (15, DT.L 67628911277),
       (16, DT.L 67628878509),
       (17, DT.L 67628812973),
       (18, DT.L 67628681901),
       (19, DT.L 67628419757),
       (20, DT.L 67627895469),
       (22, DT.L 67624749821),
       (23, DT.L 67620555517),
       (26, DT.L 133076867070),
       (27, DT.L 133009758206),
       (28, DT.L 68451028989),
       (29, DT.L 68182593533),
       (31, DT.L 66571980797),
       (33, DT.L 128849010685),
       (34, DT.L 120259076093),
       (35, DT.L 103079206909)
      ]),
      (9, DT.B 13 67626846861 133110421502 [
       (7, DT.L 67620555325),
       (9, DT.B 1 137436815307 137435766739 [
        (5, DT.B 36 137436815304 67628911275 [
         (5, DT.B 32 67628911274 8586743760 [
          (2, DT.B 30 2145339336 136348392104 [
           (5, DT.B 27 132053422763 265241552 [
            (2, DT.B 24 62260201130 137421069987 [
             (1, DT.L 137422134952),
             (5, DT.B 4 137421119127 137437847523 [
              (8, DT.B 6 137410633303 137435799447 [
               (23, DT.L 137414827607),
               (24, DT.L 137421119383)
              ]),
              (24, DT.B 8 66570931863 133143942827 [
               (0, DT.L 137437896342),
               (1, DT.L 137437896341),
               (7, DT.L 137429507607),
               (10, DT.L 136364153495),
               (14, DT.L 137437879959),
               (16, DT.L 137438879383),
               (17, DT.L 137438813847),
               (18, DT.L 137438682775),
               (19, DT.L 137438420631),
               (21, DT.L 137435799191),
               (22, DT.L 137433702039),
               (23, DT.L 137429507735),
               (25, DT.L 137271140011),
               (26, DT.L 137237585579),
               (27, DT.L 137304694443),
               (28, DT.L 136095719063),
               (29, DT.L 135827283607),
               (30, DT.L 136364154519),
               (33, DT.L 60128485015),
               (34, DT.L 51538550423),
               (35, DT.L 34358681239)
              ])
             ]),
             (7, DT.B 4 137412730391 137413746539 [
              (3, DT.L 137437847523),
              (8, DT.B 6 137410633303 137435799447 [
               (23, DT.L 137414827607),
               (24, DT.L 136347376535)
              ]),
              (20, DT.L 137437847523)
             ]),
             (16, DT.L 137422069419),
             (17, DT.L 137422003883),
             (18, DT.L 137421872811),
             (19, DT.L 137421610667),
             (21, DT.B 4 137419021975 137420037867 [
              (3, DT.L 137437847523),
              (20, DT.L 137437847523)
             ]),
             (22, DT.L 137417940651),
             (23, DT.L 137413746347),
             (25, DT.L 137254362795),
             (26, DT.L 137220808363),
             (27, DT.L 137287917227),
             (28, DT.L 132858730155),
             (29, DT.L 132590294699),
             (30, DT.L 132053423787),
             (33, DT.L 128832200362),
             (34, DT.L 120242265770),
             (35, DT.L 103062396586)
            ]),
            (13, DT.B 24 62260201130 137421069987 [
             (1, DT.L 137422134952),
             (5, DT.B 4 137421119127 137437847523 [
              (8, DT.B 6 137410633303 137435799447 [
               (23, DT.L 137414827607),
               (24, DT.L 137421119383)
              ]),
              (24, DT.B 8 66570931863 133143942827 [
               (0, DT.L 137437896342),
               (1, DT.L 137437896341),
               (7, DT.L 137429507607),
               (10, DT.L 136364153495),
               (14, DT.L 137437879959),
               (16, DT.L 137438879383),
               (17, DT.L 137438813847),
               (18, DT.L 137438682775),
               (19, DT.L 137438420631),
               (21, DT.L 137435799191),
               (22, DT.L 137433702039),
               (23, DT.L 137429507735),
               (25, DT.L 137270124183),
               (26, DT.L 137236569751),
               (27, DT.L 137303678615),
               (28, DT.L 136095719063),
               (29, DT.L 135827283607),
               (30, DT.L 136364154519),
               (33, DT.L 60128485015),
               (34, DT.L 51538550423),
               (35, DT.L 34358681239)
              ])
             ]),
             (7, DT.B 4 137412730391 137413746539 [
              (3, DT.L 137437847523),
              (8, DT.B 6 137410633303 137435799447 [
               (23, DT.L 137414827607),
               (24, DT.L 136347376535)
              ]),
              (20, DT.L 137437847523)
             ]),
             (16, DT.L 137422069419),
             (17, DT.L 137422003883),
             (18, DT.L 137421872811),
             (19, DT.L 137421610667),
             (21, DT.B 4 137419021975 137420037867 [
              (3, DT.L 137437847523),
              (20, DT.L 137437847523)
             ]),
             (22, DT.L 137417940651),
             (23, DT.L 137413746347),
             (25, DT.L 137254362795),
             (26, DT.L 137220808363),
             (27, DT.L 137287917227),
             (28, DT.L 132858730155),
             (29, DT.L 132590294699),
             (30, DT.L 132053423787),
             (33, DT.L 128832200362),
             (34, DT.L 120242265770),
             (35, DT.L 103062396586)
            ]),
            (15, DT.L 132053439147),
            (30, DT.L 132590293675),
            (32, DT.L 134200906410)
           ]),
           (21, DT.B 5 137428426539 2139047752 []),
           (31, DT.L 134200908458),
           (32, DT.L 132053424811),
           (33, DT.L 127758457514),
           (34, DT.L 119168522922),
           (35, DT.L 101988653738),
           (36, DT.L 67628915370)
          ]),
          (13, DT.B 30 2145339336 136348392104 [
           (5, DT.B 27 132053422763 265241552 [
            (2, DT.B 24 62260201130 137421069987 [
             (1, DT.L 137422134952),
             (5, DT.B 4 137421119127 137437847523 [
              (8, DT.B 6 137410633303 137435799447 [
               (23, DT.L 137414827607),
               (24, DT.L 137421119383)
              ]),
              (24, DT.B 8 66570931863 137271140011 [
               (0, DT.L 137437896342),
               (1, DT.L 137437896341),
               (7, DT.L 137429507607),
               (10, DT.L 136364153495),
               (11, DT.L 133142926999),
               (14, DT.L 137437879959),
               (16, DT.L 137438879383),
               (17, DT.L 137438813847),
               (18, DT.L 137438682775),
               (19, DT.L 137438420631),
               (21, DT.L 137435799191),
               (22, DT.L 137433702039),
               (23, DT.L 137429507735),
               (26, DT.L 137237585579),
               (28, DT.L 136095719063),
               (29, DT.L 135827283607),
               (30, DT.L 136364154519),
               (32, DT.L 133142929047),
               (33, DT.L 60128485015),
               (34, DT.L 51538550423),
               (35, DT.L 34358681239)
              ])
             ]),
             (7, DT.B 4 137412730391 137413746539 [
              (3, DT.L 137437847523),
              (8, DT.B 6 137410633303 137435799447 [
               (23, DT.L 137414827607),
               (24, DT.L 136347376535)
              ]),
              (20, DT.L 137437847523)
             ]),
             (16, DT.L 137422069419),
             (17, DT.L 137422003883),
             (18, DT.L 137421872811),
             (19, DT.L 137421610667),
             (21, DT.B 4 137419021975 137420037867 [
              (3, DT.L 137437847523),
              (20, DT.L 137437847523)
             ]),
             (22, DT.L 137417940651),
             (23, DT.L 137413746347),
             (25, DT.L 137254362795),
             (26, DT.L 137220808363),
             (27, DT.L 137287917227),
             (28, DT.L 132858730155),
             (29, DT.L 132590294699),
             (30, DT.L 132053423787),
             (33, DT.L 128832200362),
             (34, DT.L 120242265770),
             (35, DT.L 103062396586)
            ]),
            (13, DT.B 24 62260201130 137421069987 [
             (1, DT.L 137422134952),
             (5, DT.B 4 137421119127 137437847523 [
              (8, DT.B 6 137410633303 137435799447 [
               (23, DT.L 137414827607),
               (24, DT.L 137421119383)
              ]),
              (24, DT.B 8 66570931863 137438912171 [
               (0, DT.L 137437896342),
               (1, DT.L 137437896341),
               (7, DT.L 137429507607),
               (10, DT.L 136364153495),
               (11, DT.L 133142926999),
               (14, DT.L 137437879959),
               (16, DT.L 137438879383),
               (17, DT.L 137438813847),
               (18, DT.L 137438682775),
               (19, DT.L 137438420631),
               (21, DT.L 137435799191),
               (22, DT.L 137433702039),
               (23, DT.L 137429507735),
               (25, DT.L 137270124183),
               (26, DT.L 137236569751),
               (27, DT.L 137303678615),
               (28, DT.L 136095719063),
               (29, DT.L 135827283607),
               (30, DT.L 136364154519),
               (32, DT.L 133142929047),
               (33, DT.L 60128485015),
               (34, DT.L 51538550423),
               (35, DT.L 34358681239)
              ])
             ]),
             (7, DT.B 4 137412730391 137413746539 [
              (3, DT.L 137437847523),
              (8, DT.B 6 137410633303 137435799447 [
               (23, DT.L 137414827607),
               (24, DT.L 136347376535)
              ]),
              (20, DT.L 137437847523)
             ]),
             (16, DT.L 137422069419),
             (17, DT.L 137422003883),
             (18, DT.L 137421872811),
             (19, DT.L 137421610667),
             (21, DT.B 4 137419021975 137420037867 [
              (3, DT.L 137437847523),
              (20, DT.L 137437847523)
             ]),
             (22, DT.L 137417940651),
             (23, DT.L 137413746347),
             (25, DT.L 137254362795),
             (26, DT.L 137220808363),
             (27, DT.L 137287917227),
             (28, DT.L 132858730155),
             (29, DT.L 132590294699),
             (30, DT.L 132053423787),
             (33, DT.L 128832200362),
             (34, DT.L 120242265770),
             (35, DT.L 103062396586)
            ]),
            (15, DT.L 132053439147),
            (30, DT.L 132590293675),
            (32, DT.L 134200906410)
           ]),
           (21, DT.B 5 137428426539 2139047752 []),
           (31, DT.L 134200908458),
           (32, DT.L 132053424811),
           (33, DT.L 127758457514),
           (34, DT.L 119168522922),
           (35, DT.L 101988653738),
           (36, DT.L 67628915370)
          ]),
          (15, DT.L 8587808712),
          (36, DT.L 101988649642)
         ]),
         (21, DT.B 5 137428426539 137430523720 [])
        ]),
        (15, DT.L 137436831691),
        (21, DT.B 36 137436815304 67628911243 [
         (21, DT.B 30 2145339336 136348392104 [
          (5, DT.L 136348392075),
          (21, DT.B 5 67627895509 137426329419 [
           (0, DT.L 137437896662),
           (9, DT.B 32 67628911274 8586743760 [
            (2, DT.B 27 132053422763 265241552 [
             (2, DT.B 24 62260201130 137421069987 [
              (1, DT.L 137422134952),
              (5, DT.L 137422134923),
              (7, DT.B 4 137412730391 137413746539 [
               (3, DT.L 137437847523),
               (8, DT.B 6 137410633303 136345279383 [
                (23, DT.L 137414827607)
               ]),
               (20, DT.L 137437847523)
              ]),
              (16, DT.L 137422069419),
              (17, DT.L 137422003883),
              (18, DT.L 137421872811),
              (19, DT.L 137421610667),
              (21, DT.B 6 137410633303 137437847459 [
               (5, DT.L 137438912395),
               (21, DT.B 4 137435799447 137437847523 [
                (21, DT.L 67627895445)
               ]),
               (23, DT.L 137414827607),
               (24, DT.B 8 66560446039 133143942827 [
                (0, DT.L 137427410518),
                (1, DT.L 137427410517),
                (10, DT.L 136353667671),
                (14, DT.L 137427394135),
                (16, DT.L 137428393559),
                (17, DT.L 137428328023),
                (18, DT.L 137428196951),
                (19, DT.L 137427934807),
                (22, DT.L 137431604823),
                (25, DT.L 137271140011),
                (26, DT.L 137237585579),
                (27, DT.L 137304694443),
                (28, DT.L 136085233239),
                (29, DT.L 135816797783),
                (30, DT.L 136353668695),
                (33, DT.L 60117999191),
                (34, DT.L 51528064599),
                (35, DT.L 34348195415)
               ])
              ]),
              (22, DT.L 137417940651),
              (23, DT.L 137413746347),
              (25, DT.L 137254362795),
              (26, DT.L 137220808363),
              (27, DT.L 137287917227),
              (28, DT.L 132858730155),
              (29, DT.L 132590294699),
              (30, DT.L 132053423787),
              (33, DT.L 128832200362),
              (34, DT.L 120242265770),
              (35, DT.L 103062396586)
             ]),
             (13, DT.B 24 62260201130 137421069987 [
              (1, DT.L 137422134952),
              (5, DT.L 137422134923),
              (7, DT.B 4 137412730391 137413746539 [
               (3, DT.L 137437847523),
               (8, DT.B 6 137410633303 136345279383 [
                (23, DT.L 137414827607)
               ]),
               (20, DT.L 137437847523)
              ]),
              (16, DT.L 137422069419),
              (17, DT.L 137422003883),
              (18, DT.L 137421872811),
              (19, DT.L 137421610667),
              (21, DT.B 6 137410633303 137437847459 [
               (5, DT.L 137438912395),
               (21, DT.B 4 137435799447 137437847523 [
                (21, DT.L 67627895445)
               ]),
               (23, DT.L 137414827607),
               (24, DT.B 8 66560446039 133143942827 [
                (0, DT.L 137427410518),
                (1, DT.L 137427410517),
                (10, DT.L 136353667671),
                (14, DT.L 137427394135),
                (16, DT.L 137428393559),
                (17, DT.L 137428328023),
                (18, DT.L 137428196951),
                (19, DT.L 137427934807),
                (22, DT.L 137431604823),
                (25, DT.L 137259638359),
                (26, DT.L 137226083927),
                (27, DT.L 137293192791),
                (28, DT.L 136085233239),
                (29, DT.L 135816797783),
                (30, DT.L 136353668695),
                (33, DT.L 60117999191),
                (34, DT.L 51528064599),
                (35, DT.L 34348195415)
               ])
              ]),
              (22, DT.L 137417940651),
              (23, DT.L 137413746347),
              (25, DT.L 137254362795),
              (26, DT.L 137220808363),
              (27, DT.L 137287917227),
              (28, DT.L 132858730155),
              (29, DT.L 132590294699),
              (30, DT.L 132053423787),
              (33, DT.L 128832200362),
              (34, DT.L 120242265770),
              (35, DT.L 103062396586)
             ]),
             (15, DT.L 132053439147),
             (30, DT.L 132590293675),
             (32, DT.L 134200906410)
            ]),
            (13, DT.B 27 132053422763 265241552 [
             (2, DT.B 24 62260201130 137421069987 [
              (1, DT.L 137422134952),
              (5, DT.L 137422134923),
              (7, DT.B 4 137412730391 137413746539 [
               (3, DT.L 137437847523),
               (8, DT.B 6 137410633303 136345279383 [
                (23, DT.L 137414827607)
               ]),
               (20, DT.L 137437847523)
              ]),
              (16, DT.L 137422069419),
              (17, DT.L 137422003883),
              (18, DT.L 137421872811),
              (19, DT.L 137421610667),
              (21, DT.B 6 137410633303 137437847459 [
               (5, DT.L 137438912395),
               (21, DT.B 4 137435799447 137437847523 [
                (21, DT.L 67627895445)
               ]),
               (23, DT.L 137414827607),
               (24, DT.B 8 66560446039 137271140011 [
                (0, DT.L 137427410518),
                (1, DT.L 137427410517),
                (10, DT.L 136353667671),
                (11, DT.L 133132441175),
                (14, DT.L 137427394135),
                (16, DT.L 137428393559),
                (17, DT.L 137428328023),
                (18, DT.L 137428196951),
                (19, DT.L 137427934807),
                (22, DT.L 137431604823),
                (26, DT.L 137237585579),
                (28, DT.L 136085233239),
                (29, DT.L 135816797783),
                (30, DT.L 136353668695),
                (32, DT.L 133132443223),
                (33, DT.L 60117999191),
                (34, DT.L 51528064599),
                (35, DT.L 34348195415)
               ])
              ]),
              (22, DT.L 137417940651),
              (23, DT.L 137413746347),
              (25, DT.L 137254362795),
              (26, DT.L 137220808363),
              (27, DT.L 137287917227),
              (28, DT.L 132858730155),
              (29, DT.L 132590294699),
              (30, DT.L 132053423787),
              (33, DT.L 128832200362),
              (34, DT.L 120242265770),
              (35, DT.L 103062396586)
             ]),
             (13, DT.B 24 62260201130 137421069987 [
              (1, DT.L 137422134952),
              (5, DT.L 137422134923),
              (7, DT.B 4 137412730391 137413746539 [
               (3, DT.L 137437847523),
               (8, DT.B 6 137410633303 136345279383 [
                (23, DT.L 137414827607)
               ]),
               (20, DT.L 137437847523)
              ]),
              (16, DT.L 137422069419),
              (17, DT.L 137422003883),
              (18, DT.L 137421872811),
              (19, DT.L 137421610667),
              (21, DT.B 6 137410633303 137437847459 [
               (5, DT.L 137438912395),
               (21, DT.B 4 137435799447 137437847523 [
                (21, DT.L 67627895445)
               ]),
               (23, DT.L 137414827607),
               (24, DT.B 8 66560446039 137438912171 [
                (0, DT.L 137427410518),
                (1, DT.L 137427410517),
                (10, DT.L 136353667671),
                (11, DT.L 133132441175),
                (14, DT.L 137427394135),
                (16, DT.L 137428393559),
                (17, DT.L 137428328023),
                (18, DT.L 137428196951),
                (19, DT.L 137427934807),
                (22, DT.L 137431604823),
                (25, DT.L 137259638359),
                (26, DT.L 137226083927),
                (27, DT.L 137293192791),
                (28, DT.L 136085233239),
                (29, DT.L 135816797783),
                (30, DT.L 136353668695),
                (32, DT.L 133132443223),
                (33, DT.L 60117999191),
                (34, DT.L 51528064599),
                (35, DT.L 34348195415)
               ])
              ]),
              (22, DT.L 137417940651),
              (23, DT.L 137413746347),
              (25, DT.L 137254362795),
              (26, DT.L 137220808363),
              (27, DT.L 137287917227),
              (28, DT.L 132858730155),
              (29, DT.L 132590294699),
              (30, DT.L 132053423787),
              (33, DT.L 128832200362),
              (34, DT.L 120242265770),
              (35, DT.L 103062396586)
             ]),
             (15, DT.L 132053439147),
             (30, DT.L 132590293675),
             (32, DT.L 134200906410)
            ]),
            (15, DT.L 8579419944),
            (36, DT.L 101988649642)
           ]),
           (11, DT.L 133142927318),
           (14, DT.L 137437880279),
           (16, DT.L 137438879703),
           (17, DT.L 137438814167),
           (18, DT.L 137438683095),
           (19, DT.L 137438420951),
           (25, DT.L 133109372886),
           (26, DT.L 133075818454),
           (27, DT.L 133008709590),
           (28, DT.L 68449980373),
           (29, DT.L 68181544917),
           (31, DT.L 66570932181),
           (32, DT.L 64423448533),
           (33, DT.L 128847962069),
           (34, DT.L 120258027477),
           (35, DT.L 103078158293)
          ]),
          (31, DT.L 134200908458),
          (32, DT.L 132053424810),
          (33, DT.L 127758457514),
          (34, DT.L 119168522922),
          (35, DT.L 101988653738),
          (36, DT.L 67628915370)
         ])
        ])
       ]),
       (14, DT.L 67628927661),
       (15, DT.L 67628911277),
       (16, DT.L 67628878509),
       (17, DT.L 67628812973),
       (18, DT.L 67628681901),
       (19, DT.L 67628419757),
       (20, DT.L 67627895469),
       (22, DT.L 67624749821),
       (23, DT.L 67620555517),
       (26, DT.L 133076867070),
       (27, DT.L 133009758206),
       (28, DT.L 68451028989),
       (29, DT.L 68182593533),
       (31, DT.L 66571980797),
       (33, DT.L 128849010685),
       (34, DT.L 120259076093),
       (35, DT.L 103079206909)
      ]),
      (14, DT.L 137437880311),
      (15, DT.L 137437863927),
      (16, DT.L 137437831159),
      (17, DT.L 137437765623),
      (18, DT.L 137437634551),
      (19, DT.L 137437372407),
      (21, DT.B 5 67625798325 67627895509 []),
      (22, DT.L 67623701237),
      (26, DT.L 133075818486),
      (27, DT.L 133008709622),
      (28, DT.L 68449980405),
      (29, DT.L 68181544949),
      (31, DT.L 66570932213),
      (33, DT.L 128847962101),
      (34, DT.L 120258027509),
      (35, DT.L 103078158325)
     ]),
     (4, DT.B 15 137434816455 67627895461 [
      (13, DT.B 1 137438912507 137427394387 []),
      (20, DT.L 67628419749)
     ]),
     (9, DT.B 1 137430523691 137427378003 [
      (7, DT.B 36 137430523688 67620522667 [
       (7, DT.B 30 2139047720 136348392104 [
        (7, DT.B 24 137417989763 62260201130 [
         (1, DT.L 137422134952),
         (7, DT.B 6 137410633303 137434767235 [
          (23, DT.L 137414827607),
          (24, DT.B 8 133098886742 137438912171 [
           (1, DT.L 137427410517),
           (10, DT.L 136353667671),
           (12, DT.L 68707929687),
           (14, DT.L 137427394135),
           (16, DT.L 137428393559),
           (17, DT.L 137428328023),
           (18, DT.L 137428196951),
           (19, DT.L 137427934807),
           (22, DT.L 137431604823),
           (26, DT.L 133065332310),
           (27, DT.L 132998223446),
           (28, DT.L 136085233239),
           (29, DT.L 135816797783),
           (30, DT.L 136353668695),
           (31, DT.L 66560446039),
           (33, DT.L 60117999191),
           (34, DT.L 51528064599),
           (35, DT.L 34348195415),
           (36, DT.L 68707933783)
          ])
         ]),
         (22, DT.L 137417940651),
         (23, DT.L 137413746347),
         (25, DT.L 133093611178),
         (26, DT.L 133060056746),
         (27, DT.L 132992947882),
         (28, DT.L 132858730154),
         (29, DT.L 132590294698),
         (30, DT.L 132053423786),
         (33, DT.L 128832200362),
         (34, DT.L 120242265770),
         (35, DT.L 103062396586)
        ]),
        (23, DT.L 136340003499),
        (31, DT.L 134200908458),
        (32, DT.L 132053424810),
        (33, DT.L 127758457514),
        (34, DT.L 119168522922),
        (35, DT.L 101988653738),
        (36, DT.L 67628915370)
       ])
      ]),
      (15, DT.L 137430540075),
      (23, DT.B 36 137430523688 67624716843 [
       (23, DT.B 30 2139047720 136348392104 [
        (7, DT.L 136344197675),
        (23, DT.B 24 137417989763 62260201130 [
         (1, DT.L 137422134952),
         (7, DT.L 137417940523),
         (22, DT.L 137417940651),
         (23, DT.B 6 137410633303 137434767235 [
          (23, DT.L 67621603925),
          (24, DT.B 8 133098886742 137438912171 [
           (1, DT.L 137427410517),
           (10, DT.L 136353667671),
           (12, DT.L 68707929687),
           (14, DT.L 137427394135),
           (16, DT.L 137428393559),
           (17, DT.L 137428328023),
           (18, DT.L 137428196951),
           (19, DT.L 137427934807),
           (22, DT.L 137431604823),
           (26, DT.L 133065332310),
           (27, DT.L 132998223446),
           (28, DT.L 136085233239),
           (29, DT.L 135816797783),
           (30, DT.L 136353668695),
           (31, DT.L 66560446039),
           (33, DT.L 60117999191),
           (34, DT.L 51528064599),
           (35, DT.L 34348195415),
           (36, DT.L 68707933783)
          ])
         ]),
         (25, DT.L 133093611178),
         (26, DT.L 133060056746),
         (27, DT.L 132992947882),
         (28, DT.L 132858730154),
         (29, DT.L 132590294698),
         (30, DT.L 132053423786),
         (33, DT.L 128832200362),
         (34, DT.L 120242265770),
         (35, DT.L 103062396586)
        ]),
        (31, DT.L 134200908458),
        (32, DT.L 132053424810),
        (33, DT.L 127758457514),
        (34, DT.L 119168522922),
        (35, DT.L 101988653738),
        (36, DT.L 67628915370)
       ])
      ])
     ]),
     (14, DT.L 137435783127),
     (15, DT.L 137435766743),
     (16, DT.L 137436782551),
     (17, DT.L 137436717015),
     (18, DT.L 137436585943),
     (19, DT.L 137436323799),
     (23, DT.L 67617409749),
     (26, DT.L 133073721302),
     (27, DT.L 133006612438),
     (28, DT.L 68447883221),
     (29, DT.L 68179447765),
     (31, DT.L 66568835029),
     (33, DT.L 128845864917),
     (34, DT.L 120255930325),
     (35, DT.L 103076061141)
    ]),
    (15, DT.L 137427394385)
   ]),
   (4, DT.B 15 137426427719 67627895461 [
    (13, DT.B 1 137438912507 0 [
     (15, DT.B 36 137438912504 67628927659 [
      (15, DT.B 30 2147436536 136348408488 [
       (15, DT.B 21 137430540075 137435783123 [
        (4, DT.B 20 137436831691 137437880307 [
         (21, DT.B 5 137428442923 137430540107 [])
        ]),
        (23, DT.L 136336857815)
       ]),
       (31, DT.L 134200924842),
       (32, DT.L 132053441194),
       (33, DT.L 127758473898),
       (34, DT.L 119168539306),
       (35, DT.L 101988670122),
       (36, DT.L 67628931754)
      ])
     ])
    ]),
    (20, DT.L 67628419749)
   ]),
   (6, DT.B 15 67627895461 137426427655 [
    (6, DT.B 4 137427410711 137437896679 [
     (7, DT.L 67627895445),
     (21, DT.L 67627895445),
     (23, DT.L 67627895445)
    ]),
    (13, DT.B 1 137438912507 0 [
     (15, DT.B 36 137438912504 67628927659 [
      (15, DT.B 30 2147436536 136348408488 [
       (15, DT.B 21 137430540075 137435783123 [
        (4, DT.B 20 137436831691 137437880307 [
         (21, DT.B 5 137427410743 137437896663 [
          (7, DT.L 136345246391),
          (23, DT.L 136345246391)
         ])
        ]),
        (23, DT.L 136336857815)
       ]),
       (31, DT.L 134200924842),
       (32, DT.L 132053441194),
       (33, DT.L 127758473898),
       (34, DT.L 119168539306),
       (35, DT.L 101988670122),
       (36, DT.L 67628931754)
      ])
     ])
    ]),
    (20, DT.L 67628419749)
   ]),
   (11, DT.B 21 67621604053 137435783127 [
    (0, DT.B 32 8586776532 124542506837 [
     (34, DT.L 115952572245),
     (35, DT.L 98772703061),
     (36, DT.L 64412964693)
    ]),
    (2, DT.B 0 137435766737 133132441430 [
     (15, DT.L 137435783121)
    ]),
    (4, DT.B 15 137434816455 67627895461 [
     (13, DT.B 1 137438912507 133132425042 []),
     (20, DT.L 67628419749)
    ]),
    (9, DT.B 36 133132441428 133135554344 [
     (7, DT.B 30 64412960599 2139047720 [
      (7, DT.B 27 132053422760 64681395031 [
       (13, DT.B 24 137417989760 2130658984 [
        (7, DT.B 6 137410633303 137434767232 [
         (23, DT.L 137414827607),
         (24, DT.B 8 66560446039 133143942824 [
          (10, DT.L 136353667671),
          (14, DT.L 137427394135),
          (16, DT.L 137428393559),
          (17, DT.L 137428328023),
          (18, DT.L 137428196951),
          (19, DT.L 137427934807),
          (22, DT.L 137431604823),
          (25, DT.L 137259638359),
          (26, DT.L 137226083927),
          (27, DT.L 137293192791),
          (28, DT.L 136085233239),
          (29, DT.L 135816797783),
          (30, DT.L 136353668695),
          (33, DT.L 60117999191),
          (34, DT.L 51528064599),
          (35, DT.L 34348195415)
         ])
        ]),
        (22, DT.L 137417940648),
        (23, DT.L 137413746344),
        (25, DT.L 137254362792),
        (26, DT.L 137220808360),
        (27, DT.L 137287917224),
        (28, DT.L 132858730152),
        (29, DT.L 132590294696),
        (30, DT.L 132053423784)
       ]),
       (30, DT.L 132590293672)
      ]),
      (13, DT.L 136348392104),
      (23, DT.L 136340003496),
      (32, DT.L 66560444247),
      (36, DT.L 98772698965)
     ]),
     (11, DT.B 30 64412960599 2139047720 [
      (7, DT.L 136340003368),
      (13, DT.L 136348392104),
      (23, DT.L 136340003496),
      (32, DT.L 66560444247),
      (36, DT.L 98772698965)
     ]),
     (13, DT.B 1 133135570730 67628911275 [
      (4, DT.L 133132408658),
      (6, DT.L 133132408658)
     ]),
     (23, DT.B 30 64412960599 2139047720 [
      (7, DT.L 136344197672),
      (13, DT.L 136348392104),
      (23, DT.B 27 132053422760 64681395031 [
       (13, DT.B 24 137417989760 2130658984 [
        (7, DT.L 137417940520),
        (22, DT.L 137417940648),
        (23, DT.B 6 137410633303 137434767232 [
         (23, DT.L 67621603925),
         (24, DT.B 8 133136635476 137438912168 [
          (10, DT.L 136353667671),
          (12, DT.L 68707929687),
          (14, DT.L 137427394135),
          (16, DT.L 137428393559),
          (17, DT.L 137428328023),
          (18, DT.L 137428196951),
          (19, DT.L 137427934807),
          (23, DT.L 137427410519),
          (25, DT.L 137259638359),
          (26, DT.L 137226083927),
          (27, DT.L 137293192791),
          (28, DT.L 136085233239),
          (29, DT.L 135816797783),
          (30, DT.L 136353668695),
          (31, DT.L 66560446039),
          (33, DT.L 60117999191),
          (34, DT.L 51528064599),
          (35, DT.L 34348195415),
          (36, DT.L 68707933783)
         ])
        ]),
        (25, DT.L 137254362792),
        (26, DT.L 137220808360),
        (27, DT.L 137287917224),
        (28, DT.L 132858730152),
        (29, DT.L 132590294696),
        (30, DT.L 132053423784)
       ]),
       (30, DT.L 132590293672)
      ]),
      (32, DT.L 66560444247),
      (36, DT.L 98772698965)
     ]),
     (32, DT.L 135279925076)
    ]),
    (11, DT.B 36 133140830164 133141354452 [
     (3, DT.B 27 62542300119 132053422760 [
      (13, DT.B 13 67628927661 133141813212 [
       (7, DT.L 133135587196),
       (9, DT.B 1 133140797394 67627846307 [
        (3, DT.B 30 64421349335 136348392107 [
         (3, DT.B 24 62260201130 137413746219 [
          (1, DT.L 137422134952),
          (3, DT.B 0 137421069985 133124052694 [
           (4, DT.B 15 137421119143 133139847110 [
            (13, DT.L 137438912507),
            (20, DT.L 137421643431)
           ]),
           (6, DT.B 4 137421119127 137421070049 []),
           (14, DT.L 133140813782),
           (15, DT.L 133140797398)
          ]),
          (5, DT.B 20 137422134923 133141845962 [
           (2, DT.B 0 137437863921 133140830166 [
            (15, DT.L 137437880305)
           ]),
           (13, DT.L 137437896695),
           (15, DT.L 137437863927)
          ]),
          (14, DT.L 137422151339),
          (16, DT.L 137422069419),
          (17, DT.L 137422003883),
          (18, DT.L 137421872811),
          (19, DT.L 137421610667),
          (20, DT.L 137421086379),
          (21, DT.B 15 137418038919 133125068538 [
           (5, DT.L 133141845978),
           (6, DT.B 4 137419021975 133133457178 [
            (13, DT.L 137437896679),
            (21, DT.L 133141845994)
           ]),
           (16, DT.L 133141780442),
           (17, DT.L 133141714906),
           (18, DT.L 133141583834),
           (19, DT.L 133141321690),
           (20, DT.L 133140797402)
          ]),
          (22, DT.L 137417940651),
          (25, DT.L 137254362795),
          (26, DT.L 137220808363),
          (27, DT.L 137287917227),
          (28, DT.L 132858730154),
          (29, DT.L 132590294698),
          (30, DT.L 132053423786),
          (33, DT.L 128832200362),
          (34, DT.L 120242265770),
          (35, DT.L 103062396586)
         ]),
         (5, DT.B 20 133141845962 2146387952 [
          (21, DT.L 64421349367)
         ]),
         (20, DT.L 64421873623),
         (21, DT.B 5 133133457194 2145388480 [
          (7, DT.L 64415057751),
          (23, DT.L 64415057879)
         ]),
         (32, DT.L 66568832983),
         (36, DT.L 98781087701)
        ]),
        (15, DT.L 133140813778),
        (20, DT.L 133141321682)
       ]),
       (15, DT.L 67628911277),
       (17, DT.L 133141747676),
       (18, DT.L 133141616604),
       (19, DT.L 133141354460),
       (20, DT.L 133140830172),
       (22, DT.L 133131392892),
       (23, DT.L 133135587324),
       (25, DT.L 137271173119),
       (26, DT.L 137237618687),
       (27, DT.L 137304727551),
       (28, DT.L 68451028989),
       (29, DT.L 68182593533),
       (31, DT.L 66571980797),
       (33, DT.L 128849010685),
       (34, DT.L 120259076093),
       (35, DT.L 103079206909)
      ]),
      (30, DT.L 132590293672),
      (32, DT.L 64689783767)
     ]),
     (5, DT.B 27 62542300119 132053422760 [
      (13, DT.B 20 67627895477 133130344308 [
       (2, DT.L 137437863920),
       (9, DT.B 13 67628927631 133131392892 [
        (9, DT.B 1 133141862346 67628911243 [
         (4, DT.L 133140797394),
         (5, DT.B 30 64421349335 2145339336 [
          (5, DT.B 24 62260201130 137421069987 [
           (1, DT.L 137422134952),
           (5, DT.B 4 137421119127 137437847523 [
            (8, DT.B 6 137410633303 137435799447 [
             (23, DT.L 137414827607),
             (24, DT.L 137421119383)
            ]),
            (24, DT.B 8 133143942826 66570931863 [
             (1, DT.L 137437896341),
             (7, DT.L 137429507607),
             (10, DT.L 136364153495),
             (14, DT.L 137437879959),
             (16, DT.L 137438879383),
             (17, DT.L 137438813847),
             (18, DT.L 137438682775),
             (19, DT.L 137438420631),
             (21, DT.L 137435799191),
             (22, DT.L 137433702039),
             (23, DT.L 137429507735),
             (25, DT.L 137270124183),
             (26, DT.L 137236569751),
             (27, DT.L 137303678615),
             (28, DT.L 136095719063),
             (29, DT.L 135827283607),
             (30, DT.L 136364154519),
             (33, DT.L 60128485015),
             (34, DT.L 51538550423),
             (35, DT.L 34358681239)
            ])
           ]),
           (7, DT.L 137413746219),
           (16, DT.L 137422069419),
           (17, DT.L 137422003883),
           (18, DT.L 137421872811),
           (19, DT.L 137421610667),
           (21, DT.B 4 137419021975 133125068522 [
            (3, DT.L 137437847523),
            (20, DT.L 137437847523)
           ]),
           (22, DT.L 137417940651),
           (23, DT.L 137413746347),
           (25, DT.L 137254362795),
           (26, DT.L 137220808363),
           (27, DT.L 137287917227),
           (28, DT.L 132858730154),
           (29, DT.L 132590294698),
           (30, DT.L 132053423786),
           (33, DT.L 128832200362),
           (34, DT.L 120242265770),
           (35, DT.L 103062396586)
          ]),
          (13, DT.L 136348392107),
          (21, DT.B 5 133133457194 2147436488 [
           (7, DT.L 64415057751),
           (23, DT.L 64415057879)
          ]),
          (32, DT.L 66568832983),
          (36, DT.L 98781087701)
         ])
        ]),
        (15, DT.L 67628911247),
        (16, DT.L 67628878479),
        (17, DT.L 67628812943),
        (18, DT.L 67628681871),
        (19, DT.L 67628419727),
        (20, DT.L 67627895469),
        (21, DT.L 133141878780),
        (25, DT.L 137271173119),
        (26, DT.L 137237618687),
        (27, DT.L 137304727551),
        (28, DT.L 68451028989),
        (29, DT.L 68182593533),
        (31, DT.L 66571980797),
        (33, DT.L 128849010685),
        (34, DT.L 120259076093),
        (35, DT.L 103079206909)
       ]),
       (14, DT.L 137437880311),
       (15, DT.L 137437863920),
       (16, DT.L 137437831159),
       (17, DT.L 137437765623),
       (18, DT.L 137437634551),
       (19, DT.L 137437372407),
       (21, DT.L 133140830196),
       (25, DT.L 137270124535),
       (26, DT.L 137236570103),
       (27, DT.L 137303678967),
       (28, DT.L 68449980405),
       (29, DT.L 68181544949),
       (31, DT.L 66570932213),
       (33, DT.L 128847962101),
       (34, DT.L 120258027509),
       (35, DT.L 103078158325)
      ]),
      (30, DT.L 132590293672),
      (32, DT.L 64689783767)
     ]),
     (11, DT.B 30 64421349335 136344246912 [
      (32, DT.L 66568832983),
      (36, DT.L 98781087701)
     ]),
     (13, DT.B 1 133140797394 67628911275 [
      (15, DT.L 133140813778)
     ]),
     (21, DT.B 30 64421349335 136346344064 [
      (21, DT.B 27 62542300119 132053422760 [
       (13, DT.B 24 137420086912 2130658984 [
        (7, DT.L 137413746216),
        (21, DT.B 5 137436864448 67627895509 [
         (7, DT.L 133134538580),
         (9, DT.B 20 66552057527 137437863920 [
          (7, DT.L 137410633271),
          (9, DT.B 13 66553106111 133143975932 [
           (4, DT.L 137420070575),
           (5, DT.L 137420070543),
           (7, DT.L 137411681855),
           (9, DT.B 1 137420037803 133140797394 [
            (15, DT.L 137420054187),
            (21, DT.B 8 62276978346 137437847203 [
             (1, DT.L 137438912168),
             (5, DT.L 137438912139),
             (7, DT.L 137430523435),
             (10, DT.B 6 137410633303 137437847459 [
              (5, DT.L 137438912395),
              (21, DT.B 4 137435799447 137437847523 [
               (21, DT.L 67644672661)
              ]),
              (23, DT.L 137414827607),
              (24, DT.L 136353667671)
             ]),
             (16, DT.L 137438846635),
             (17, DT.L 137438781099),
             (18, DT.L 137438650027),
             (19, DT.L 137438387883),
             (21, DT.B 6 137427410519 137437847459 [
              (5, DT.L 137438912395),
              (21, DT.B 4 137435799447 137437847523 [
               (21, DT.L 67627895445)
              ]),
              (23, DT.L 137431604823)
             ]),
             (22, DT.L 137434717867),
             (23, DT.L 137430523563),
             (25, DT.L 137271140011),
             (26, DT.L 137237585579),
             (27, DT.L 137304694443),
             (28, DT.L 132875507370),
             (29, DT.L 132607071914),
             (30, DT.L 132070201002),
             (33, DT.L 128848977578),
             (34, DT.L 120259042986),
             (35, DT.L 103079173802)
            ])
           ]),
           (10, DT.L 136346327743),
           (14, DT.L 137420054191),
           (15, DT.L 137420037807),
           (16, DT.L 137420005039),
           (17, DT.L 137419939503),
           (18, DT.L 137419808431),
           (19, DT.L 137419546287),
           (20, DT.L 137419021999),
           (22, DT.L 137415876287),
           (23, DT.L 137411681983),
           (25, DT.L 137271173119),
           (26, DT.L 137237618687),
           (27, DT.L 137304727551),
           (28, DT.L 136077893311),
           (29, DT.L 135809457855),
           (30, DT.L 136346328767),
           (33, DT.L 60110659263),
           (34, DT.L 51520724671),
           (35, DT.L 34340855487)
          ]),
          (10, DT.L 136345279159),
          (11, DT.L 133142927348),
          (14, DT.L 137437880311),
          (16, DT.L 137437831159),
          (17, DT.L 137437765623),
          (18, DT.L 137437634551),
          (19, DT.L 137437372407),
          (22, DT.L 137414827703),
          (23, DT.L 137410633399),
          (25, DT.L 137270124535),
          (26, DT.L 137236570103),
          (27, DT.L 137303678967),
          (28, DT.L 136076844727),
          (29, DT.L 135808409271),
          (30, DT.L 136345280183),
          (32, DT.L 64404573879),
          (33, DT.L 60109610679),
          (34, DT.L 51519676087),
          (35, DT.L 34339806903)
         ]),
         (11, DT.L 133142927316),
         (22, DT.L 133130344276),
         (23, DT.L 133134538708),
         (25, DT.L 137270124503),
         (26, DT.L 137236570071),
         (27, DT.L 137303678935),
         (28, DT.L 68449980373),
         (29, DT.L 68181544917),
         (31, DT.L 66570932181),
         (32, DT.L 64423448533),
         (33, DT.L 128847962069),
         (34, DT.L 120258027477),
         (35, DT.L 103078158293)
        ]),
        (22, DT.L 137417940648),
        (23, DT.L 137413746344),
        (25, DT.L 137254362792),
        (26, DT.L 137220808360),
        (27, DT.L 137287917224),
        (28, DT.L 132858730152),
        (29, DT.L 132590294696),
        (30, DT.L 132053423784)
       ]),
       (30, DT.L 132590293672),
       (32, DT.L 64689783767)
      ]),
      (32, DT.L 66568832983),
      (36, DT.L 98781087701)
     ]),
     (32, DT.L 135288313812)
    ]),
    (15, DT.L 137435766743),
    (16, DT.L 137436782551),
    (17, DT.L 137436717015),
    (18, DT.L 137436585943),
    (19, DT.L 137436323799),
    (23, DT.L 67617409749),
    (25, DT.L 67609021397),
    (26, DT.L 67575466965),
    (27, DT.L 67508358101),
    (28, DT.L 68447883221),
    (29, DT.L 68179447765),
    (31, DT.L 66568835029),
    (32, DT.L 64421351381),
    (33, DT.L 128845864917),
    (34, DT.L 120255930325),
    (35, DT.L 103076061141)
   ]),
   (15, DT.L 137427378007),
   (16, DT.L 137428393815),
   (17, DT.L 137428328279),
   (18, DT.L 137428197207),
   (19, DT.L 137427935063),
   (22, DT.L 137423216471),
   (25, DT.L 67600632661),
   (26, DT.L 67567078229),
   (27, DT.L 67499969365),
   (28, DT.L 68439494485),
   (29, DT.L 68171059029),
   (31, DT.L 66560446293),
   (32, DT.L 64412962645),
   (33, DT.L 128837476181),
   (34, DT.L 120247541589),
   (35, DT.L 103067672405)
  ]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem proofTree_ok : checkTree 40 [] proofTree = true := by decide

theorem main_proof :
    (let N : List (List ℕ) := [[1, 2], [2, 13], [14, 15], [16, 17, 18, 19, 20], [5, 6], [6, 21], [7, 8], [22, 23], [9, 24], [25, 26, 27], [28, 29, 30], [31, 32], [33, 34, 35, 36], [2, 3], [3, 4, 15], [3, 4], [4, 5, 17, 18, 19, 20], [4, 5, 18, 19, 20], [4, 5, 19, 20], [4, 5, 20], [4, 5], [6, 7], [8, 9, 23], [8, 9], [9, 10], [10, 11, 26, 27], [10, 11, 27], [10, 11], [11, 12, 29, 30], [11, 12, 30], [11, 12], [0, 12, 32], [0, 12], [0, 1, 34, 35, 36], [0, 1, 35, 36], [0, 1, 36], [0, 1]]
∀ M : List (List ℕ), M.length = 37 →
  (∀ v : ℕ, v < 37 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 37 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  intro N M _ hM
  exact walks_of_checkTree M hM 40 proofTree [] (by simp) proofTree_ok

end PEqualNP.Outside.L_lib_30927

theorem PEqualNP.Outside.L_lib_30927 : (let N : List (List ℕ) := [[1, 2], [2, 13], [14, 15], [16, 17, 18, 19, 20], [5, 6], [6, 21], [7, 8], [22, 23], [9, 24], [25, 26, 27], [28, 29, 30], [31, 32], [33, 34, 35, 36], [2, 3], [3, 4, 15], [3, 4], [4, 5, 17, 18, 19, 20], [4, 5, 18, 19, 20], [4, 5, 19, 20], [4, 5, 20], [4, 5], [6, 7], [8, 9, 23], [8, 9], [9, 10], [10, 11, 26, 27], [10, 11, 27], [10, 11], [11, 12, 29, 30], [11, 12, 30], [11, 12], [0, 12, 32], [0, 12], [0, 1, 34, 35, 36], [0, 1, 35, 36], [0, 1, 36], [0, 1]]
∀ M : List (List ℕ), M.length = 37 →
  (∀ v : ℕ, v < 37 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 37 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) :=
  PEqualNP.Outside.L_lib_30927.main_proof
