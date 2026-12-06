import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25873

def cl0 : List (List ℕ) :=
  [[0, 3, 4], [6, 9, 11], [13, 14, 6], [17, 19, 20], [2, 23, 13], [25, 27, 29], [30, 32, 17], [11, 35, 37], [38, 3, 40], [29, 41, 17], [25, 15, 42], [14, 20, 45], [27, 47, 28], [38, 2, 31], [9, 13, 28], [34, 26, 48], [30, 27, 51], [23, 6, 25], [53, 36, 51], [55, 29, 20], [56, 21, 1], [11, 21, 49], [12, 50, 44], [16, 57, 25], [25, 5, 51], [32, 39, 19], [34, 38, 56], [8, 2, 1], [30, 19, 29], [40, 13, 15], [38, 50, 46], [43, 3, 54], [53, 11, 36], [27, 42, 31], [41, 16, 57], [26, 20, 35], [38, 24, 52], [55, 48, 13], [37, 31, 41]]

def missMasks : List ℕ :=
  [493693333, 521477963, 529995587, 529865579, 460560259, 534056855, 74442388, 455712539, 510111639, 485748631, 372107577, 72116284, 483864455, 535273241, 529997659, 187871851, 527247761, 443793283, 510898051, 523036819, 476916132, 529866603, 460560323, 327438457, 493693329, 529865067, 510635907, 319623529, 523086211, 534191899, 535678871, 533143321, 460168987, 536287121, 485682839, 527282051, 520986395, 439598955, 511160195]

def splitTable : List (ℕ × List ℕ) :=
  [(1, [493693333, 535273243, 533143323, 443791251]), (5, [309127345, 455712571, 529997675]), (6, [460560259, 529997659, 394545241, 416489259]), (7, [534192027, 500635459]), (10, [484863124, 529865579, 527231123, 476916132, 523086723, 275362617, 319624552]), (12, [527273873, 525176603, 534192019, 500635587, 443793315, 500635591, 493693329]), (13, [527273876, 520998747, 527247761, 522524416, 509030275]), (14, [525176727, 534187927, 484913028, 485682567, 319609195, 523102611]), (15, [535289625, 527247761, 510078848, 526684561, 535273241, 511127427]), (17, [93743215, 510635939, 527413123]), (19, [494741927, 510111639, 535273241, 526753563, 526884633]), (20, [366822868, 535285655, 534191899, 295260537, 485748631]), (25, [510867328, 511129472, 422394169, 493693329]), (28, [319623528, 99901668])]

def naeL (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
    (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
    (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))

def img (f : ℕ → ℕ) (l : ℕ) : ℕ :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

def evalLit (A : ℕ → Bool) (l : ℕ) : Bool :=
  A (l / 2) != (l % 2 == 1)

def bitAt (m v : ℕ) : Bool :=
  ((m / 2 ^ v) % 2) == 1

def naeClauseB (A : ℕ → Bool) (c : List ℕ) : Bool :=
  match c with
  | [l0, l1, l2] =>
      let b0 := evalLit A l0
      let b1 := evalLit A l1
      let b2 := evalLit A l2
      (b0 != b1) || (b0 != b2)
  | _ => false

def checkMissRow (d0 m : ℕ) : Bool :=
  (List.range 39).all fun d =>
    d == d0 || naeClauseB (bitAt m) (cl0.getD d [])

def checkAllMiss : Bool :=
  (List.range 39).all fun d0 =>
    checkMissRow d0 (missMasks.getD d0 0)

def occClauses (u : ℕ) : List ℕ :=
  (List.range 39).filter fun d => (cl0.getD d []).any fun l => l / 2 == u

def occLen (u : ℕ) : ℕ := (occClauses u).length

def bitCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => (m % 2) + bitCount k (m / 2)

def checkOtherClauses (u w : ℕ) : Bool :=
  (List.range 39).all fun d =>
    ((cl0.getD d []).any fun l => l / 2 == u) || naeClauseB (bitAt w) (cl0.getD d [])

def checkOccClauses (u : ℕ) (occs : List ℕ) (sm w : ℕ) (swap : Bool) : Bool :=
  (List.range occs.length).all fun idx =>
    let d := occs.getD idx 0
    let flip := (bitAt sm idx) != swap
    let A : ℕ → Bool := fun x => if x == u then bitAt w x != flip else bitAt w x
    naeClauseB A (cl0.getD d [])

def checkVarSplits (u : ℕ) (ws : List ℕ) : Bool :=
  let occs := occClauses u
  let k := occs.length
  ws.all (checkOtherClauses u) &&
  (List.range (2 ^ k)).all fun sm =>
    let pc := bitCount k sm
    (pc < 2 || k - 2 < pc) ||
    ws.any fun w => checkOccClauses u occs sm w false || checkOccClauses u occs sm w true

def checkAllSplits : Bool :=
  splitTable.all fun p => checkVarSplits p.1 p.2

def baseBound (u : ℕ) : ℕ :=
  if u == 8 || u == 18 then 4 else 2

theorem h_allMiss : checkAllMiss = true := by decide
theorem h_allSplits : checkAllSplits = true := by decide
theorem h_cl0_len : cl0.length = 39 := by decide

theorem h_cl0_clause_len_b :
    (List.range 39).all (fun d => (cl0.getD d []).length == 3) = true := by decide

theorem h_cl0_vars_lt_b :
    (List.range 39).all (fun d => (List.range 3).all (fun p => (cl0.getD d []).getD p 0 / 2 < 29)) = true := by decide

theorem h_cl0_vars_distinct_b :
    (List.range 39).all (fun d => (List.range 3).all (fun p => (List.range 3).all (fun q =>
      p == q || (cl0.getD d []).getD p 0 / 2 != (cl0.getD d []).getD q 0 / 2))) = true := by decide

theorem h_occ_len_le6_b :
    (List.range 29).all (fun u => occLen u ≤ 6) = true := by decide

theorem h_non_split_deg_b :
    (List.range 29).all (fun u => splitTable.any (fun p => p.1 == u) || occLen u ≤ baseBound u + 1) = true := by decide

theorem h_sum_baseBound : ((List.range 29).map baseBound).sum = 62 := by decide

theorem h_sum_occLen : ((List.range 29).map occLen).sum = 117 := by decide

lemma cl0_clause_len (d : ℕ) (hd : d < 39) : (cl0.getD d []).length = 3 := by
  have h := List.all_eq_true.mp h_cl0_clause_len_b d (List.mem_range.mpr hd)
  exact beq_iff_eq.mp h

lemma cl0_vars_lt (d : ℕ) (hd : d < 39) (p : ℕ) (hp : p < 3) :
    (cl0.getD d []).getD p 0 / 2 < 29 := by
  have h1 := List.all_eq_true.mp h_cl0_vars_lt_b d (List.mem_range.mpr hd)
  have h2 := List.all_eq_true.mp h1 p (List.mem_range.mpr hp)
  exact of_decide_eq_true h2

lemma cl0_vars_distinct (d : ℕ) (hd : d < 39) (p q : ℕ) (hp : p < 3) (hq : q < 3) (hpq : p ≠ q) :
    (cl0.getD d []).getD p 0 / 2 ≠ (cl0.getD d []).getD q 0 / 2 := by
  have h1 := List.all_eq_true.mp h_cl0_vars_distinct_b d (List.mem_range.mpr hd)
  have h2 := List.all_eq_true.mp h1 p (List.mem_range.mpr hp)
  have h3 := List.all_eq_true.mp h2 q (List.mem_range.mpr hq)
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h3
  rcases h3 with rfl | hne
  · exact absurd rfl hpq
  · exact hne

lemma occ_len_le6 (u : ℕ) (hu : u < 29) : occLen u ≤ 6 := by
  have h := List.all_eq_true.mp h_occ_len_le6_b u (List.mem_range.mpr hu)
  exact of_decide_eq_true h

lemma non_split_deg (u : ℕ) (hu : u < 29) :
    (∃ ws, (u, ws) ∈ splitTable) ∨ occLen u ≤ baseBound u + 1 := by
  have h := List.all_eq_true.mp h_non_split_deg_b u (List.mem_range.mpr hu)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with hsp | hle
  · obtain ⟨⟨u', ws⟩, hmem, hu'⟩ := List.any_eq_true.mp hsp
    have heq : u' = u := beq_iff_eq.mp hu'
    exact Or.inl ⟨ws, heq ▸ hmem⟩
  · exact Or.inr hle

lemma naeClauseB_sound (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ)
    (h : naeClauseB A (F.getD c []) = true) : naeL F A c := by
  unfold naeClauseB at h
  cases hc : F.getD c [] with
  | nil => rw [hc] at h; simp at h
  | cons l0 t1 =>
    cases t1 with
    | nil => rw [hc] at h; simp at h
    | cons l1 t2 =>
      cases t2 with
      | nil => rw [hc] at h; simp at h
      | cons l2 t3 =>
        cases t3 with
        | cons _ _ => rw [hc] at h; simp at h
        | nil =>
          rw [hc] at h
          simp only [Bool.or_eq_true, bne_iff_ne] at h
          unfold naeL
          rw [hc]
          rcases h with h01 | h02
          · refine ⟨0, by simp, 1, by simp, ?_⟩
            simpa [evalLit] using h01
          · refine ⟨0, by simp, 2, by simp, ?_⟩
            simpa [evalLit] using h02

lemma img_div2 (f : ℕ → ℕ) (l : ℕ) : img f l / 2 = f (l / 2) / 2 := by
  unfold img
  omega

lemma img_mod2 (f : ℕ → ℕ) (l : ℕ) : img f l % 2 = (f (l / 2) % 2 + l % 2) % 2 := by
  unfold img
  omega

lemma evalLit_img (A : ℕ → Bool) (f : ℕ → ℕ) (l : ℕ) :
    evalLit (fun v => evalLit A (f v)) l = evalLit A (img f l) := by
  unfold evalLit
  rw [img_div2, img_mod2]
  have h1 : f (l / 2) % 2 = 0 ∨ f (l / 2) % 2 = 1 := by omega
  have h2 : l % 2 = 0 ∨ l % 2 = 1 := by omega
  cases hA : A (f (l / 2) / 2) <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [hA, h1, h2]

lemma getD_map_eq (l : List ℕ) (g : ℕ → ℕ) (p : ℕ) (hp : p < l.length) :
    (l.map g).getD p 0 = g (l.getD p 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hp), List.getD_eq_getElem _ _ hp, List.getElem_map]

lemma naeL_pullback (Cp : List (List ℕ)) (f : ℕ → ℕ) (A A' : ℕ → Bool) (c d : ℕ)
    (hmap : (Cp.getD c []).map (img f) = cl0.getD d [])
    (hagree : ∀ p < (Cp.getD c []).length,
      evalLit A' ((Cp.getD c []).getD p 0) = evalLit A (img f ((Cp.getD c []).getD p 0)))
    (hnae : naeL cl0 A d) : naeL Cp A' c := by
  have hlen : (Cp.getD c []).length = (cl0.getD d []).length := by
    rw [← hmap, List.length_map]
  rcases hnae with ⟨p, hp, q, hq, hne⟩
  have hp' : p < (Cp.getD c []).length := hlen.symm ▸ hp
  have hq' : q < (Cp.getD c []).length := hlen.symm ▸ hq
  refine ⟨p, hp', q, hq', ?_⟩
  have hp_eq : (cl0.getD d []).getD p 0 = img f ((Cp.getD c []).getD p 0) := by
    rw [← hmap, getD_map_eq _ _ _ hp']
  have hq_eq : (cl0.getD d []).getD q 0 = img f ((Cp.getD c []).getD q 0) := by
    rw [← hmap, getD_map_eq _ _ _ hq']
  have h1 := hagree p hp'
  have h2 := hagree q hq'
  unfold evalLit at h1 h2
  rw [h1, h2, ← hp_eq, ← hq_eq]
  exact hne

lemma minl_cl0 (d0 : ℕ) (hd0 : d0 < 39) :
    ∃ A : ℕ → Bool, ∀ d < 39, d ≠ d0 → naeL cl0 A d := by
  refine ⟨bitAt (missMasks.getD d0 0), fun d hd hne => ?_⟩
  have h1 := List.all_eq_true.mp h_allMiss d0 (List.mem_range.mpr hd0)
  have h2 := List.all_eq_true.mp h1 d (List.mem_range.mpr hd)
  simp only [Bool.or_eq_true, beq_iff_eq] at h2
  rcases h2 with rfl | hsat
  · exact absurd rfl hne
  · exact naeClauseB_sound cl0 _ d hsat

def packBits : (ℕ → Bool) → ℕ → ℕ
  | _, 0 => 0
  | P, k + 1 => (if P 0 then 1 else 0) + 2 * packBits (fun i => P (i + 1)) k

lemma packBits_lt (P : ℕ → Bool) : ∀ k, packBits P k < 2 ^ k
  | 0 => by simp [packBits]
  | k + 1 => by
      have ih := packBits_lt (fun i => P (i + 1)) k
      simp only [packBits, pow_succ]
      cases P 0 <;> simp <;> omega

lemma bitAt_packBits (P : ℕ → Bool) :
    ∀ k idx, idx < k → bitAt (packBits P k) idx = P idx
  | 0, _, h => by omega
  | k + 1, 0, _ => by
      simp only [packBits, bitAt, pow_zero, Nat.div_one]
      cases P 0 <;> simp
  | k + 1, idx + 1, h => by
      have ih := bitAt_packBits (fun i => P (i + 1)) k idx (by omega)
      simp only [packBits, bitAt] at ih ⊢
      have hdiv : ((if P 0 then 1 else 0) + 2 * packBits (fun i => P (i + 1)) k) / 2 ^ (idx + 1) =
          packBits (fun i => P (i + 1)) k / 2 ^ idx := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        have h2 : ((if P 0 then 1 else 0) + 2 * packBits (fun i => P (i + 1)) k) / 2 =
            packBits (fun i => P (i + 1)) k := by
          cases P 0
          · simp
          · simp
            omega
        rw [h2]
      rw [hdiv]
      exact ih

lemma bitCount_packBits (P : ℕ → Bool) :
    ∀ k, bitCount k (packBits P k) = ((Finset.range k).filter (fun i => P i = true)).card
  | 0 => by simp [bitCount]
  | k + 1 => by
      have ih := bitCount_packBits (fun i => P (i + 1)) k
      simp only [packBits, bitCount]
      have hmod : ((if P 0 then 1 else 0) + 2 * packBits (fun i => P (i + 1)) k) % 2 =
          if P 0 then 1 else 0 := by
        cases P 0 <;> simp
      have hdiv : ((if P 0 then 1 else 0) + 2 * packBits (fun i => P (i + 1)) k) / 2 =
          packBits (fun i => P (i + 1)) k := by
        cases P 0
        · simp
        · simp
          omega
      rw [hmod, hdiv, ih]
      have hcard : ((Finset.range (k + 1)).filter (fun i => P i = true)).card =
          (if P 0 then 1 else 0) + ((Finset.range k).filter (fun i => P (i + 1) = true)).card := by
        rw [Finset.range_eq_Ico]
        have hsplit : Finset.Ico 0 (k + 1) = insert 0 ((Finset.range k).image (· + 1)) := by
          ext x
          simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
          constructor
          · intro hx
            cases x with
            | zero => exact Or.inl rfl
            | succ y => exact Or.inr ⟨y, by omega, rfl⟩
          · rintro (rfl | ⟨y, hy, rfl⟩) <;> omega
        rw [hsplit, Finset.filter_insert]
        have hnotmem : (0 : ℕ) ∉ ((Finset.range k).image (· + 1)).filter (fun i => P i = true) := by
          simp
        have himg : (((Finset.range k).image (· + 1)).filter (fun i => P i = true)).card =
            ((Finset.range k).filter (fun i => P (i + 1) = true)).card := by
          rw [Finset.filter_image]
          exact Finset.card_image_of_injective _ (fun a b h => by omega)
        cases h0 : P 0 <;> simp [hnotmem, himg, Nat.add_comm]
      omega

lemma sum_baseBound_fin : (Finset.univ : Finset (Fin 29)).sum (fun u => baseBound u.val) = 62 := by
  have h1 : (Finset.univ : Finset (Fin 29)).sum (fun u => baseBound u.val) =
      (Finset.range 29).sum baseBound := by
    rw [Fin.sum_univ_eq_sum_range]
  rw [h1]
  have h2 : (Finset.range 29).sum baseBound = ((List.range 29).map baseBound).sum := by
    rw [← List.sum_toFinset _ (List.nodup_range)]
    congr 1
  rw [h2, h_sum_baseBound]

lemma sum_occLen_fin : (Finset.univ : Finset (Fin 29)).sum (fun u => occLen u.val) = 117 := by
  have h1 : (Finset.univ : Finset (Fin 29)).sum (fun u => occLen u.val) =
      (Finset.range 29).sum occLen := by
    rw [Fin.sum_univ_eq_sum_range]
  rw [h1]
  have h2 : (Finset.range 29).sum occLen = ((List.range 29).map occLen).sum := by
    rw [← List.sum_toFinset _ (List.nodup_range)]
    congr 1
  rw [h2, h_sum_occLen]

lemma occClauses_nodup (u : ℕ) : (occClauses u).Nodup :=
  List.Nodup.filter _ List.nodup_range

lemma mem_occClauses_iff (u d : ℕ) :
    d ∈ occClauses u ↔ d < 39 ∧ ∃ p < 3, (cl0.getD d []).getD p 0 / 2 = u := by
  unfold occClauses
  rw [List.mem_filter, List.mem_range, List.any_eq_true]
  constructor
  · rintro ⟨hd, l, hl, hlu⟩
    rw [beq_iff_eq] at hlu
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hl
    have hlen := cl0_clause_len d hd
    refine ⟨hd, p, hlen ▸ hp, ?_⟩
    rw [List.getD_eq_getElem _ _ hp]
    exact hlu
  · rintro ⟨hd, p, hp, hpu⟩
    have hlen := cl0_clause_len d hd
    have hp' : p < (cl0.getD d []).length := hlen.symm ▸ hp
    refine ⟨hd, (cl0.getD d []).getD p 0, ?_, beq_iff_eq.mpr hpu⟩
    rw [List.getD_eq_getElem _ _ hp']
    exact List.getElem_mem hp'

open Classical in
noncomputable def varClausesCp (Cp : List (List ℕ)) (v : ℕ) : Finset (Fin Cp.length) :=
  Finset.univ.filter fun c => ∃ p < 3, (Cp.getD c.val []).getD p 0 / 2 = v

noncomputable def fiberOf (m : ℕ) (f : ℕ → ℕ) (u : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun v => f v.val / 2 = u

noncomputable def occCpOf (m : ℕ) (dMap : ℕ → ℕ) (u : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun c => dMap c.val ∈ occClauses u

noncomputable def occFinOf (u : ℕ) : Finset (Fin 39) :=
  Finset.univ.filter fun d => d.val ∈ occClauses u

lemma occFinOf_card (u : ℕ) : (occFinOf u).card = occLen u := by
  have hsub : (occFinOf u).image Fin.val = (occClauses u).toFinset := by
    ext x
    simp only [Finset.mem_image, occFinOf, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨d, hd, rfl⟩; exact hd
    · intro hx
      have hlt := (mem_occClauses_iff u x).mp hx |>.1
      exact ⟨⟨x, hlt⟩, hx, rfl⟩
  rw [← Finset.card_image_of_injective (occFinOf u) Fin.val_injective, hsub,
    List.toFinset_card_of_nodup (occClauses_nodup u)]
  rfl

lemma varClausesCp_ge2
    (Cp : List (List ℕ))
    (hsq2 : ∀ v : ℕ, v < Cp.length → ∃ c : ℕ, c < Cp.length ∧ ∃ p : ℕ, p < (Cp.getD c []).length ∧ (Cp.getD c []).getD p 0 / 2 = v)
    (hbad : ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cp.length → naeL Cp A c)
    (hminl : ∀ c : ℕ, c < Cp.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < Cp.length → d ≠ c → naeL Cp A d)
    (hCp_clen : ∀ c < Cp.length, (Cp.getD c []).length = 3)
    (hCp_vars_distinct : ∀ c < Cp.length, ∀ p q, p < 3 → q < 3 → p ≠ q →
      (Cp.getD c []).getD p 0 / 2 ≠ (Cp.getD c []).getD q 0 / 2)
    (v : ℕ) (hv : v < Cp.length) : 2 ≤ (varClausesCp Cp v).card := by
  classical
  obtain ⟨c0, hc0, p0, hp0, hvp0⟩ := hsq2 v hv
  have hp0' : p0 < 3 := (hCp_clen c0 hc0) ▸ hp0
  let c0F : Fin Cp.length := ⟨c0, hc0⟩
  have hc0_mem : c0F ∈ varClausesCp Cp v := by
    simp only [varClausesCp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨p0, hp0', hvp0⟩
  by_contra hlt
  have hcard1 : (varClausesCp Cp v).card = 1 := by
    have hpos : 0 < (varClausesCp Cp v).card := Finset.card_pos.mpr ⟨c0F, hc0_mem⟩
    omega
  have huniq : ∀ c : Fin Cp.length, c ∈ varClausesCp Cp v → c = c0F := by
    intro c hc
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
    have h1 : c = a := Finset.mem_singleton.mp (ha ▸ hc)
    have h2 : c0F = a := Finset.mem_singleton.mp (ha ▸ hc0_mem)
    exact h1.trans h2.symm
  obtain ⟨A, hA⟩ := hminl c0 hc0
  let p1 : ℕ := if p0 = 0 then 1 else 0
  have hp1 : p1 < 3 := by dsimp [p1]; split_ifs <;> omega
  have hp01 : p0 ≠ p1 := by dsimp [p1]; split_ifs <;> omega
  let l0 := (Cp.getD c0 []).getD p0 0
  let l1 := (Cp.getD c0 []).getD p1 0
  have hl1_ne : l1 / 2 ≠ v := by
    rw [← hvp0]
    exact fun heq => hCp_vars_distinct c0 hc0 p0 p1 hp0' hp1 hp01 heq.symm
  let A' : ℕ → Bool := fun w =>
    if w = v then (!(evalLit A l1)) != (l0 % 2 == 1) else A w
  apply hbad
  refine ⟨A', fun c hc => ?_⟩
  by_cases hcc0 : c = c0
  · subst hcc0
    have hl0_eval : evalLit A' l0 = !(evalLit A l1) := by
      change (A' (l0 / 2) != (l0 % 2 == 1)) = !(evalLit A l1)
      dsimp only [A']
      rw [ite_eq_left_iff.mpr (fun h => absurd hvp0 h)]
      cases evalLit A l1 <;> cases (l0 % 2 == 1) <;> rfl
    have hl1_eval : evalLit A' l1 = evalLit A l1 := by
      change (A' (l1 / 2) != (l1 % 2 == 1)) = (A (l1 / 2) != (l1 % 2 == 1))
      congr 1
      dsimp only [A']
      exact ite_eq_right_iff.mpr (fun h => absurd h hl1_ne)
    refine ⟨p0, (hCp_clen c hc).symm ▸ hp0', p1, (hCp_clen c hc).symm ▸ hp1, ?_⟩
    change evalLit A' l0 ≠ evalLit A' l1
    rw [hl0_eval, hl1_eval]
    cases evalLit A l1 <;> decide
  · have hnae := hA c hc hcc0
    rcases hnae with ⟨p, hp, q, hq, hne⟩
    have hne_v : ∀ r < (Cp.getD c []).length, (Cp.getD c []).getD r 0 / 2 ≠ v := by
      intro r hr heq
      have hr' : r < 3 := (hCp_clen c hc) ▸ hr
      have hmem : (⟨c, hc⟩ : Fin Cp.length) ∈ varClausesCp Cp v := by
        simp only [varClausesCp, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨r, hr', heq⟩
      exact hcc0 (congrArg Fin.val (huniq ⟨c, hc⟩ hmem))
    have hag : ∀ r < (Cp.getD c []).length,
        A' ((Cp.getD c []).getD r 0 / 2) = A ((Cp.getD c []).getD r 0 / 2) := by
      intro r hr
      dsimp only [A']
      exact ite_eq_right_iff.mpr (fun h => absurd h (hne_v r hr))
    refine ⟨p, hp, q, hq, ?_⟩
    rw [hag p hp, hag q hq]
    exact hne

lemma sum_occCpOf_eq (m : ℕ) (dMap : ℕ → ℕ) (hdMap_lt : ∀ c < m, dMap c < 39) :
    (Finset.univ : Finset (Fin 29)).sum (fun u => (occCpOf m dMap u.val).card) = 3 * m := by
  classical
  have h1 : (Finset.univ : Finset (Fin 29)).sum (fun u => (occCpOf m dMap u.val).card) =
      (Finset.univ : Finset (Fin 29)).sum (fun u => (Finset.univ : Finset (Fin m)).sum
        (fun c => if dMap c.val ∈ occClauses u.val then 1 else 0)) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold occCpOf
    rw [Finset.card_filter]
  rw [h1, Finset.sum_comm]
  have h2 : ∀ c : Fin m,
      (Finset.univ : Finset (Fin 29)).sum (fun u => if dMap c.val ∈ occClauses u.val then 1 else 0) = 3 := by
    intro c
    rw [← Finset.card_filter]
    let g : Fin 3 → Fin 29 := fun p =>
      ⟨(cl0.getD (dMap c.val) []).getD p.val 0 / 2, cl0_vars_lt (dMap c.val) (hdMap_lt c.val c.isLt) p.val p.isLt⟩
    have hg_inj : Function.Injective g := by
      intro p q hpq
      by_contra hne
      have hpq' : p.val ≠ q.val := fun h => hne (Fin.ext h)
      exact cl0_vars_distinct (dMap c.val) (hdMap_lt c.val c.isLt) p.val q.val p.isLt q.isLt hpq' (congrArg Fin.val hpq)
    have heq : (Finset.univ.filter fun u : Fin 29 => dMap c.val ∈ occClauses u.val) = Finset.univ.image g := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, mem_occClauses_iff]
      constructor
      · rintro ⟨_, p, hp, hpu⟩
        exact ⟨⟨p, hp⟩, Fin.ext hpu⟩
      · rintro ⟨p, rfl⟩
        exact ⟨hdMap_lt c.val c.isLt, p.val, p.isLt, rfl⟩
    rw [heq, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
  simp [h2, Nat.mul_comm]

lemma fiber_special_aux
    (Cp : List (List ℕ)) (f dMap : ℕ → ℕ)
    (hbad : ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cp.length → naeL Cp A c)
    (hdMap_lt : ∀ c < Cp.length, dMap c < 39)
    (hdMap_eq : ∀ c < Cp.length, (Cp.getD c []).map (img f) = cl0.getD (dMap c) [])
    (hdMap_surj : ∀ d0 < 39, ∃ c < Cp.length, dMap c = d0)
    (hCp_clen : ∀ c < Cp.length, (Cp.getD c []).length = 3)
    (hCp_var_map : ∀ c < Cp.length, ∀ p < 3,
      f ((Cp.getD c []).getD p 0 / 2) / 2 = (cl0.getD (dMap c) []).getD p 0 / 2)
    (hvarClauses_ge2 : ∀ v < Cp.length, 2 ≤ (varClausesCp Cp v).card)
    (hvarClauses_disj : ∀ u, Set.PairwiseDisjoint (fiberOf Cp.length f u : Set (Fin Cp.length)) (fun v => varClausesCp Cp v.val))
    (hvarClauses_sub_occCp : ∀ u, ∀ v ∈ fiberOf Cp.length f u, ∀ c ∈ varClausesCp Cp v.val, c ∈ occCpOf Cp.length dMap u)
    (hoccLen_le_occCp : ∀ u, occLen u ≤ (occCpOf Cp.length dMap u).card)
    (h39_le : 39 ≤ Cp.length)
    (u : ℕ) (ws : List ℕ) (hmem : (u, ws) ∈ splitTable) :
    (fiberOf Cp.length f u).card ≤ max 1 (2 * ((occCpOf Cp.length dMap u).card - occLen u)) := by
  classical
  let dFin : Fin Cp.length → Fin 39 := fun c => ⟨dMap c.val, hdMap_lt c.val c.isLt⟩
  let eu := (occCpOf Cp.length dMap u).card - occLen u
  by_contra hgt
  have h1lt : 1 < (fiberOf Cp.length f u).card := by omega
  have h2elt : 2 * eu < (fiberOf Cp.length f u).card := by omega
  let occs := occClauses u
  let k := occs.length
  let pre : Fin 39 → Finset (Fin Cp.length) := fun d => (occCpOf Cp.length dMap u).filter (fun c => dFin c = d)
  have hpre_pos : ∀ d ∈ occFinOf u, 1 ≤ (pre d).card := by
    intro d hd
    simp only [occFinOf, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    obtain ⟨c, hc, hcd⟩ := hdMap_surj d.val d.isLt
    exact Finset.card_pos.mpr ⟨⟨c, hc⟩, by
      simp only [pre, occCpOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hcd.symm ▸ hd, Fin.ext hcd⟩⟩
  have hsum_pre : (occFinOf u).sum (fun d => (pre d).card) = (occCpOf Cp.length dMap u).card := by
    have hcard := Finset.card_eq_sum_card_fiberwise
      (s := occCpOf Cp.length dMap u) (t := occFinOf u) (f := dFin) (fun c hc => by
        simp only [Finset.mem_coe, occCpOf, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        simp only [Finset.mem_coe, occFinOf, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hc)
    exact hcard.symm
  have hsum_pre_sub : (occFinOf u).sum (fun d => (pre d).card - 1) = eu := by
    have hadd : (occFinOf u).sum (fun d => (pre d).card - 1) + (occFinOf u).card =
        (occFinOf u).sum (fun d => (pre d).card) := by
      calc (occFinOf u).sum (fun d => (pre d).card - 1) + (occFinOf u).card
          = (occFinOf u).sum (fun d => (pre d).card - 1) + (occFinOf u).sum (fun _ => 1) := by simp
        _ = (occFinOf u).sum (fun d => ((pre d).card - 1) + 1) := by rw [Finset.sum_add_distrib]
        _ = (occFinOf u).sum (fun d => (pre d).card) := by
            refine Finset.sum_congr rfl fun d hd => ?_
            have hp := hpre_pos d hd
            omega
    have hkc := occFinOf_card u
    have hle := hoccLen_le_occCp u
    dsimp only [eu]
    omega
  let colliding : Finset (Fin Cp.length) := (occCpOf Cp.length dMap u).filter (fun c => 2 ≤ (pre (dFin c)).card)
  have hcoll_le : colliding.card ≤ 2 * eu := by
    have hcard := Finset.card_eq_sum_card_fiberwise
      (s := colliding) (t := occFinOf u) (f := dFin) (fun c hc => by
        simp only [Finset.mem_coe, colliding, occCpOf, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        simp only [Finset.mem_coe, occFinOf, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hc.1)
    rw [hcard, ← hsum_pre_sub, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    by_cases h2 : 2 ≤ (pre d).card
    · have heq : colliding.filter (fun c => dFin c = d) = pre d := by
        ext c
        simp only [colliding, pre, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hc1, _⟩, hc2⟩; exact ⟨hc1, hc2⟩
        · rintro ⟨hc1, hc2⟩; exact ⟨⟨hc1, hc2.symm ▸ h2⟩, hc2⟩
      rw [heq]
      omega
    · have hempty : colliding.filter (fun c => dFin c = d) = ∅ := by
        ext c
        simp only [colliding, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, hc2⟩, hcd⟩
        rw [hcd] at hc2
        exact h2 hc2
      rw [hempty, Finset.card_empty]
      omega
  let badVars : Finset (Fin Cp.length) := (fiberOf Cp.length f u).filter (fun v => ∃ c ∈ colliding, c ∈ varClausesCp Cp v.val)
  have hbadVars_le : badVars.card ≤ colliding.card := by
    let pickC : Fin Cp.length → Fin Cp.length := fun v =>
      if hv : ∃ c ∈ colliding, c ∈ varClausesCp Cp v.val then Classical.choose hv else ⟨0, by omega⟩
    have hpick_mem : ∀ v ∈ badVars, pickC v ∈ colliding := by
      intro v hv
      simp only [badVars, Finset.mem_filter] at hv
      dsimp only [pickC]
      split_ifs with h
      · exact (Classical.choose_spec h).1
      · exact absurd hv.2 h
    have hpick_vc : ∀ v ∈ badVars, pickC v ∈ varClausesCp Cp v.val := by
      intro v hv
      simp only [badVars, Finset.mem_filter] at hv
      dsimp only [pickC]
      split_ifs with h
      · exact (Classical.choose_spec h).2
      · exact absurd hv.2 h
    have hpick_inj : Set.InjOn pickC (badVars : Set (Fin Cp.length)) := by
      intro v1 hv1 v2 hv2 heq
      by_contra hne
      have hv1f : v1 ∈ fiberOf Cp.length f u := (Finset.mem_filter.mp hv1).1
      have hv2f : v2 ∈ fiberOf Cp.length f u := (Finset.mem_filter.mp hv2).1
      have hc1 := hpick_vc v1 hv1
      have hc2 := hpick_vc v2 hv2
      rw [heq] at hc1
      exact Finset.disjoint_left.mp (hvarClauses_disj u hv1f hv2f hne) hc1 hc2
    calc badVars.card
        = (badVars.image pickC).card := (Finset.card_image_of_injOn hpick_inj).symm
      _ ≤ colliding.card := Finset.card_le_card (by
          intro c hc
          rw [Finset.mem_image] at hc
          obtain ⟨v, hv, rfl⟩ := hc
          exact hpick_mem v hv)
  have hdiff_pos : 0 < (fiberOf Cp.length f u \ badVars).card := by
    have hsub : badVars ⊆ fiberOf Cp.length f u := Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  obtain ⟨v0, hv0_sdiff⟩ := Finset.card_pos.mp hdiff_pos
  have hv0 : v0 ∈ fiberOf Cp.length f u := (Finset.mem_sdiff.mp hv0_sdiff).1
  have hv0_not_bad : v0 ∉ badVars := (Finset.mem_sdiff.mp hv0_sdiff).2
  have hv0_clean : ∀ c : Fin Cp.length, c ∈ varClausesCp Cp v0.val → ∀ c' : Fin Cp.length, dMap c'.val = dMap c.val → c' = c := by
    intro c hc c' hdeq
    by_contra hne
    have hc_occ : c ∈ occCpOf Cp.length dMap u := hvarClauses_sub_occCp u v0 hv0 c hc
    have hc'_occ : c' ∈ occCpOf Cp.length dMap u := by
      simp only [occCpOf, Finset.mem_filter, Finset.mem_univ, true_and] at hc_occ ⊢
      rwa [hdeq]
    have hc_pre : c ∈ pre (dFin c) := Finset.mem_filter.mpr ⟨hc_occ, rfl⟩
    have hc'_pre : c' ∈ pre (dFin c) := Finset.mem_filter.mpr ⟨hc'_occ, Fin.ext hdeq⟩
    have h2le : 2 ≤ (pre (dFin c)).card := by
      have hpair : ({c, c'} : Finset (Fin Cp.length)) ⊆ pre (dFin c) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hc_pre
        · exact hc'_pre
      have hpc : ({c, c'} : Finset (Fin Cp.length)).card = 2 := Finset.card_pair (Ne.symm hne)
      exact hpc ▸ Finset.card_le_card hpair
    have hc_coll : c ∈ colliding := Finset.mem_filter.mpr ⟨hc_occ, h2le⟩
    exact hv0_not_bad (Finset.mem_filter.mpr ⟨hv0, ⟨c, hc_coll, hc⟩⟩)
  have h_var_splits := List.all_eq_true.mp h_allSplits (u, ws) hmem
  simp only [checkVarSplits, Bool.and_eq_true] at h_var_splits
  obtain ⟨h_other_all, h_masks_all⟩ := h_var_splits
  let P : ℕ → Bool := fun idx =>
    decide (∃ c : Fin Cp.length, dMap c.val = occs.getD idx 0 ∧ c ∈ varClausesCp Cp v0.val)
  let sm := packBits P k
  have hsm_lt : sm < 2 ^ k := packBits_lt P k
  have hidx_lt39 : ∀ idx < k, occs.getD idx 0 < 39 := by
    intro idx hidx
    have hm : occs.getD idx 0 ∈ occs := by
      rw [List.getD_eq_getElem _ _ hidx]
      exact List.getElem_mem hidx
    exact ((mem_occClauses_iff u _).mp hm).1
  let gIdx : Fin k → Fin 39 := fun i => ⟨occs.getD i.val 0, hidx_lt39 i.val i.isLt⟩
  have hgIdx_inj : Function.Injective gIdx := by
    intro i j hij
    have heq : occs.getD i.val 0 = occs.getD j.val 0 := congrArg Fin.val hij
    rw [List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt] at heq
    have hnd := occClauses_nodup u
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
  let T0 : Finset (Fin k) := Finset.univ.filter fun i => P i.val = true
  have hT0_eq : T0.image gIdx = (varClausesCp Cp v0.val).image dFin := by
    ext d
    simp only [Finset.mem_image, T0, Finset.mem_filter, Finset.mem_univ, true_and, P, decide_eq_true_eq]
    constructor
    · rintro ⟨i, ⟨c, hcd, hcv0⟩, rfl⟩
      exact ⟨c, hcv0, Fin.ext hcd⟩
    · rintro ⟨c, hcv0, rfl⟩
      have hdocc : dMap c.val ∈ occs := by
        have hc_occ := hvarClauses_sub_occCp u v0 hv0 c hcv0
        simpa [occCpOf] using hc_occ
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hdocc
      have hg : occs.getD idx 0 = dMap c.val := by rw [List.getD_eq_getElem _ _ hidx]; exact hget
      refine ⟨⟨idx, hidx⟩, ⟨c, hg.symm, hcv0⟩, Fin.ext hg⟩
  have hdFin_inj_v0 : Set.InjOn dFin (varClausesCp Cp v0.val : Set (Fin Cp.length)) := by
    intro c1 hc1 c2 hc2 heq
    exact (hv0_clean c1 hc1 c2 (congrArg Fin.val heq).symm).symm
  have hT0_card : T0.card = (varClausesCp Cp v0.val).card := by
    rw [← Finset.card_image_of_injective T0 hgIdx_inj, hT0_eq, Finset.card_image_of_injOn hdFin_inj_v0]
  have hpc_eq : bitCount k sm = T0.card := by
    rw [bitCount_packBits P k]
    have hbi : ((Finset.range k).filter (fun i => P i = true)) = T0.image Fin.val := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, T0, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx, hpx⟩; exact ⟨⟨x, hx⟩, hpx, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨i.isLt, hi⟩
    rw [hbi, Finset.card_image_of_injective _ Fin.val_injective]
  have hv0_ge2 := hvarClauses_ge2 v0.val v0.isLt
  have hpc_ge2 : 2 ≤ bitCount k sm := by omega
  let rest : Finset (Fin Cp.length) := (fiberOf Cp.length f u).erase v0
  have hrest_card : rest.card = (fiberOf Cp.length f u).card - 1 := Finset.card_erase_of_mem hv0
  let B : Finset (Fin Cp.length) := rest.biUnion (fun v => varClausesCp Cp v.val)
  have hB_card : 2 * rest.card ≤ B.card := by
    have hdisj_rest : Set.PairwiseDisjoint (rest : Set (Fin Cp.length)) (fun v => varClausesCp Cp v.val) :=
      (hvarClauses_disj u).subset (by intro v hv; exact Finset.mem_of_mem_erase hv)
    rw [Finset.card_biUnion hdisj_rest]
    calc 2 * rest.card
        = rest.sum (fun _ => 2) := by simp [Nat.mul_comm]
      _ ≤ rest.sum (fun v => (varClausesCp Cp v.val).card) :=
          Finset.sum_le_sum fun v _ => hvarClauses_ge2 v.val v.isLt
  have hB_disj : Disjoint B (varClausesCp Cp v0.val) := by
    rw [Finset.disjoint_left]
    intro c hcB hc0
    rw [Finset.mem_biUnion] at hcB
    obtain ⟨v, hv, hcv⟩ := hcB
    have hne : v ≠ v0 := Finset.ne_of_mem_erase hv
    have hvf : v ∈ fiberOf Cp.length f u := Finset.mem_of_mem_erase hv
    exact Finset.disjoint_left.mp (hvarClauses_disj u hvf hv0 hne) hcv hc0
  have hBu_sub : B ∪ varClausesCp Cp v0.val ⊆ occCpOf Cp.length dMap u := by
    intro c hc
    rw [Finset.mem_union] at hc
    rcases hc with hcB | hc0
    · rw [Finset.mem_biUnion] at hcB
      obtain ⟨v, hv, hcv⟩ := hcB
      exact hvarClauses_sub_occCp u v (Finset.mem_of_mem_erase hv) c hcv
    · exact hvarClauses_sub_occCp u v0 hv0 c hc0
  have hBu_le : B.card + (varClausesCp Cp v0.val).card ≤ (occCpOf Cp.length dMap u).card := by
    rw [← Finset.card_union_of_disjoint hB_disj]
    exact Finset.card_le_card hBu_sub
  have hocc_eq : (occCpOf Cp.length dMap u).card = k + eu := by
    have hle := hoccLen_le_occCp u
    dsimp only [eu, k, occs, occLen] at *
    omega
  have hpc_le : bitCount k sm ≤ k - 2 := by omega
  have hsm_ok := List.all_eq_true.mp h_masks_all sm (List.mem_range.mpr hsm_lt)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hsm_ok
  have hws_any : ws.any (fun w => checkOccClauses u occs sm w false || checkOccClauses u occs sm w true) = true := by
    rcases hsm_ok with (hbad1 | hbad2) | hgood
    · change bitCount k sm < 2 at hbad1
      omega
    · change k - 2 < bitCount k sm at hbad2
      omega
    · exact hgood
  obtain ⟨w, hw_mem, hw_occ⟩ := List.any_eq_true.mp hws_any
  have hw_other : checkOtherClauses u w = true := List.all_eq_true.mp h_other_all w hw_mem
  have hswap_ex : ∃ swap : Bool, checkOccClauses u occs sm w swap = true := by
    simp only [Bool.or_eq_true] at hw_occ
    rcases hw_occ with hF | hT
    · exact ⟨false, hF⟩
    · exact ⟨true, hT⟩
  obtain ⟨swap, hswap⟩ := hswap_ex
  let A' : ℕ → Bool := fun v =>
    let base := bitAt w (f v / 2)
    let val := if f v / 2 == u then base != ((v == v0.val) != swap) else base
    val != (f v % 2 == 1)
  apply hbad
  refine ⟨A', fun c hc => ?_⟩
  let d := dMap c
  have hd : d < 39 := hdMap_lt c hc
  by_cases hdocc : d ∈ occs
  · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hdocc
    have hg : occs.getD idx 0 = d := by rw [List.getD_eq_getElem _ _ hidx]; exact hget
    have hcheck := List.all_eq_true.mp hswap idx (List.mem_range.mpr hidx)
    rw [hg, bitAt_packBits P k idx hidx] at hcheck
    let flip := P idx != swap
    let Ad : ℕ → Bool := fun x => if x == u then bitAt w x != flip else bitAt w x
    refine naeL_pullback Cp f Ad A' c d (hdMap_eq c hc) (fun p hp => ?_) (naeClauseB_sound cl0 Ad d hcheck)
    have hp' : p < 3 := (hCp_clen c hc) ▸ hp
    let l := (Cp.getD c []).getD p 0
    have h1 : evalLit A' l = evalLit (fun v => evalLit Ad (f v)) l := by
      unfold evalLit
      change (A' (l / 2) != (l % 2 == 1)) = ((Ad (f (l / 2) / 2) != (f (l / 2) % 2 == 1)) != (l % 2 == 1))
      congr 1
      dsimp only [A', Ad]
      by_cases hfu : f (l / 2) / 2 = u
      · have hbeq : (f (l / 2) / 2 == u) = true := beq_iff_eq.mpr hfu
        simp only [hbeq, ite_true]
        have hPeq : (l / 2 == v0.val) = P idx := by
          dsimp only [P]
          rw [hg]
          by_cases hlv0 : l / 2 = v0.val
          · rw [beq_iff_eq.mpr hlv0, eq_comm, decide_eq_true_eq]
            refine ⟨⟨c, hc⟩, rfl, ?_⟩
            simp only [varClausesCp, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨p, hp', hlv0⟩
          · rw [beq_eq_false_iff_ne.mpr hlv0, eq_comm, decide_eq_false_iff_not]
            rintro ⟨c', hc'd, hc'v0⟩
            have hceq : (⟨c, hc⟩ : Fin Cp.length) = c' := hv0_clean c' hc'v0 ⟨c, hc⟩ hc'd.symm
            have hcv0 : (⟨c, hc⟩ : Fin Cp.length) ∈ varClausesCp Cp v0.val := hceq ▸ hc'v0
            simp only [varClausesCp, Finset.mem_filter, Finset.mem_univ, true_and] at hcv0
            obtain ⟨q, hq, hqv0⟩ := hcv0
            have hpq : p ≠ q := fun heq => hlv0 (by simpa [l, heq] using hqv0)
            have hm1 := hCp_var_map c hc p hp'
            have hm2 := hCp_var_map c hc q hq
            have hv0u : f v0.val / 2 = u := by
              simpa [fiberOf] using hv0
            rw [hfu] at hm1
            rw [hqv0, hv0u] at hm2
            exact cl0_vars_distinct d hd p q hp' hq hpq (hm1.symm.trans hm2)
        rw [hPeq]
      · have hbeq : (f (l / 2) / 2 == u) = false := beq_eq_false_iff_ne.mpr hfu
        simp only [hbeq, Bool.false_eq_true, ite_false]
    rw [h1, evalLit_img]
  · have hcheck := List.all_eq_true.mp hw_other d (List.mem_range.mpr hd)
    simp only [Bool.or_eq_true] at hcheck
    have hnot_any : ((cl0.getD d []).any fun l => l / 2 == u) = false := by
      cases hany : (cl0.getD d []).any fun l => l / 2 == u
      · rfl
      · exfalso
        apply hdocc
        exact List.mem_filter.mpr ⟨List.mem_range.mpr hd, hany⟩
    have hcheck' : naeClauseB (bitAt w) (cl0.getD d []) = true := by
      rcases hcheck with h1 | h2
      · rw [hnot_any] at h1
        exact Bool.noConfusion h1
      · exact h2
    refine naeL_pullback Cp f (bitAt w) A' c d (hdMap_eq c hc) (fun p hp => ?_) (naeClauseB_sound cl0 (bitAt w) d hcheck')
    have hp' : p < 3 := (hCp_clen c hc) ▸ hp
    let l := (Cp.getD c []).getD p 0
    have hfu_ne : f (l / 2) / 2 ≠ u := by
      intro hfu
      apply hdocc
      rw [mem_occClauses_iff]
      refine ⟨hd, p, hp', ?_⟩
      have hm := hCp_var_map c hc p hp'
      rw [hfu] at hm
      exact hm.symm
    have h1 : evalLit A' l = evalLit (fun v => evalLit (bitAt w) (f v)) l := by
      unfold evalLit
      have hbeq : (f (l / 2) / 2 == u) = false := beq_eq_false_iff_ne.mpr hfu_ne
      simp only [A', hbeq, Bool.false_eq_true, ite_false]
    rw [h1, evalLit_img]

lemma main_refute
    (Cp : List (List ℕ)) (f : ℕ → ℕ)
    (hsq2 : ∀ v : ℕ, v < Cp.length → ∃ c : ℕ, c < Cp.length ∧ ∃ p : ℕ, p < (Cp.getD c []).length ∧ (Cp.getD c []).getD p 0 / 2 = v)
    (hbad : ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cp.length → naeL Cp A c)
    (hminl : ∀ c : ℕ, c < Cp.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < Cp.length → d ≠ c → naeL Cp A d)
    (honto : ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < cl0.length ∧ (Cp.getD c []).map (img f) = cl0.getD d [])
    (hlen : Cp.length ≤ 41) : False := by
  classical
  let dMap : ℕ → ℕ := fun c => if hc : c < Cp.length then Classical.choose (honto c hc) else 0
  have hdMap_lt : ∀ c < Cp.length, dMap c < 39 := by
    intro c hc
    have hs := Classical.choose_spec (honto c hc)
    dsimp only [dMap]
    split_ifs
    exact h_cl0_len ▸ hs.1
  have hdMap_eq : ∀ c < Cp.length, (Cp.getD c []).map (img f) = cl0.getD (dMap c) [] := by
    intro c hc
    have hs := Classical.choose_spec (honto c hc)
    dsimp only [dMap]
    split_ifs
    exact hs.2
  have hdMap_surj : ∀ d0 < 39, ∃ c < Cp.length, dMap c = d0 := by
    intro d0 hd0
    by_contra hno
    push Not at hno
    obtain ⟨A, hA⟩ := minl_cl0 d0 hd0
    apply hbad
    refine ⟨fun v => evalLit A (f v), fun c hc => ?_⟩
    exact naeL_pullback Cp f A (fun v => evalLit A (f v)) c (dMap c) (hdMap_eq c hc)
      (fun p _ => evalLit_img A f _) (hA (dMap c) (hdMap_lt c hc) (hno c hc))
  let dFin : Fin Cp.length → Fin 39 := fun c => ⟨dMap c.val, hdMap_lt c.val c.isLt⟩
  have hdFin_surj : Function.Surjective dFin := by
    intro d0
    obtain ⟨c, hc, hcd⟩ := hdMap_surj d0.val d0.isLt
    exact ⟨⟨c, hc⟩, Fin.ext hcd⟩
  have h39_le : 39 ≤ Cp.length := by
    have hcard := Fintype.card_le_of_surjective dFin hdFin_surj
    simpa using hcard
  have hCp_clen : ∀ c < Cp.length, (Cp.getD c []).length = 3 := by
    intro c hc
    have h1 := hdMap_eq c hc
    have h2 : ((Cp.getD c []).map (img f)).length = (cl0.getD (dMap c) []).length := congrArg List.length h1
    rw [List.length_map, cl0_clause_len _ (hdMap_lt c hc)] at h2
    exact h2
  have hCp_var_map : ∀ c < Cp.length, ∀ p < 3,
      f ((Cp.getD c []).getD p 0 / 2) / 2 = (cl0.getD (dMap c) []).getD p 0 / 2 := by
    intro c hc p hp
    have h1 := hdMap_eq c hc
    have hp' : p < (Cp.getD c []).length := (hCp_clen c hc).symm ▸ hp
    have h2 : (cl0.getD (dMap c) []).getD p 0 = img f ((Cp.getD c []).getD p 0) := by
      rw [← h1, getD_map_eq _ _ _ hp']
    rw [h2, img_div2]
  have hCp_vars_distinct : ∀ c < Cp.length, ∀ p q, p < 3 → q < 3 → p ≠ q →
      (Cp.getD c []).getD p 0 / 2 ≠ (Cp.getD c []).getD q 0 / 2 := by
    intro c hc p q hp hq hpq heq
    have hd := hdMap_lt c hc
    have h1 := hCp_var_map c hc p hp
    have h2 := hCp_var_map c hc q hq
    rw [heq] at h1
    exact cl0_vars_distinct (dMap c) hd p q hp hq hpq (h1.symm.trans h2)
  have hf_lt : ∀ v < Cp.length, f v / 2 < 29 := by
    intro v hv
    obtain ⟨c, hc, p, hp, hvp⟩ := hsq2 v hv
    have hp' : p < 3 := (hCp_clen c hc) ▸ hp
    rw [← hvp, hCp_var_map c hc p hp']
    exact cl0_vars_lt (dMap c) (hdMap_lt c hc) p hp'
  have hvarClauses_ge2 : ∀ v < Cp.length, 2 ≤ (varClausesCp Cp v).card :=
    varClausesCp_ge2 Cp hsq2 hbad hminl hCp_clen hCp_vars_distinct
  have hvarClauses_disj : ∀ u, Set.PairwiseDisjoint (fiberOf Cp.length f u : Set (Fin Cp.length)) (fun v => varClausesCp Cp v.val) := by
    intro u v1 hv1 v2 hv2 hne
    simp only [Finset.mem_coe, fiberOf, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    change Disjoint (varClausesCp Cp v1.val) (varClausesCp Cp v2.val)
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [varClausesCp, Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
    obtain ⟨p1, hp1, h1⟩ := hc1
    obtain ⟨p2, hp2, h2⟩ := hc2
    have hp12 : p1 ≠ p2 := by
      intro hpeq
      subst hpeq
      exact hne (Fin.ext (h1.symm.trans h2))
    have hm1 := hCp_var_map c.val c.isLt p1 hp1
    have hm2 := hCp_var_map c.val c.isLt p2 hp2
    rw [h1, hv1] at hm1
    rw [h2, hv2] at hm2
    exact cl0_vars_distinct (dMap c.val) (hdMap_lt c.val c.isLt) p1 p2 hp1 hp2 hp12 (hm1.symm.trans hm2)
  have hvarClauses_sub_occCp : ∀ u, ∀ v ∈ fiberOf Cp.length f u, ∀ c ∈ varClausesCp Cp v.val, c ∈ occCpOf Cp.length dMap u := by
    intro u v hv c hc
    simp only [fiberOf, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [varClausesCp, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨p, hp, hvp⟩ := hc
    simp only [occCpOf, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mem_occClauses_iff]
    refine ⟨hdMap_lt c.val c.isLt, p, hp, ?_⟩
    have hm := hCp_var_map c.val c.isLt p hp
    rw [hvp, hv] at hm
    exact hm.symm
  have hdeg_bound : ∀ u, 2 * (fiberOf Cp.length f u).card ≤ (occCpOf Cp.length dMap u).card := by
    intro u
    have hbi_sub : (fiberOf Cp.length f u).biUnion (fun v => varClausesCp Cp v.val) ⊆ occCpOf Cp.length dMap u := by
      intro c hc
      rw [Finset.mem_biUnion] at hc
      obtain ⟨v, hv, hcv⟩ := hc
      exact hvarClauses_sub_occCp u v hv c hcv
    have hsum_le : (fiberOf Cp.length f u).sum (fun v => (varClausesCp Cp v.val).card) ≤ (occCpOf Cp.length dMap u).card := by
      rw [← Finset.card_biUnion (hvarClauses_disj u)]
      exact Finset.card_le_card hbi_sub
    have h2_le : 2 * (fiberOf Cp.length f u).card ≤ (fiberOf Cp.length f u).sum (fun v => (varClausesCp Cp v.val).card) := by
      calc 2 * (fiberOf Cp.length f u).card
          = (fiberOf Cp.length f u).sum (fun _ => 2) := by simp [Nat.mul_comm]
        _ ≤ (fiberOf Cp.length f u).sum (fun v => (varClausesCp Cp v.val).card) :=
            Finset.sum_le_sum fun v _ => hvarClauses_ge2 v.val v.isLt
    omega
  have hoccLen_le_occCp : ∀ u, occLen u ≤ (occCpOf Cp.length dMap u).card := by
    intro u
    rw [← occFinOf_card u]
    have hsub : occFinOf u ⊆ (occCpOf Cp.length dMap u).image dFin := by
      intro d hd
      simp only [occFinOf, Finset.mem_filter, Finset.mem_univ, true_and] at hd
      obtain ⟨c, hc, hcd⟩ := hdMap_surj d.val d.isLt
      rw [Finset.mem_image]
      refine ⟨⟨c, hc⟩, ?_, Fin.ext hcd⟩
      simp only [occCpOf, Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [hcd]
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  let eu : ℕ → ℕ := fun u => (occCpOf Cp.length dMap u).card - occLen u
  have hsum_occCp : (Finset.univ : Finset (Fin 29)).sum (fun u => (occCpOf Cp.length dMap u.val).card) = 3 * Cp.length :=
    sum_occCpOf_eq Cp.length dMap hdMap_lt
  have hsum_eu : (Finset.univ : Finset (Fin 29)).sum (fun u => eu u.val) + 117 = 3 * Cp.length := by
    calc (Finset.univ : Finset (Fin 29)).sum (fun u => eu u.val) + 117
        = (Finset.univ : Finset (Fin 29)).sum (fun u => eu u.val) +
          (Finset.univ : Finset (Fin 29)).sum (fun u => occLen u.val) := by rw [sum_occLen_fin]
      _ = (Finset.univ : Finset (Fin 29)).sum (fun u => eu u.val + occLen u.val) := by
          rw [Finset.sum_add_distrib]
      _ = (Finset.univ : Finset (Fin 29)).sum (fun u => (occCpOf Cp.length dMap u.val).card) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          have hle := hoccLen_le_occCp u.val
          dsimp only [eu]
          omega
      _ = 3 * Cp.length := hsum_occCp
  have hfiber_lin : ∀ u : Fin 29, 2 * (fiberOf Cp.length f u.val).card ≤ baseBound u.val + 3 * eu u.val := by
    intro u
    have hdeg := hdeg_bound u.val
    have hle_occ := hoccLen_le_occCp u.val
    have hdeg' : 2 * (fiberOf Cp.length f u.val).card ≤ occLen u.val + eu u.val := by
      dsimp only [eu] at *
      omega
    have hbase_even : baseBound u.val = 2 ∨ baseBound u.val = 4 := by
      unfold baseBound
      split_ifs <;> simp
    rcases non_split_deg u.val u.isLt with ⟨ws, hmem⟩ | hns
    · have hsp := fiber_special_aux Cp f dMap hbad hdMap_lt hdMap_eq hdMap_surj hCp_clen
        hCp_var_map hvarClauses_ge2 hvarClauses_disj hvarClauses_sub_occCp hoccLen_le_occCp h39_le u.val ws hmem
      have hle6 := occ_len_le6 u.val u.isLt
      dsimp only [eu] at *
      rcases hbase_even with hb | hb <;> omega
    · rcases hbase_even with hb | hb <;> omega
  have hm_eq_sum : Cp.length = (Finset.univ : Finset (Fin 29)).sum (fun u => (fiberOf Cp.length f u.val).card) := by
    have hcard := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin Cp.length)))
      (t := (Finset.univ : Finset (Fin 29)))
      (f := fun v : Fin Cp.length => (⟨f v.val / 2, hf_lt v.val v.isLt⟩ : Fin 29))
      (fun v _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    refine hcard.trans (Finset.sum_congr rfl fun u _ => ?_)
    congr 1
  have h2m_le : 2 * Cp.length ≤ 62 + 3 * (Finset.univ : Finset (Fin 29)).sum (fun u => eu u.val) := by
    calc 2 * Cp.length
        = 2 * (Finset.univ : Finset (Fin 29)).sum (fun u => (fiberOf Cp.length f u.val).card) :=
          congrArg (2 * ·) hm_eq_sum
      _ = (Finset.univ : Finset (Fin 29)).sum (fun u => 2 * (fiberOf Cp.length f u.val).card) := by rw [Finset.mul_sum]
      _ ≤ (Finset.univ : Finset (Fin 29)).sum (fun u => baseBound u.val + 3 * eu u.val) :=
          Finset.sum_le_sum fun u _ => hfiber_lin u
      _ = (Finset.univ : Finset (Fin 29)).sum (fun u => baseBound u.val) +
          3 * (Finset.univ : Finset (Fin 29)).sum (fun u => eu u.val) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 62 + 3 * (Finset.univ : Finset (Fin 29)).sum (fun u => eu u.val) := by
          rw [sum_baseBound_fin]
  omega

end PEqualNP.Outside.L_lib_25873

theorem PEqualNP.Outside.L_lib_25873 : ¬ (
  ∀ (Cl : List (List ℕ)),
    Cl = [[0, 3, 4], [6, 9, 11], [13, 14, 6], [17, 19, 20], [2, 23, 13], [25, 27, 29], [30, 32, 17], [11, 35, 37], [38, 3, 40], [29, 41, 17], [25, 15, 42], [14, 20, 45], [27, 47, 28], [38, 2, 31], [9, 13, 28], [34, 26, 48], [30, 27, 51], [23, 6, 25], [53, 36, 51], [55, 29, 20], [56, 21, 1], [11, 21, 49], [12, 50, 44], [16, 57, 25], [25, 5, 51], [32, 39, 19], [34, 38, 56], [8, 2, 1], [30, 19, 29], [40, 13, 15], [38, 50, 46], [43, 3, 54], [53, 11, 36], [27, 42, 31], [41, 16, 57], [26, 20, 35], [38, 24, 52], [55, 48, 13], [37, 31, 41]] →
    let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
      ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
        (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
    let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
    let minl : List (List ℕ) → Prop := fun F =>
      ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
    let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
    let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
      ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
    let sq : List (List ℕ) → Prop := fun F =>
      (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
      (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
    let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
    ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 41
  ) := by
  intro h
  obtain ⟨Cp, f, ⟨⟨_, hsq2⟩, hbad, hminl, honto⟩, hlen⟩ := h PEqualNP.Outside.L_lib_25873.cl0 rfl
  exact PEqualNP.Outside.L_lib_25873.main_refute Cp f hsq2 hbad hminl honto hlen
