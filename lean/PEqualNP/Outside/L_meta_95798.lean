import Mathlib
import PEqualNP.Defs.ComparatorBank

namespace PEqualNP.Outside.L_meta_95798

open PEqualNP.ComparatorBank

def sample {n : Nat} (d : Bool) (s : Finset (Fin n)) (i : Fin n) : Fin n → Bool :=
  fun x => (decide (x ∈ insert i s)) != d

def sep {n : Nat} (N : Network n) (d : Bool) (s : Finset (Fin n))
    (i j k : Fin n) : Prop :=
  ∃ f ∈ bank N, f (sample d s i) = d ∧ f (sample d s j) = !d ∧ f (sample d s k) = !d

theorem sep_symm {n : Nat} {N : Network n} {d : Bool} {s : Finset (Fin n)}
    {i j k : Fin n} (h : sep N d s i j k) : sep N d s i k j := by
  rcases h with ⟨f, hf, hi, hj, hk⟩
  exact ⟨f, hf, hi, hk, hj⟩

private def bankBaseline {n : Nat} (d : Bool) (s : Finset (Fin n)) : Fin n → Bool :=
  fun x => (decide (x ∈ s)) != d

-- A marked run differs from the baseline on exactly one lane, and always in the same direction.
private def bankFlip {n : Nat} (d : Bool) (v w : Fin n → Bool) (p : Fin n) : Prop :=
  v p = d ∧ w p = !d ∧ ∀ l, l ≠ p → w l = v l

private theorem bankFlip_sample {n : Nat} {d : Bool} {s : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ s) : bankFlip d (bankBaseline d s) (sample d s i) i := by
  refine ⟨?_, ?_, ?_⟩
  · simp [bankBaseline, hi]
  · simp [sample]
  · intro l hl
    simp [sample, bankBaseline, Finset.mem_insert, hl]

private theorem bankFlip_applyComp {n : Nat} {d : Bool} {v w : Fin n → Bool} {p : Fin n}
    (c : Fin n × Fin n) (h : bankFlip d v w p) :
    ∃ q, bankFlip d (applyComp v c) (applyComp w c) q := by
  obtain ⟨a, b⟩ := c
  by_cases hab : a = b
  · subst b
    have hdiag (u : Fin n → Bool) : applyComp u (a, a) = u := by
      funext l
      by_cases hl : l = a
      · subst l
        cases hu : u a <;> simp [applyComp, hu]
      · simp [applyComp, hl]
    exact ⟨p, by simpa only [hdiag] using h⟩
  · obtain ⟨hv, hw, hrest⟩ := h
    by_cases hpa : p = a
    · subst p
      have hwb := hrest b (Ne.symm hab)
      cases hvb : v b with
      | false =>
        refine ⟨b, ?_, ?_, ?_⟩
        · simp [applyComp, Ne.symm hab, hv, hvb]
        · simp [applyComp, Ne.symm hab, hw, hwb, hvb]
        · intro l hl
          by_cases hla : l = a
          · simp [applyComp, hla, hwb, hvb]
          · simpa [applyComp, hla, hl] using hrest l hla
      | true =>
        refine ⟨a, ?_, ?_, ?_⟩
        · simp [applyComp, hv, hvb]
        · simp [applyComp, hw, hwb, hvb]
        · intro l hl
          by_cases hlb : l = b
          · simp [applyComp, hlb, Ne.symm hab, hwb, hvb]
          · simpa [applyComp, hl, hlb] using hrest l hl
    · by_cases hpb : p = b
      · subst p
        have hwa := hrest a hab
        cases hva : v a with
        | false =>
          refine ⟨b, ?_, ?_, ?_⟩
          · simp [applyComp, Ne.symm hab, hv, hva]
          · simp [applyComp, Ne.symm hab, hw, hwa, hva]
          · intro l hl
            by_cases hla : l = a
            · simp [applyComp, hla, hwa, hva]
            · simpa [applyComp, hla, hl] using hrest l hl
        | true =>
          refine ⟨a, ?_, ?_, ?_⟩
          · simp [applyComp, hv, hva]
          · simp [applyComp, hw, hwa, hva]
          · intro l hl
            by_cases hlb : l = b
            · simp [applyComp, hlb, Ne.symm hab, hwa, hva]
            · simpa [applyComp, hl, hlb] using hrest l hlb
      · refine ⟨p, ?_, ?_, ?_⟩
        · simpa [applyComp, hpa, hpb] using hv
        · simpa [applyComp, hpa, hpb] using hw
        · intro l hl
          simp [applyComp, hrest a (Ne.symm hpa), hrest b (Ne.symm hpb), hrest l hl]

private theorem bankFlip_run {n : Nat} {d : Bool} {v w : Fin n → Bool} {p : Fin n}
    (N : Network n) (h : bankFlip d v w p) : ∃ q, bankFlip d (run N v) (run N w) q := by
  induction N generalizing v w p with
  | nil => exact ⟨p, h⟩
  | cons c N ih =>
    obtain ⟨q, hq⟩ := bankFlip_applyComp c h
    exact ih (v := applyComp v c) (w := applyComp w c) (p := q) hq

private theorem bank_run_succ {n : Nat} (N : Network n) (t : Fin N.length) (x : Fin n → Bool) :
    run (N.take (t.val + 1)) x = applyComp (run (N.take t.val) x) N[t.val] := by
  simp only [List.take_succ_eq_append_getElem t.isLt, run, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

-- Each bank entry is a lane at some time, even the OR of a diagonal comparator.
private theorem bank_mem_has_state {n : Nat} {N : Network n} {f : (Fin n → Bool) → Bool}
    (hf : f ∈ bank N) : ∃ (t : Nat) (l : Fin n), ∀ x, f x = run (N.take t) x l := by
  rw [bank, List.mem_append] at hf
  rcases hf with hraw | hout
  · obtain ⟨l, _, rfl⟩ := List.mem_map.mp hraw
    exact ⟨0, l, fun _ => rfl⟩
  · obtain ⟨t, _, hft⟩ := List.mem_flatMap.mp hout
    simp only [compOut, List.mem_cons, List.not_mem_nil, or_false] at hft
    rcases hft with rfl | rfl
    · refine ⟨t.val + 1, N[t].1, fun x => ?_⟩
      rw [bank_run_succ N t x]
      simp [applyComp]
    · refine ⟨t.val + 1, N[t].2, fun x => ?_⟩
      rw [bank_run_succ N t x]
      let q := N[t.val]
      let v := run (N.take t.val) x
      change (v q.1 || v q.2) = applyComp v q q.2
      by_cases h : q.2 = q.1 <;> simp [applyComp, h]

-- If a lane distinguishes one mark from two other marks, those two full runs have coalesced.
private theorem bank_run_coalesce {n : Nat} (N : Network n) {d : Bool} {s : Finset (Fin n)}
    {i j k l : Fin n} (hi : i ∉ s) (hj : j ∉ s) (hk : k ∉ s)
    (hwi : run N (sample d s i) l = d)
    (hwj : run N (sample d s j) l = !d)
    (hwk : run N (sample d s k) l = !d) :
    run N (sample d s j) = run N (sample d s k) := by
  obtain ⟨pi, hvi, _, hresti⟩ := bankFlip_run N (bankFlip_sample (d := d) hi)
  obtain ⟨pj, _, _, hrestj⟩ := bankFlip_run N (bankFlip_sample (d := d) hj)
  obtain ⟨pk, _, _, hrestk⟩ := bankFlip_run N (bankFlip_sample (d := d) hk)
  have hb : run N (bankBaseline d s) l = d := by
    by_cases h : l = pi
    · simpa only [h] using hvi
    · exact (hresti l h).symm.trans hwi
  have hpj : l = pj := by
    by_contra h
    exact (Bool.not_eq_self d).mp (hwj.symm.trans ((hrestj l h).trans hb))
  have hpk : l = pk := by
    by_contra h
    exact (Bool.not_eq_self d).mp (hwk.symm.trans ((hrestk l h).trans hb))
  subst pj
  subst pk
  funext a
  by_cases h : a = l
  · simpa only [h] using hwj.trans hwk.symm
  · exact (hrestj a h).trans (hrestk a h).symm

private theorem bank_run_later {n : Nat} {N : Network n} {x y : Fin n → Bool} {t u : Nat}
    (htu : t ≤ u) (heq : run (N.take t) x = run (N.take t) y) :
    run (N.take u) x = run (N.take u) y := by
  have hp := List.take_append_drop t (N.take u)
  rw [List.take_take, Nat.min_eq_left htu] at hp
  have hrun (z : Fin n → Bool) :
      run (N.take u) z = run ((N.take u).drop t) (run (N.take t) z) := by
    simpa only [run, List.foldl_append] using congrArg (fun M => run M z) hp.symm
  rw [hrun x, hrun y, heq]

theorem sep_exclusive {n : Nat} {N : Network n} {d : Bool} {s : Finset (Fin n)}
    {i j k : Fin n} (hi : i ∉ s) (hj : j ∉ s) (hk : k ∉ s)
    (h₁ : sep N d s i j k) : ¬ sep N d s j i k := by
  intro h₂
  obtain ⟨f, hf, hfi, hfj, hfk⟩ := h₁
  obtain ⟨g, hg, hgj, hgi, hgk⟩ := h₂
  obtain ⟨t, a, ha⟩ := bank_mem_has_state hf
  obtain ⟨u, b, hb⟩ := bank_mem_has_state hg
  rw [ha] at hfi hfj hfk
  rw [hb] at hgj hgi hgk
  rcases le_total t u with htu | hut
  · have hmerge := bank_run_coalesce (N.take t) hi hj hk hfi hfj hfk
    have hv := congrFun (bank_run_later (N := N) htu hmerge) b
    rw [hgj, hgk] at hv
    exact (Bool.eq_not_self d).mp hv
  · have hmerge := bank_run_coalesce (N.take u) hj hi hk hgj hgi hgk
    have hv := congrFun (bank_run_later (N := N) hut hmerge) a
    rw [hfi, hfk] at hv
    exact (Bool.eq_not_self d).mp hv

private lemma wireFold_length (gs : List Gate) (xs : List Bool) :
    (gs.foldl (fun vs g => vs ++ [gateVal vs g]) xs).length = xs.length + gs.length := by
  induction gs generalizing xs with
  | nil => simp
  | cons g gs ih => simp [List.foldl_cons, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private lemma wire_length {n : ℕ} (B : List ((Fin n → Bool) → Bool)) (gs : List Gate)
    (x : Fin n → Bool) : (wireVals B gs x).length = B.length + gs.length := by
  simp [wireVals, wireFold_length]

private lemma wireFold_getD (gs : List Gate) (xs : List Bool) (v : ℕ) (hv : v < xs.length) :
    (gs.foldl (fun vs g => vs ++ [gateVal vs g]) xs).getD v false = xs.getD v false := by
  induction gs generalizing xs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih, List.getD_append _ _ _ _ hv]
    simp; omega

private lemma wire_append {n : ℕ} (B : List ((Fin n → Bool) → Bool)) (gs hs : List Gate)
    (x : Fin n → Bool) (v : ℕ) (hv : v < B.length + gs.length) :
    evalWire B (gs ++ hs) x v = evalWire B gs x v := by
  unfold evalWire wireVals
  rw [List.foldl_append, wireFold_getD]
  simpa [wireFold_length] using hv

private lemma wire_base {n : ℕ} (B : List ((Fin n → Bool) → Bool)) (gs : List Gate)
    (x : Fin n → Bool) (v : ℕ) (hv : v < B.length) :
    evalWire B gs x v = B[v] x := by
  unfold evalWire wireVals
  rw [wireFold_getD]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, hv]
  · simpa using hv

private lemma wire_step {n : ℕ} (B : List ((Fin n → Bool) → Bool)) (gs : List Gate)
    (wf : WellFormed B gs) (x : Fin n → Bool) (r : ℕ) (hr : r < gs.length) :
    evalWire B gs x (B.length + r) =
      match gs[r].op with
      | .and => evalWire B gs x gs[r].a && evalWire B gs x gs[r].b
      | .or => evalWire B gs x gs[r].a || evalWire B gs x gs[r].b
      | .not => !(evalWire B gs x gs[r].a) := by
  have he : gs.take (r + 1) = gs.take r ++ [gs[r]] := List.take_succ_eq_append_getElem hr
  have hp : (gs.take r).length = r := by simp [Nat.min_eq_left (by omega : r ≤ gs.length)]
  have hq : (gs.take (r + 1)).length = r + 1 := by simp [Nat.min_eq_left (by omega : r+1 ≤ gs.length)]
  have hpre (v : ℕ) (hv : v < B.length + r) :
      evalWire B gs x v = evalWire B (gs.take r) x v := by
    conv_lhs => rw [← List.take_append_drop r gs]
    exact wire_append B _ _ x v (by simpa [hp] using hv)
  have hval : evalWire B gs x (B.length + r) =
      evalWire B (gs.take (r+1)) x (B.length+r) := by
    conv_lhs => rw [← List.take_append_drop (r+1) gs]
    exact wire_append B _ _ x _ (by rw [hq]; omega)
  have ha := (wf ⟨r, hr⟩).1
  have hb := (wf ⟨r, hr⟩).2
  change gs[r].a < B.length + r at ha
  change gs[r].b < B.length + r at hb
  rw [hval, he, hpre _ ha, hpre _ hb]
  change (wireVals B (gs.take r ++ [gs[r]]) x).getD (B.length+r) false = _
  have hlen : (wireVals B (gs.take r) x).length = B.length+r := by rw [wire_length, hp]
  rw [← hlen]
  have hv : wireVals B (gs.take r ++ [gs[r]]) x =
      (wireVals B (gs.take r) x) ++ [gateVal (wireVals B (gs.take r) x) gs[r]] := by
    simp only [wireVals, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [hv]
  rw [List.getD_append_right _ _ _ _ le_rfl]
  cases hop : gs[r].op <;> simp [gateVal, evalWire, hop]

private def branchOp (d : Bool) : Op := if d then .and else .or

private def gateIndex {n : ℕ} (B : List ((Fin n → Bool) → Bool)) (gs : List Gate) (v : ℕ) : Gate :=
  gs.getD (v - B.length) ⟨.not, 0, 0⟩

private lemma gateIndex_eq {n : ℕ} (B : List ((Fin n → Bool) → Bool)) (gs : List Gate)
    (v : ℕ) (hv : v - B.length < gs.length) : gateIndex B gs v = gs[v - B.length] := by
  simp [gateIndex, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, hv]

private def carries {n : ℕ} (B : List ((Fin n → Bool) → Bool)) (gs : List Gate)
    (d : Bool) (x y : Fin n → Bool) (w : ℕ) : Prop :=
  evalWire B gs x w = d ∧ evalWire B gs y w = !d

private def charge {n : ℕ} (B : List ((Fin n → Bool) → Bool)) (gs : List Gate)
    (d : Bool) (x y : Fin n → Bool) (w : ℕ) : Prop :=
  B.length ≤ w ∧ (gateIndex B gs w).op = branchOp d ∧ carries B gs d x y w

private noncomputable def tally {n : ℕ} (B : List ((Fin n → Bool) → Bool)) (gs : List Gate)
    (d : Bool) (x y : Fin n → Bool) (w : ℕ) : ℚ := by
  classical
  exact ∑ v ∈ Finset.range w, if charge B gs d x y v then 1 else 0

private lemma tally_nonneg {n : ℕ} (B : List ((Fin n → Bool) → Bool)) (gs : List Gate)
    (d : Bool) (x y : Fin n → Bool) (w : ℕ) : 0 ≤ tally B gs d x y w := by
  classical
  exact Finset.sum_nonneg fun v _ => by split <;> norm_num

private lemma tally_mono {n : ℕ} (B : List ((Fin n → Bool) → Bool)) (gs : List Gate)
    (d : Bool) (x y : Fin n → Bool) {u w : ℕ} (h : u ≤ w) :
    tally B gs d x y u ≤ tally B gs d x y w := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
  intro v _ _
  split <;> norm_num

private lemma tally_succ {n : ℕ} (B : List ((Fin n → Bool) → Bool)) (gs : List Gate)
    (d : Bool) (x y : Fin n → Bool) (w : ℕ) (h : charge B gs d x y w) :
    tally B gs d x y (w + 1) = tally B gs d x y w + 1 := by
  classical
  simp only [tally, Finset.sum_range_succ, if_pos h]

private noncomputable def badWeight {α : Type*} (R : α → α → Prop) (j k : α) : ℚ := by
  classical
  exact if j ≠ k ∧ ¬ R j k then 1 else 0

private noncomputable def mass {α : Type*} (R : α → α → Prop) (J : Finset α) : ℚ :=
  ∑ j ∈ J, ∑ k ∈ J, badWeight R j k

private lemma mass_cross {α : Type*} (R : α → α → Prop) (A C : Finset α) :
    (∑ j ∈ A, ∑ k ∈ C, badWeight R j k) ≤ (A.card : ℚ) * C.card := by
  classical
  calc
    _ ≤ ∑ j ∈ A, ∑ k ∈ C, (1 : ℚ) := by
      exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => by
        unfold badWeight
        split <;> norm_num
    _ = _ := by simp [nsmul_eq_mul]

private lemma mass_split {α : Type*} (R : α → α → Prop) (J : Finset α) (p : α → Prop)
    [DecidablePred p] :
    mass R J ≤ mass R (J.filter p) + mass R (J.filter fun a => ¬ p a) +
      2 * ((J.filter p).card : ℚ) * (J.filter fun a => ¬ p a).card := by
  classical
  let A := J.filter p
  let C := J.filter fun a => ¬ p a
  have he : mass R J = mass R A + (∑ j ∈ A, ∑ k ∈ C, badWeight R j k) +
      ((∑ j ∈ C, ∑ k ∈ A, badWeight R j k) + mass R C) := by
    unfold mass
    rw [← Finset.sum_filter_add_sum_filter_not J p]
    change (∑ j ∈ A, ∑ k ∈ J, badWeight R j k) +
      (∑ j ∈ C, ∑ k ∈ J, badWeight R j k) = _
    simp_rw [← Finset.sum_filter_add_sum_filter_not J p (fun k => badWeight R _ k),
      Finset.sum_add_distrib]
    rfl
  rw [he]
  have h₁ := mass_cross R A C
  have h₂ := mass_cross R C A
  rw [mul_comm] at h₂
  change _ ≤ mass R A + mass R C + 2 * (A.card : ℚ) * C.card
  linarith

private lemma mass_combine {α : Type*} (R : α → α → Prop) (J : Finset α) (p : α → Prop)
    [DecidablePred p] (f g h : α → ℚ)
    (hg : ∀ j ∈ J.filter p, 0 ≤ g j ∧ g j + 1 ≤ f j)
    (hh : ∀ j ∈ J.filter (fun j => ¬ p j), 0 ≤ h j ∧ h j + 1 ≤ f j)
    (h₁ : 2 * mass R (J.filter p) ≤ ((J.filter p).card : ℚ) * ∑ j ∈ J.filter p, g j)
    (h₂ : 2 * mass R (J.filter fun j => ¬ p j) ≤
      ((J.filter fun j => ¬ p j).card : ℚ) * ∑ j ∈ J.filter (fun j => ¬ p j), h j) :
    2 * mass R J ≤ (J.card : ℚ) * ∑ j ∈ J, f j := by
  let A := J.filter p
  let C := J.filter fun a => ¬ p a
  have hc : (A.card : ℚ) + C.card = J.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := J) p
  have hnon₁ : 0 ≤ ∑ j ∈ A, g j := Finset.sum_nonneg fun j hj => (hg j hj).1
  have hnon₂ : 0 ≤ ∑ j ∈ C, h j := Finset.sum_nonneg fun j hj => (hh j hj).1
  have hA : (A.card : ℚ) ≤ J.card := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset p J)
  have hC : (C.card : ℚ) ≤ J.card := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset (fun j => ¬ p j) J)
  have hsum₁ : (∑ j ∈ A, g j) + A.card ≤ ∑ j ∈ A, f j := by
    simpa [Finset.sum_add_distrib, nsmul_eq_mul] using Finset.sum_le_sum (fun j hj => (hg j hj).2)
  have hsum₂ : (∑ j ∈ C, h j) + C.card ≤ ∑ j ∈ C, f j := by
    simpa [Finset.sum_add_distrib, nsmul_eq_mul] using Finset.sum_le_sum (fun j hj => (hh j hj).2)
  have hsplit : 2 * mass R J ≤ 2 * mass R A + 2 * mass R C + 4 * (A.card : ℚ) * C.card := by
    have := mass_split R J p
    change mass R J ≤ mass R A + mass R C + 2 * (A.card : ℚ) * C.card at this
    linarith
  have hsquare : 4 * (A.card : ℚ) * C.card ≤ (J.card : ℚ) * J.card := by
    rw [← hc]
    nlinarith [sq_nonneg ((A.card : ℚ) - C.card)]
  have hsum : (∑ j ∈ A, g j) + (∑ j ∈ C, h j) + J.card ≤ ∑ j ∈ J, f j := by
    rw [← Finset.sum_filter_add_sum_filter_not J p f]
    change _ ≤ (∑ j ∈ A, f j) + ∑ j ∈ C, f j
    linarith
  calc
    _ ≤ (J.card : ℚ) * ∑ j ∈ A, g j + (J.card : ℚ) * ∑ j ∈ C, h j + (J.card : ℚ) * J.card := by
      have H₁ := mul_le_mul_of_nonneg_right hA hnon₁
      have H₂ := mul_le_mul_of_nonneg_right hC hnon₂
      change 2 * mass R A ≤ (A.card : ℚ) * ∑ j ∈ A, g j at h₁
      change 2 * mass R C ≤ (C.card : ℚ) * ∑ j ∈ C, h j at h₂
      linarith
    _ = (J.card : ℚ) * ((∑ j ∈ A, g j) + (∑ j ∈ C, h j) + J.card) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

private lemma circuit_descent {n : ℕ} {α : Type*} (B : List ((Fin n → Bool) → Bool))
    (gs : List Gate) (wf : WellFormed B gs) (pos : Positive gs) (d : Bool)
    (x : Fin n → Bool) (y : α → Fin n → Bool) (R : α → α → Prop)
    (base : ∀ f ∈ B, ∀ j k, f x = d → f (y j) = !d → f (y k) = !d → R j k)
    (w : ℕ) (hw : w < B.length + gs.length) (J : Finset α)
    (hc : ∀ j ∈ J, carries B gs d x (y j) w) :
    2 * mass R J ≤ (J.card : ℚ) * ∑ j ∈ J, tally B gs d x (y j) (w+1) := by
  classical
  induction w using Nat.strong_induction_on generalizing J with
  | ind w ih =>
    by_cases hb : w < B.length
    · have hz : mass R J = 0 := by
        unfold mass
        apply Finset.sum_eq_zero
        intro j hj
        apply Finset.sum_eq_zero
        intro k hk
        have hjc := hc j hj
        have hkc := hc k hk
        unfold carries at hjc hkc
        rw [wire_base B gs x w hb, wire_base B gs (y j) w hb] at hjc
        rw [wire_base B gs (y k) w hb] at hkc
        have H := base B[w] (List.getElem_mem hb) j k hjc.1 hjc.2 hkc.2
        simp [badWeight, H]
      rw [hz, mul_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => tally_nonneg B gs d x (y j) _)
    have hbw : B.length ≤ w := Nat.le_of_not_gt hb
    let r := w - B.length
    have hr : r < gs.length := by omega
    have hwr : B.length + r = w := by omega
    let g := gs[r]
    have ha : g.a < w := by simpa [g, hwr] using (wf ⟨r, hr⟩).1
    have hb' : g.b < w := by simpa [g, hwr] using (wf ⟨r, hr⟩).2
    have hpos : g.op ≠ .not := pos g (List.getElem_mem hr)
    have hgidx : gateIndex B gs w = g := gateIndex_eq B gs w hr
    have hstep (z : Fin n → Bool) : evalWire B gs z w =
        match g.op with
        | .and => evalWire B gs z g.a && evalWire B gs z g.b
        | .or => evalWire B gs z g.a || evalWire B gs z g.b
        | .not => !(evalWire B gs z g.a) := by
      simpa only [g, hwr] using wire_step B gs wf z r hr
    by_cases hsplit : g.op = branchOp d
    · have hparts (j : α) (hj : j ∈ J) :
          evalWire B gs x g.a = d ∧ evalWire B gs x g.b = d ∧
            (evalWire B gs (y j) g.a = !d ∨ evalWire B gs (y j) g.b = !d) := by
        have H := hc j hj
        unfold carries at H
        rw [hstep x, hstep (y j), hsplit] at H
        cases d <;> cases hya : evalWire B gs (y j) g.a <;>
          cases hyb : evalWire B gs (y j) g.b <;> simp_all [branchOp, and_assoc]
      let p := fun j => evalWire B gs (y j) g.a = !d
      have H₁ (j : α) (hj : j ∈ J.filter p) : carries B gs d x (y j) g.a := by
        obtain ⟨hj, hp⟩ := Finset.mem_filter.mp hj
        exact ⟨(hparts j hj).1, hp⟩
      have H₂ (j : α) (hj : j ∈ J.filter (fun j => ¬ p j)) : carries B gs d x (y j) g.b := by
        obtain ⟨hj, hp⟩ := Finset.mem_filter.mp hj
        exact ⟨(hparts j hj).2.1, (hparts j hj).2.2.resolve_left hp⟩
      apply mass_combine R J p _ (fun j => tally B gs d x (y j) (g.a+1))
        (fun j => tally B gs d x (y j) (g.b+1)) _ _ (ih g.a ha (ha.trans hw) _ H₁)
        (ih g.b hb' (hb'.trans hw) _ H₂)
      · intro j hj
        refine ⟨tally_nonneg B gs d x (y j) _, ?_⟩
        rw [tally_succ B gs d x (y j) w ⟨hbw, hgidx ▸ hsplit, hc j (Finset.mem_filter.mp hj).1⟩]
        exact add_le_add (tally_mono B gs d x (y j) (by omega : g.a+1 ≤ w)) le_rfl
      · intro j hj
        refine ⟨tally_nonneg B gs d x (y j) _, ?_⟩
        rw [tally_succ B gs d x (y j) w ⟨hbw, hgidx ▸ hsplit, hc j (Finset.mem_filter.mp hj).1⟩]
        exact add_le_add (tally_mono B gs d x (y j) (by omega : g.b+1 ≤ w)) le_rfl
    · have hparts (j : α) (hj : j ∈ J) :
          (evalWire B gs x g.a = d ∨ evalWire B gs x g.b = d) ∧
            evalWire B gs (y j) g.a = !d ∧ evalWire B gs (y j) g.b = !d := by
        have H := hc j hj
        unfold carries at H
        rw [hstep x, hstep (y j)] at H
        cases d <;> cases hgo : g.op <;>
          cases hxa : evalWire B gs x g.a <;> cases hxb : evalWire B gs x g.b <;>
          simp_all [branchOp]
      by_cases hJ : J.Nonempty
      · obtain ⟨j₀, hj₀⟩ := hJ
        obtain H | H := (hparts j₀ hj₀).1
        · refine (ih g.a ha (ha.trans hw) J (fun j hj => ⟨H, (hparts j hj).2.1⟩)).trans ?_
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => tally_mono B gs d x (y j) (by omega)) (by positivity)
        · refine (ih g.b hb' (hb'.trans hw) J (fun j hj => ⟨H, (hparts j hj).2.2⟩)).trans ?_
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => tally_mono B gs d x (y j) (by omega)) (by positivity)
      · simp [Finset.not_nonempty_iff_eq_empty.mp hJ, mass]

private lemma tally_bound {n : ℕ} {α : Type*} (B : List ((Fin n → Bool) → Bool))
    (gs : List Gate) (wf : WellFormed B gs) (pos : Positive gs) (d : Bool)
    (x : Fin n → Bool) (y : α → Fin n → Bool) (R : α → α → Prop)
    (base : ∀ f ∈ B, ∀ j k, f x = d → f (y j) = !d → f (y k) = !d → R j k)
    (J : Finset α) (out : ℕ) (hout : out < B.length + gs.length)
    (hcarry : ∀ j ∈ J, carries B gs d x (y j) out) :
    2 * mass R J ≤ (J.card : ℚ) * ∑ j ∈ J, tally B gs d x (y j) (B.length + gs.length) := by
  exact (circuit_descent B gs wf pos d x y R base out hout J hcarry).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => tally_mono B gs d x (y j) (by omega)) (by positivity))



open scoped BigOperators

private theorem rankAverage_map_swap {n : ℕ} (u : Finset (Fin n))
    (x y : Fin n) (hx : x ∉ u) (hy : y ∉ u) (p : Equiv.Perm (Fin n)) :
    u.map ((Equiv.swap x y).trans p).toEmbedding = u.map p.toEmbedding := by
  have hfix (z : Fin n) (hz : z ∈ u) : Equiv.swap x y z = z :=
    Equiv.swap_apply_of_ne_of_ne (fun h => hx (h ▸ hz)) (fun h => hy (h ▸ hz))
  ext z
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
  constructor <;> rintro ⟨w, hw, he⟩ <;> exact ⟨w, hw, by simpa only [hfix w hw] using he⟩

private theorem rankAverage_sum_swap {n : ℕ} (u : Finset (Fin n))
    (x y : Fin n) (hx : x ∉ u) (hy : y ∉ u)
    (F : Finset (Fin n) → Equiv.Perm (Fin n) → ℚ) :
    (∑ p : Equiv.Perm (Fin n), F (u.map p.toEmbedding) ((Equiv.swap x y).trans p)) =
      ∑ p : Equiv.Perm (Fin n), F (u.map p.toEmbedding) p := by
  let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    (Equiv.swap x y).equivCongr (Equiv.refl (Fin n))
  calc
    _ = ∑ p : Equiv.Perm (Fin n), F (u.map (e p).toEmbedding) (e p) := by
      apply Finset.sum_congr rfl
      intro p _
      have he : e p = (Equiv.swap x y).trans p := by simp [e]
      rw [he, rankAverage_map_swap u x y hx hy p]
    _ = _ := e.sum_comp (fun p => F (u.map p.toEmbedding) p)

open scoped Classical in
-- Average the local ordered-pair inequality over all relabellings of a fixed subset.
theorem rank_average {n : ℕ} (u : Finset (Fin n)) (a b : Fin n)
    (ha : a ∉ u) (hb : b ∉ u) (hab : a ≠ b)
    (cost : Finset (Fin n) → Fin n → Fin n → ℚ)
    (sep : Finset (Fin n) → Fin n → Fin n → Fin n → Prop)
    (hsym : ∀ s i j k, sep s i j k ↔ sep s i k j)
    (hexcl : ∀ s i j k, i ∉ s → j ∉ s → k ∉ s → i ≠ j → i ≠ k → j ≠ k →
      ¬ (sep s i j k ∧ sep s j i k))
    (hlocal : ∀ s i, i ∉ s → let J := (insert i s)ᶜ;
      (2 : ℚ) * (∑ j ∈ J, ∑ k ∈ J, if j ≠ k ∧ ¬ sep s i j k then (1 : ℚ) else 0) ≤
        (J.card : ℚ) * ∑ j ∈ J, cost s i j) :
    (4/3 : ℚ) * (1 - 1 / ((n - u.card - 1 : ℕ) : ℚ)) *
        (Fintype.card (Equiv.Perm (Fin n)) : ℚ) ≤
      ∑ p : Equiv.Perm (Fin n), cost (u.map p.toEmbedding) (p a) (p b) := by
  classical
  let J : Finset (Fin n) := (insert a u)ᶜ
  let m : ℚ := J.card
  let P := Equiv.Perm (Fin n)
  let N : ℚ := Fintype.card P
  let S (p : P) : Finset (Fin n) := u.map p.toEmbedding
  let C : ℚ := ∑ p : P, cost (S p) (p a) (p b)
  let bad (s : Finset (Fin n)) (i j k : Fin n) : ℚ :=
    if j ≠ k ∧ ¬ sep s i j k then 1 else 0
  let B (p : P) (i j k : Fin n) : ℚ := bad (S p) (p i) (p j) (p k)
  let D (j k : Fin n) : ℚ := ∑ p : P, B p a j k
  have hmem (j : Fin n) : j ∈ J ↔ j ≠ a ∧ j ∉ u := by
    simp only [J, Finset.mem_compl, Finset.mem_insert, not_or]
  have hm : 0 < m := by
    have hcard : 0 < J.card := Finset.card_pos.2 ⟨b, (hmem b).2 ⟨hab.symm, hb⟩⟩
    change (0 : ℚ) < (J.card : ℚ)
    exact_mod_cast hcard
  have hmapnot (p : P) (i : Fin n) (hi : i ∉ u) : p i ∉ S p := by
    intro h
    exact hi ((Finset.mem_map' p.toEmbedding).1 h)
  have hcost (j : Fin n) (hj : j ∈ J) :
      (∑ p : P, cost (S p) (p a) (p j)) = C := by
    obtain ⟨hja, hju⟩ := (hmem j).1 hj
    simpa only [Equiv.trans_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hja.symm hab, S, C] using
      rankAverage_sum_swap u j b hju hb (fun s p => cost s (p a) (p b))
  have hfixed (j k : Fin n) (hj : j ∈ J) (hk : k ∈ J) (hjk : j ≠ k) :
      (2 : ℚ) * N ≤ 3 * D j k := by
    obtain ⟨hja, hju⟩ := (hmem j).1 hj
    obtain ⟨hka, hku⟩ := (hmem k).1 hk
    have hswap₁ : (∑ p : P, B p j a k) = ∑ p : P, B p a j k := by
      simpa only [B, S, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hka hjk.symm] using
        rankAverage_sum_swap u a j ha hju (fun s p => bad s (p a) (p j) (p k))
    have hswap₂ : (∑ p : P, B p k j a) = ∑ p : P, B p a j k := by
      simpa only [B, S, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hja hjk] using
        rankAverage_sum_swap u a k ha hku (fun s p => bad s (p a) (p j) (p k))
    have hpoint (p : P) : (2 : ℚ) ≤ B p a j k + B p j a k + B p k j a := by
      have haj' : p a ≠ p j := fun h => hja (p.injective h).symm
      have hak' : p a ≠ p k := fun h => hka (p.injective h).symm
      have hjk' : p j ≠ p k := fun h => hjk (p.injective h)
      have hA := hmapnot p a ha
      have hJ := hmapnot p j hju
      have hK := hmapnot p k hku
      have hAJ := hexcl (S p) (p a) (p j) (p k) hA hJ hK haj' hak' hjk'
      have hAK := hexcl (S p) (p a) (p k) (p j) hA hK hJ hak' haj' hjk'.symm
      have hJK := hexcl (S p) (p j) (p k) (p a) hJ hK hA hjk' haj'.symm hak'.symm
      have hbad (i j k : Fin n) (hne : p j ≠ p k) :
          B p i j k = (if ¬ sep (S p) (p i) (p j) (p k) then 1 else 0) := by
        unfold B bad
        simp only [and_iff_right hne]
      rw [hbad a j k hjk', hbad j a k hak', hbad k j a haj'.symm]
      by_cases h₁ : sep (S p) (p a) (p j) (p k)
      · have h₂ : ¬ sep (S p) (p j) (p a) (p k) := fun h => hAJ ⟨h₁, h⟩
        have h₃ : ¬ sep (S p) (p k) (p j) (p a) := fun h =>
          hAK ⟨(hsym (S p) (p a) (p j) (p k)).1 h₁, (hsym (S p) (p k) (p j) (p a)).1 h⟩
        norm_num [h₁, h₂, h₃]
      · by_cases h₂ : sep (S p) (p j) (p a) (p k)
        · have h₃ : ¬ sep (S p) (p k) (p j) (p a) := fun h =>
            hJK ⟨(hsym (S p) (p j) (p a) (p k)).1 h₂, h⟩
          norm_num [h₁, h₂, h₃]
        · by_cases h₃ : sep (S p) (p k) (p j) (p a) <;> norm_num [h₁, h₂, h₃]
    calc
      (2 : ℚ) * N = ∑ _p : P, (2 : ℚ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_comm _ _
      _ ≤ ∑ p : P, (B p a j k + B p j a k + B p k j a) :=
        Finset.sum_le_sum (fun p _ => hpoint p)
      _ = 3 * D j k := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hswap₁, hswap₂]
        change D j k + D j k + D j k = 3 * D j k
        ring
  have hdiag (j : Fin n) : D j j = 0 := by simp [D, B, bad]
  have hoffdiag : (2 : ℚ) * m * (m - 1) * N ≤ 3 * ∑ j ∈ J, ∑ k ∈ J, D j k := by
    have hinner (j : Fin n) (hj : j ∈ J) :
        (2 : ℚ) * (m - 1) * N ≤ 3 * ∑ k ∈ J, D j k := by
      have hc : ((J.erase j).card : ℚ) = m - 1 := Finset.cast_card_erase_of_mem hj
      calc
        _ = ∑ _k ∈ J.erase j, (2 : ℚ) * N := by
          rw [Finset.sum_const, nsmul_eq_mul, hc]
          ring
        _ ≤ ∑ k ∈ J.erase j, 3 * D j k := by
          apply Finset.sum_le_sum
          intro k hk
          obtain ⟨hkj, hkJ⟩ := Finset.mem_erase.1 hk
          exact hfixed j k hj hkJ hkj.symm
        _ = _ := by rw [← Finset.mul_sum, Finset.sum_erase J (f := D j) (a := j) (hdiag j)]
    calc
      _ = ∑ _j ∈ J, (2 : ℚ) * (m - 1) * N := by
        rw [Finset.sum_const, nsmul_eq_mul]
        change (2 : ℚ) * m * (m - 1) * N = m * (2 * (m - 1) * N)
        ring
      _ ≤ ∑ j ∈ J, 3 * ∑ k ∈ J, D j k := Finset.sum_le_sum hinner
      _ = _ := (Finset.mul_sum ..).symm
  have hJmap (p : P) : J.map p.toEmbedding = (insert (p a) (S p))ᶜ := by
    ext x
    obtain ⟨y, rfl⟩ := p.surjective x
    change p.toEmbedding y ∈ J.map p.toEmbedding ↔ p y ∈ (insert (p a) (S p))ᶜ
    rw [Finset.mem_map']
    simp only [J, S, Finset.mem_compl, Finset.mem_insert, p.apply_eq_iff_eq, Finset.mem_map_equiv]
    rw [p.symm_apply_apply]
  have hlocal' (p : P) :
      (2 : ℚ) * (∑ j ∈ J, ∑ k ∈ J, B p a j k) ≤
        m * ∑ j ∈ J, cost (S p) (p a) (p j) := by
    have h := hlocal (S p) (p a) (hmapnot p a ha)
    let T : Finset (Fin n) := (insert (p a) (S p))ᶜ
    change (2 : ℚ) * (∑ j ∈ T, ∑ k ∈ T, bad (S p) (p a) j k) ≤
      (T.card : ℚ) * ∑ j ∈ T, cost (S p) (p a) j at h
    have hT : J.map p.toEmbedding = T := hJmap p
    rw [← hT, Finset.card_map] at h
    simpa only [Finset.sum_map, Equiv.coe_toEmbedding, B, m] using h
  have hDsum : (∑ p : P, ∑ j ∈ J, ∑ k ∈ J, B p a j k) = ∑ j ∈ J, ∑ k ∈ J, D j k :=
    (Finset.sum_comm_cycle (s := J) (t := J) (u := (Finset.univ : Finset P))
      (f := fun j k p => B p a j k)).symm
  have htotal : (2 : ℚ) * (∑ j ∈ J, ∑ k ∈ J, D j k) ≤ m * m * C := by
    calc
      _ = ∑ p : P, (2 : ℚ) * (∑ j ∈ J, ∑ k ∈ J, B p a j k) := by
        rw [← hDsum, Finset.mul_sum]
      _ ≤ ∑ p : P, m * ∑ j ∈ J, cost (S p) (p a) (p j) :=
        Finset.sum_le_sum (fun p _ => hlocal' p)
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm (s := (Finset.univ : Finset P)) (t := J)]
        have hc : (∑ j ∈ J, ∑ p : P, cost (S p) (p a) (p j)) = ∑ _j ∈ J, C :=
          Finset.sum_congr rfl hcost
        rw [hc, Finset.sum_const, nsmul_eq_mul]
        change m * (m * C) = m * m * C
        ring
  have hclear : (4 : ℚ) * m * (m - 1) * N ≤ 3 * m * m * C := by
    linear_combination 2 * hoffdiag + 3 * htotal
  have hmass : m * (1 - 1 / m) = m - 1 := by
    rw [mul_sub, mul_one, mul_div_cancel₀ 1 (ne_of_gt hm)]
  have hden : (0 : ℚ) < 3 * m * m := mul_pos (mul_pos (by norm_num) hm) hm
  have havg : (4/3 : ℚ) * (1 - 1 / m) * N ≤ C := by
    apply (mul_le_mul_iff_of_pos_right hden).1
    calc
      _ = (4 : ℚ) * m * (m * (1 - 1 / m)) * N := by ring
      _ = (4 : ℚ) * m * (m - 1) * N := by rw [hmass]
      _ ≤ 3 * m * m * C := hclear
      _ = _ := by ring
  have hcard : J.card = n - u.card - 1 := by
    rw [show J = (insert a u)ᶜ from rfl, Finset.card_compl,
      Finset.card_insert_of_notMem ha, Fintype.card_fin, Nat.sub_add_eq]
  simpa only [m, hcard, N, P, C, S] using havg

private lemma bool_and_mono {a b c d : Bool} (h₁ : a ≤ c) (h₂ : b ≤ d) :
    (a && b) ≤ (c && d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private lemma bool_or_mono {a b c d : Bool} (h₁ : a ≤ c) (h₂ : b ≤ d) :
    (a || b) ≤ (c || d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private lemma run_mono {n : ℕ} (N : Network n) : Monotone (run N) := by
  intro x y h
  induction N generalizing x y with
  | nil => exact h
  | cons c cs ih =>
    change run cs (applyComp x c) ≤ run cs (applyComp y c)
    apply ih
    intro k
    by_cases ha : k = c.1
    · simpa only [applyComp, if_pos ha] using bool_and_mono (h c.1) (h c.2)
    by_cases hb : k = c.2
    · simpa only [applyComp, if_neg ha, if_pos hb] using bool_or_mono (h c.1) (h c.2)
    · simpa only [applyComp, if_neg ha, if_neg hb] using h k

private lemma bank_mono {n : ℕ} (N : Network n) (f : (Fin n → Bool) → Bool) (hf : f ∈ bank N) :
    Monotone f := by
  obtain ⟨t, l, h⟩ := bank_mem_has_state hf
  intro x y hxy
  rw [h, h]
  exact run_mono (N.take t) hxy l

private lemma wire_mono {n : ℕ} (B : List ((Fin n → Bool) → Bool)) (gs : List Gate)
    (wf : WellFormed B gs) (pos : Positive gs) (hm : ∀ f ∈ B, Monotone f)
    (w : ℕ) (hw : w < B.length + gs.length) : Monotone (fun x => evalWire B gs x w) := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro x y hxy
    by_cases hbase : w < B.length
    · simpa only [wire_base B gs x w hbase, wire_base B gs y w hbase] using
        hm B[w] (List.getElem_mem hbase) hxy
    have h := Nat.le_of_not_gt hbase
    let k := w - B.length
    have hk : k < gs.length := by omega
    have hkw : B.length + k = w := by omega
    have ha : gs[k].a < w := by
      have hA := (wf ⟨k, hk⟩).1
      change gs[k].a < B.length + k at hA
      rwa [hkw] at hA
    have hb : gs[k].b < w := by
      have hB := (wf ⟨k, hk⟩).2
      change gs[k].b < B.length + k at hB
      rwa [hkw] at hB
    have hp := pos gs[k] (List.getElem_mem hk)
    have he (z : Fin n → Bool) := wire_step B gs wf z k hk
    simp only [hkw] at he
    simp only [he]
    cases hop : gs[k].op with
    | and => exact bool_and_mono (ih _ ha (ha.trans hw) hxy) (ih _ hb (hb.trans hw) hxy)
    | or => exact bool_or_mono (ih _ ha (ha.trans hw) hxy) (ih _ hb (hb.trans hw) hxy)
    | not => exact (hp hop).elim

private lemma del_set {n : ℕ} (s : Finset (Fin n)) (i : Fin n) (k : ℕ) :
    del i k (fun x => decide (x ∈ s)) = decide (k ≤ (s.erase i).card) := by
  unfold del
  congr 2
  let P : Fin n → Prop := fun x => x ≠ i ∧ x ∈ s
  have h₁ : (fun j => decide (j ≠ i) && decide (j ∈ s)) = fun j => decide (P j) := by
    funext j
    by_cases h₁ : j = i <;> by_cases h₂ : j ∈ s <;> simp [P, h₁, h₂]
  rw [h₁, ← List.Nodup.card_eq_countP (P := P) (List.nodup_finRange n)]
  congr 1
  ext j
  simp [P, List.mem_toFinset, List.mem_finRange]

private lemma sample_zero {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    sample false s i = fun x => decide (x ∈ insert i s) := by
  funext x
  by_cases h : x ∈ insert i s <;> simp [sample, h]

private lemma sample_one {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    sample true s i = fun x => decide (x ∈ (insert i s)ᶜ) := by
  funext x
  by_cases h : x ∈ insert i s <;>
    simp only [sample, Finset.mem_compl, h, not_true_eq_false, not_false_eq_true,
      decide_true, decide_false] <;> rfl

private def delTasks {n : ℕ} (i : Fin n) : List ((Fin n → Bool) → Bool) :=
  (List.range (n - 1)).map (fun t => del i (t+1))

private lemma del_has_wire {n : ℕ} {B : List ((Fin n → Bool) → Bool)} {gs : List Gate}
    {i : Fin n} (hc : ComputesAll B gs (delTasks i)) (k : ℕ) (hk : 0 < k) (hk' : k < n) :
    Computes B gs (del i k) := by
  apply hc
  apply List.mem_map.mpr
  refine ⟨k-1, List.mem_range.mpr (by omega), ?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]

private noncomputable def tallyOn {n : ℕ} (B : List ((Fin n → Bool) → Bool)) (gs : List Gate)
    (d : Bool) (s : Finset (Fin n)) (i j : Fin n) : ℚ :=
  tally B gs d (sample d s i) (sample d s j) (B.length + gs.length)

open scoped Classical in
private lemma local_tally {n : ℕ} (N : Network n) (gs : List Gate)
    (wf : WellFormed (bank N) gs) (pos : Positive gs) (d : Bool)
    (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) (hc : ComputesAll (bank N) gs (delTasks i)) :
    let J := (insert i s)ᶜ
    (2 : ℚ) * (∑ j ∈ J, ∑ k ∈ J, if j ≠ k ∧ ¬ sep N d s i j k then (1 : ℚ) else 0) ≤
      (J.card : ℚ) * ∑ j ∈ J, tallyOn (bank N) gs d s i j := by
  classical
  intro J
  have hmass : (∑ j ∈ J, ∑ k ∈ J, if j ≠ k ∧ ¬ sep N d s i j k then (1 : ℚ) else 0) =
      mass (sep N d s i) J := by
    unfold mass
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    unfold badWeight
    by_cases h : j ≠ k ∧ ¬ sep N d s i j k
    · simp only [if_pos h]
    · simp only [if_neg h]
  rw [hmass]
  by_cases hJ : J.Nonempty
  · have hcard := Finset.card_pos.mpr hJ
    change 0 < ((insert i s)ᶜ : Finset (Fin n)).card at hcard
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_insert_of_notMem hi] at hcard
    have hmem (j : Fin n) (hj : j ∈ J) : j ≠ i ∧ j ∉ s := by
      simpa only [J, Finset.mem_compl, Finset.mem_insert, not_or] using hj
    have hex : ∃ k, 0 < k ∧ k < n ∧ ∀ j ∈ J,
        del i k (sample d s i) = d ∧ del i k (sample d s j) = !d := by
      cases d
      · refine ⟨s.card+1, by omega, by omega, fun j hj => ?_⟩
        obtain ⟨hji, hjs⟩ := hmem j hj
        have hnot : i ∉ insert j s := by simp [hji.symm, hi]
        rw [sample_zero, sample_zero, del_set, del_set, Finset.erase_insert hi,
          Finset.erase_eq_of_notMem hnot, Finset.card_insert_of_notMem hjs]
        simp
      · refine ⟨n-(s.card+1), by omega, by omega, fun j hj => ?_⟩
        obtain ⟨hji, hjs⟩ := hmem j hj
        have hnot : i ∉ (insert i s)ᶜ := by simp
        have hyes : i ∈ (insert j s)ᶜ := by simp [hji.symm, hi]
        rw [sample_one, sample_one, del_set, del_set, Finset.erase_eq_of_notMem hnot,
          Finset.card_erase_of_mem hyes, Finset.card_compl, Finset.card_compl, Fintype.card_fin,
          Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hjs]
        simp only [le_refl, decide_true, true_and, Bool.not_true, decide_eq_false_iff_not]
        omega
    obtain ⟨k, hk, hk', hdel⟩ := hex
    obtain ⟨out, hout, hval⟩ := del_has_wire hc k hk hk'
    exact tally_bound (bank N) gs wf pos d (sample d s i) (sample d s) (sep N d s i)
      (fun f hf j k hi hj hk => ⟨f, hf, hi, hj, hk⟩) J out hout (fun j hj => by
        unfold carries
        rw [hval, hval]
        exact hdel j hj)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hJ, mass]

private def marked {n : ℕ} (hn : 2 ≤ n) : Fin n := ⟨n-1, by omega⟩
private def position {n : ℕ} (t : Fin (n-1)) : Fin n := ⟨t, by have := t.isLt; omega⟩
private def rankSide {n : ℕ} (hn : 2 ≤ n) (d : Bool) (t : Fin (n-1)) : Finset (Fin n) :=
  if d then Finset.Ioo (position t) (marked hn) else Finset.Iio (position t)

private lemma position_lt_marked {n : ℕ} (hn : 2 ≤ n) (t : Fin (n-1)) : position t < marked hn := t.isLt

private lemma rankSide_marked {n : ℕ} (hn : 2 ≤ n) (d : Bool) (t : Fin (n-1)) :
    marked hn ∉ rankSide hn d t := by
  have h := position_lt_marked hn t
  cases d <;> simp [rankSide, not_lt_of_ge h.le]

private lemma rankSide_position {n : ℕ} (hn : 2 ≤ n) (d : Bool) (t : Fin (n-1)) :
    position t ∉ rankSide hn d t := by cases d <;> simp [rankSide]

private lemma perm_map_mem {n : ℕ} (s : Finset (Fin n)) (p : Equiv.Perm (Fin n)) (x : Fin n) :
    p x ∈ s.map p.toEmbedding ↔ x ∈ s := by simp

private lemma rank_flip {n : ℕ} (hn : 2 ≤ n) (p : Equiv.Perm (Fin n)) (t : Fin (n-1)) :
    (sample true ((rankSide hn true t).map p.toEmbedding) (p (marked hn)) =
      sample false ((rankSide hn false t).map p.toEmbedding) (p (position t))) ∧
    (sample true ((rankSide hn true t).map p.toEmbedding) (p (position t)) =
      sample false ((rankSide hn false t).map p.toEmbedding) (p (marked hn))) := by
  simp only [sample_one, sample_zero]
  constructor <;> ext x <;> obtain ⟨y, rfl⟩ := p.surjective x <;>
    simp only [decide_eq_decide, Finset.mem_compl, Finset.mem_insert, p.injective.eq_iff,
      perm_map_mem, rankSide, Bool.false_eq_true, if_false, if_true, Finset.mem_Ioo, Finset.mem_Iio,
      Fin.lt_def, Fin.ext_iff, marked, position] <;>
    have hy := y.isLt <;> have ht := t.isLt <;> omega

private lemma rank_chain {n : ℕ} (hn : 2 ≤ n) (p : Equiv.Perm (Fin n)) (t u : Fin (n-1))
    (htu : t < u) : sample false ((rankSide hn false t).map p.toEmbedding) (p (position t)) ≤
      sample false ((rankSide hn false u).map p.toEmbedding) (p (marked hn)) := by
  rw [sample_zero, sample_zero]
  intro x
  obtain ⟨y, rfl⟩ := p.surjective x
  have hmem : p y ∈ insert (p (position t)) ((rankSide hn false t).map p.toEmbedding) →
      p y ∈ insert (p (marked hn)) ((rankSide hn false u).map p.toEmbedding) := by
    simp only [Finset.mem_insert, p.injective.eq_iff, perm_map_mem, rankSide, Bool.false_eq_true,
      if_false, Finset.mem_Iio, Fin.lt_def, Fin.ext_iff, marked, position] at ⊢
    change t.val < u.val at htu
    omega
  by_cases hy : p y ∈ insert (p (position t)) ((rankSide hn false t).map p.toEmbedding)
  · simp [hy, hmem hy]
  · simp [hy]

private noncomputable def rankTally {n : ℕ} (hn : 2 ≤ n) (B : List ((Fin n → Bool) → Bool))
    (G : Fin n → List Gate) (d : Bool) (p : Equiv.Perm (Fin n)) (t : Fin (n-1)) : ℚ :=
  tallyOn B (G (p (marked hn))) d ((rankSide hn d t).map p.toEmbedding) (p (marked hn))
    (p (position t))

private lemma rank_budget {n : ℕ} (hn : 2 ≤ n) (B : List ((Fin n → Bool) → Bool))
    (G : Fin n → List Gate) (p : Equiv.Perm (Fin n))
    (wf : WellFormed B (G (p (marked hn)))) (pos : Positive (G (p (marked hn))))
    (hbase : ∀ f ∈ B, Monotone f) :
    ∑ t : Fin (n-1), (rankTally hn B G false p t + rankTally hn B G true p t) ≤
      ((G (p (marked hn))).length : ℚ) := by
  classical
  let gs := G (p (marked hn))
  let W := B.length + gs.length
  let S (d : Bool) (t : Fin (n-1)) := (rankSide hn d t).map p.toEmbedding
  let x (d : Bool) (t : Fin (n-1)) := sample d (S d t) (p (marked hn))
  let y (d : Bool) (t : Fin (n-1)) := sample d (S d t) (p (position t))
  let cost (d : Bool) (t : Fin (n-1)) (w : ℕ) : ℚ := if charge B gs d (x d t) (y d t) w then 1 else 0
  let both (t : Fin (n-1)) (w : ℕ) := cost false t w + cost true t w
  have htrue (t : Fin (n-1)) : x true t = y false t ∧ y true t = x false t := rank_flip hn p t
  have hcarry (d : Bool) (t : Fin (n-1)) (w : ℕ) :
      charge B gs d (x d t) (y d t) w ↔
      B.length ≤ w ∧ (gateIndex B gs w).op = branchOp d ∧ carries B gs false (x false t) (y false t) w := by
    cases d
    · rfl
    · rw [(htrue t).1, (htrue t).2]
      simp only [charge, carries, Bool.not_true, Bool.not_false]
      tauto
  have hcount (w : ℕ) (hw : w < W) : (∑ t : Fin (n-1), both t w) ≤ if B.length ≤ w then 1 else 0 := by
    by_cases hw' : B.length ≤ w
    · rw [if_pos hw']
      have hpoint (t : Fin (n-1)) : both t w ≤ 1 := by
        unfold both cost
        by_cases h₁ : charge B gs false (x false t) (y false t) w
        · have h₂ : ¬ charge B gs true (x true t) (y true t) w := by
            intro hh
            have hA := ((hcarry false t w).mp h₁).2.1
            have hB := ((hcarry true t w).mp hh).2.1
            simp [branchOp, hA] at hB
          simp [h₁, h₂]
        · simp [h₁]
          split <;> norm_num
      have hdetect (t : Fin (n-1)) (ht : both t w ≠ 0) : carries B gs false (x false t) (y false t) w := by
        by_contra hbad
        have hbad' (d : Bool) : ¬ charge B gs d (x d t) (y d t) w :=
          fun h => hbad ((hcarry d t w).mp h).2.2
        exact ht (by simp only [both, cost, if_neg (hbad' false), if_neg (hbad' true), add_zero])
      have hdisj (t u : Fin (n-1)) (htu : t < u) (ht : both t w ≠ 0) (hu : both u w ≠ 0) : False := by
        have hmono := wire_mono B gs wf pos hbase w hw (rank_chain hn p t u htu)
        change evalWire B gs (y false t) w ≤ evalWire B gs (x false u) w at hmono
        rw [(hdetect t ht).2, (hdetect u hu).1] at hmono
        exact (by decide : ¬ (true ≤ false)) hmono
      by_cases hsome : ∃ t : Fin (n-1), both t w ≠ 0
      · obtain ⟨t, ht⟩ := hsome
        rw [Finset.sum_eq_single t]
        · exact hpoint t
        · intro u _ hut
          by_contra hu
          rcases lt_or_gt_of_ne hut with h | h
          · exact hdisj u t h hu ht
          · exact hdisj t u h ht hu
        · simp
      · have hz (t : Fin (n-1)) : both t w = 0 := not_not.mp fun ht => hsome ⟨t, ht⟩
        simp [hz]
    · have hz (t : Fin (n-1)) (d : Bool) : ¬ charge B gs d (x d t) (y d t) w := fun H => hw' H.1
      simp [both, cost, hw', hz]
  calc
    _ = ∑ w ∈ Finset.range W, ∑ t : Fin (n-1), both t w := by
      change (∑ t : Fin (n-1), ((∑ w ∈ Finset.range W, cost false t w) +
        (∑ w ∈ Finset.range W, cost true t w))) = _
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_comm
    _ ≤ ∑ w ∈ Finset.range W, if B.length ≤ w then (1 : ℚ) else 0 :=
      Finset.sum_le_sum fun w hw => hcount w (Finset.mem_range.mp hw)
    _ = (gs.length : ℚ) := by
      rw [← Finset.sum_filter]
      have he : (Finset.range W).filter (fun w => B.length ≤ w) = Finset.Ico B.length W := by
        ext w
        simp [and_comm]
      rw [he]
      simp [W, nsmul_eq_mul]

private def coefficient {n : ℕ} (hn : 2 ≤ n) (d : Bool) (t : Fin (n-1)) : ℚ :=
  (4/3 : ℚ) * (1 - 1 / ((n - (rankSide hn d t).card - 1 : ℕ) : ℚ))

private def harmonic (m : ℕ) : ℚ := ((List.range m).map fun s => (1 : ℚ) / ((s+1 : ℕ) : ℚ)).sum

private lemma harmonic_eq (m : ℕ) : harmonic m = ∑ s ∈ Finset.range m, (1 : ℚ) / ((s+1 : ℕ) : ℚ) := by
  induction m with
  | zero => simp [harmonic]
  | succ m ih =>
    simpa only [harmonic, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero, Finset.sum_range_succ] using
      congrArg (fun x : ℚ => x + 1 / ((m+1 : ℕ) : ℚ)) ih

private lemma coefficient_sum {n : ℕ} (hn : 2 ≤ n) (d : Bool) :
    ∑ t : Fin (n-1), coefficient hn d t = (4/3 : ℚ) * (((n-1 : ℕ) : ℚ) - harmonic (n-1)) := by
  let F (k : ℕ) := (4/3 : ℚ) * (1 - 1 / (k : ℚ))
  have hstd : (∑ t ∈ Finset.range (n-1), F (t+1)) =
      (4/3 : ℚ) * (((n-1 : ℕ) : ℚ) - harmonic (n-1)) := by
    simp [F, harmonic_eq, ← Finset.mul_sum, Finset.sum_sub_distrib, nsmul_eq_mul]
  rw [← hstd]
  cases d
  · have hpoint (t : Fin (n-1)) : coefficient hn false t = F (n-1-t.val) := by
      simp only [coefficient, rankSide, Bool.false_eq_true, if_false, Fin.card_Iio, position]
      exact congrArg F (by omega)
    simp_rw [hpoint]
    rw [Fin.sum_univ_eq_sum_range (fun i => F (n-1-i)),
      ← Finset.sum_range_reflect (fun i => F (i+1))]
    apply Finset.sum_congr rfl
    intro t ht
    exact congrArg F (by have := Finset.mem_range.mp ht; omega)
  · have hpoint (t : Fin (n-1)) : coefficient hn true t = F (t.val+1) := by
      simp only [coefficient, rankSide, if_true, Fin.card_Ioo, marked, position]
      exact congrArg F (by have := t.isLt; omega)
    simp_rw [hpoint]
    rw [Fin.sum_univ_eq_sum_range (fun i => F (i+1))]

private lemma all_rank_lower {n : ℕ} (hn : 2 ≤ n) (N : Network n) (G : Fin n → List Gate)
    (wf : ∀ i, WellFormed (bank N) (G i)) (pos : ∀ i, Positive (G i))
    (hc : ∀ i, ComputesAll (bank N) (G i) (delTasks i)) (d : Bool) :
    (4/3 : ℚ) * (((n-1 : ℕ) : ℚ) - harmonic (n-1)) * (Fintype.card (Equiv.Perm (Fin n)) : ℚ) ≤
      ∑ p : Equiv.Perm (Fin n), ∑ t : Fin (n-1), rankTally hn (bank N) G d p t := by
  classical
  rw [← coefficient_sum hn d, Finset.sum_mul, Finset.sum_comm (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))]
  apply Finset.sum_le_sum
  intro t _
  exact rank_average (rankSide hn d t) (marked hn) (position t) (rankSide_marked hn d t)
    (rankSide_position hn d t) (ne_of_gt (position_lt_marked hn t))
    (fun s i j => tallyOn (bank N) (G i) d s i j) (sep N d)
    (fun _ _ _ _ => ⟨sep_symm, sep_symm⟩)
    (fun _ _ _ _ hi hj hk _ _ _ h => sep_exclusive hi hj hk h.1 h.2)
    (fun s i hi => local_tally N (G i) (wf i) (pos i) d s i hi (hc i))

private lemma lower_proof {n : ℕ} (hn : 2 ≤ n) (N : Network n) :
    ∃ i : Fin n, ∀ gs : List Gate,
      WellFormed (bank N) gs → Positive gs → ComputesAll (bank N) gs (delTasks i) →
      (8 / 3 : ℚ) * (((n - 1 : ℕ) : ℚ) - harmonic (n-1)) ≤ (gs.length : ℚ) := by
  classical
  by_contra hex
  let L := (8/3 : ℚ) * (((n - 1 : ℕ) : ℚ) - harmonic (n-1))
  have hfail (i : Fin n) : ∃ gs : List Gate, WellFormed (bank N) gs ∧ Positive gs ∧
      ComputesAll (bank N) gs (delTasks i) ∧ (gs.length : ℚ) < L := by
    by_contra hnone
    apply hex
    refine ⟨i, fun gs hw hp hc => le_of_not_gt ?_⟩
    intro hbad
    exact hnone ⟨gs, hw, hp, hc, hbad⟩
  choose G wf pos hc hshort using hfail
  have hlow₀ := all_rank_lower hn N G wf pos hc false
  have hlow₁ := all_rank_lower hn N G wf pos hc true
  have hupper : (∑ p : Equiv.Perm (Fin n), ∑ t : Fin (n-1),
      (rankTally hn (bank N) G false p t + rankTally hn (bank N) G true p t)) ≤
      ∑ p : Equiv.Perm (Fin n), ((G (p (marked hn))).length : ℚ) := by
    exact Finset.sum_le_sum fun p _ => rank_budget hn (bank N) G p (wf _) (pos _) (bank_mono N)
  have hstrict : (∑ p : Equiv.Perm (Fin n), ((G (p (marked hn))).length : ℚ)) <
      ∑ _ : Equiv.Perm (Fin n), L := by
    apply Finset.sum_lt_sum (fun p _ => le_of_lt (hshort (p (marked hn))))
    exact ⟨Equiv.refl _, Finset.mem_univ _, hshort _⟩
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hstrict
  simp only [Finset.sum_add_distrib] at hupper
  dsimp [L] at hstrict
  linarith

end PEqualNP.Outside.L_meta_95798

theorem PEqualNP.Outside.L_meta_95798 :
    ∀ n : Nat, 2 ≤ n → ∀ N : PEqualNP.ComparatorBank.Network n, PEqualNP.ComparatorBank.Sorts N →
      ∃ i : Fin n, ∀ gates : List PEqualNP.ComparatorBank.Gate,
        PEqualNP.ComparatorBank.WellFormed (PEqualNP.ComparatorBank.bank N) gates →
        PEqualNP.ComparatorBank.Positive gates →
        PEqualNP.ComparatorBank.ComputesAll (PEqualNP.ComparatorBank.bank N) gates ((List.range (n - 1)).map (fun t => PEqualNP.ComparatorBank.del i (t + 1))) →
        (8 / 3 : ℚ) * (((n - 1 : Nat) : ℚ) - ((List.range (n - 1)).map (fun s => (1 : ℚ) / ((s + 1 : Nat) : ℚ))).sum)
          ≤ (gates.length : ℚ) := by
  intro n hn N _
  exact PEqualNP.Outside.L_meta_95798.lower_proof hn N
