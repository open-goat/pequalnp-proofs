import Mathlib
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_lib_7605

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def valid (gs : List Gate) : Prop := Monotone2 ⟨gs, 0⟩

def evalW (gs : List Gate) (x : List Bool) (i : ℕ) : Bool :=
  ((⟨gs, 0⟩ : Circuit).wires x).getD i false

lemma length_wires (gs : List Gate) (x : List Bool) :
    ((⟨gs, 0⟩ : Circuit).wires x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [Circuit.wires]
  | cons g gs ih =>
    have h := ih (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)])
    simp only [Circuit.wires] at h
    simp only [Circuit.wires, List.foldl_cons, List.length_cons]
    rw [h]
    simp only [List.length_append, List.length_singleton]
    omega

lemma evalW_append_of_lt (gs hs : List Gate) (x : List Bool) (i : ℕ)
    (hi : i < x.length + gs.length) : evalW (gs ++ hs) x i = evalW gs x i := by
  let step := fun (w : List Bool) (g : Gate) =>
    w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]
  have keep (xs : List Bool) (hi : i < xs.length) : (hs.foldl step xs).getD i false = xs.getD i false := by
    induction hs generalizing xs with
    | nil => rfl
    | cons g hs ih =>
      rw [List.foldl_cons, ih _ (by simp [step]; omega)]
      simp [step, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  have hb : i < ((⟨gs, 0⟩ : Circuit).wires x).length := by rwa [length_wires]
  have h := keep ((⟨gs, 0⟩ : Circuit).wires x) hb
  simpa only [evalW, Circuit.wires, List.foldl_append, step] using h

lemma evalW_append_gate (gs : List Gate) (x : List Bool) (g : Gate) :
    evalW (gs ++ [g]) x (x.length + gs.length) = g.op.eval (g.inputs.map (evalW gs x)) := by
  change evalW (gs ++ [g]) x (x.length + gs.length) =
    g.op.eval (g.inputs.map fun i => ((⟨gs, 0⟩ : Circuit).wires x).getD i false)
  rw [← length_wires gs x]
  simp [evalW, Circuit.wires, List.foldl_append]

lemma evalW_missing (gs : List Gate) (x : List Bool) (i : ℕ)
    (hi : x.length + gs.length ≤ i) : evalW gs x i = false := by
  have h : ((⟨gs, 0⟩ : Circuit).wires x).length ≤ i := by rwa [length_wires]
  rw [evalW, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

lemma valid_append (gs hs : List Gate) : valid (gs ++ hs) ↔ valid gs ∧ valid hs := by
  simp only [valid, Monotone2, List.mem_append]
  constructor
  · intro h
    exact ⟨fun g hg => h g (.inl hg), fun g hg => h g (.inr hg)⟩
  · rintro ⟨hgs, hhs⟩ g (hg | hg)
    · exact hgs g hg
    · exact hhs g hg

-- AND and OR dualize even when the gate is empty.
lemma dualAnd (bs : List Bool) : GateOp.or.eval (bs.map Bool.not) = Bool.not (GateOp.and.eval bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp_all [GateOp.eval]

lemma dualOr (bs : List Bool) : GateOp.and.eval (bs.map Bool.not) = Bool.not (GateOp.or.eval bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp_all [GateOp.eval]

lemma length_oneEach {k : ℕ} (u v : Fin k) : (oneEach u v).length = k + k := by
  simp [oneEach]

lemma left_oneEach {k : ℕ} (u v i : Fin k) : (oneEach u v).getD i false = decide (i = u) := by
  have h : i.val < (List.ofFn fun j : Fin k => decide (j = u)).length := by simp
  simp [oneEach, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

lemma right_oneEach {k : ℕ} (u v i : Fin k) : (oneEach u v).getD (k + i) false = decide (i = v) := by
  simp [oneEach, List.getD_eq_getElem?_getD, i.isLt]

lemma exists_other_eq {k : ℕ} (u i : Fin k) :
    (∃ j : Fin k, j ≠ i ∧ decide (j = u) = true) ↔ i ≠ u := by
  constructor
  · rintro ⟨j, hji, hju⟩ rfl
    exact hji (of_decide_eq_true hju)
  · intro h
    exact ⟨u, Ne.symm h, by simp⟩


private def aboOr (a b : ℕ) : Gate := ⟨GateOp.or, [a, b]⟩

private theorem abo_or_valid (a b : ℕ) : valid [aboOr a b] := by
  change Monotone2 (⟨[aboOr a b], 0⟩ : Circuit)
  intro g hg
  change g ∈ [aboOr a b] at hg
  have he : g = aboOr a b := by simpa using hg
  subst g
  simp [aboOr]

private theorem abo_eval_or (n : ℕ) (gs : List Gate) (x : List Bool)
    (hx : x.length = n) (a b : ℕ) :
    evalW (gs ++ [aboOr a b]) x (n + gs.length) = (evalW gs x a || evalW gs x b) := by
  subst n
  rw [evalW_append_gate]
  simp [aboOr, GateOp.eval]

private theorem abo_preserve (n : ℕ) (gs hs : List Gate) (x : List Bool)
    (hx : x.length = n) (i : ℕ) (hi : i < n + gs.length) :
    evalW (gs ++ hs) x i = evalW gs x i :=
  evalW_append_of_lt gs hs x i (by simpa only [hx] using hi)

private theorem abo_lt_append {n i : ℕ} (gs hs : List Gate) (hi : i < n + gs.length) :
    i < n + (gs ++ hs).length := by
  simp only [List.length_append]
  omega

private def aboHolds {k : ℕ} (a : Fin k → Bool) (i : Fin k) : Prop :=
  ∃ j : Fin k, j ≠ i ∧ a j = true

private def aboMerge {α : Type} {m : ℕ} (a : Fin (m + 2) → α) (b : α) :
    Fin (m + 1) → α :=
  Fin.cases b (fun j => a j.succ.succ)

private theorem abo_zero_ne_succ {m : ℕ} (j : Fin m) : (0 : Fin (m + 1)) ≠ j.succ :=
  Ne.symm (Fin.succ_ne_zero j)

private theorem abo_merge_first {m : ℕ} (a : Fin (m + 2) → Bool) :
    (a (0 : Fin (m + 1)).succ = true ∨
      aboHolds (aboMerge (m := m) a (a 0 || a (0 : Fin (m + 1)).succ)) 0) ↔
      aboHolds a 0 := by
  simp only [aboHolds, aboMerge, Fin.exists_fin_succ, Fin.cases_zero, Fin.cases_succ,
    ne_eq, Fin.succ_inj]
  simp [Fin.succ_ne_zero, abo_zero_ne_succ]

private theorem abo_merge_second {m : ℕ} (a : Fin (m + 2) → Bool) :
    (a 0 = true ∨
      aboHolds (aboMerge (m := m) a (a 0 || a (0 : Fin (m + 1)).succ)) 0) ↔
      aboHolds a (0 : Fin (m + 1)).succ := by
  simp only [aboHolds, aboMerge, Fin.exists_fin_succ, Fin.cases_zero, Fin.cases_succ,
    ne_eq, Fin.succ_inj]
  simp [Fin.succ_ne_zero, abo_zero_ne_succ]

private theorem abo_merge_tail {m : ℕ} (a : Fin (m + 2) → Bool) (j : Fin m) :
    aboHolds (aboMerge (m := m) a (a 0 || a (0 : Fin (m + 1)).succ)) j.succ ↔
      aboHolds a j.succ.succ := by
  simp only [aboHolds, aboMerge, Fin.exists_fin_succ, Fin.cases_zero, Fin.cases_succ,
    ne_eq, Fin.succ_inj, Bool.or_eq_true_iff]
  simp [Fin.succ_ne_zero, abo_zero_ne_succ, or_assoc]

private theorem aboBuild (t n : ℕ) (gs : List Gate) (r : Fin (t + 3) → ℕ)
    (hr : ∀ i, r i < n + gs.length) :
    ∃ (hs : List Gate) (s : Fin (t + 3) → ℕ), valid hs ∧ hs.length ≤ 3 * (t + 3) - 6 ∧
      (∀ i, s i < n + (gs ++ hs).length) ∧
      ∀ (x : List Bool), x.length = n → ∀ i,
        evalW (gs ++ hs) x (s i) = true ↔ aboHolds (fun j => evalW gs x (r j)) i := by
  induction t generalizing gs with
  | zero =>
    let g0 := aboOr (r (0 : Fin 2).succ) (r (0 : Fin 1).succ.succ)
    let g1 := aboOr (r 0) (r (0 : Fin 1).succ.succ)
    let g2 := aboOr (r 0) (r (0 : Fin 2).succ)
    let p := gs ++ [g0]
    let q := p ++ [g1]
    let v := q ++ [g2]
    let hs := [g0] ++ ([g1] ++ [g2])
    let s : Fin 3 → ℕ :=
      Fin.cases (n + gs.length) (Fin.cases (n + p.length) (fun _ => n + q.length))
    have hv : gs ++ hs = v := by simp only [hs, v, q, p, List.append_assoc]
    refine ⟨hs, s, ?_, ?_, ?_, ?_⟩
    · simp only [hs, valid_append]
      exact ⟨abo_or_valid _ _, abo_or_valid _ _, abo_or_valid _ _⟩
    · simp [hs]
    · intro i
      rw [hv]
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [s, Fin.cases_zero, v, q, p, List.length_append, List.length_singleton]
        omega
      · refine Fin.cases ?_ (fun j => ?_) j
        · simp only [s, Fin.cases_succ, Fin.cases_zero, v, q, p, List.length_append,
            List.length_singleton]
          omega
        · simp only [s, Fin.cases_succ, v, q, p, List.length_append, List.length_singleton]
          omega
    · intro x hx i
      rw [hv]
      let a : Fin 3 → Bool := fun j => evalW gs x (r j)
      change evalW v x (s i) = true ↔ aboHolds a i
      have hp (j : Fin 3) : evalW p x (r j) = a j :=
        abo_preserve n gs [g0] x hx _ (hr j)
      have hq (j : Fin 3) : evalW q x (r j) = a j :=
        (abo_preserve n p [g1] x hx _ (abo_lt_append gs [g0] (hr j))).trans (hp j)
      have e0 : evalW v x (n + gs.length) = (a (0 : Fin 2).succ || a (0 : Fin 1).succ.succ) := by
        have h : n + gs.length < n + p.length := by
          simp only [p, List.length_append, List.length_singleton]
          omega
        calc
          _ = evalW p x (n + gs.length) := by
            simpa only [v, q, List.append_assoc] using
              abo_preserve n p ([g1] ++ [g2]) x hx _ h
          _ = _ := abo_eval_or n gs x hx _ _
      have e1 : evalW v x (n + p.length) = (a 0 || a (0 : Fin 1).succ.succ) := by
        have h : n + p.length < n + q.length := by
          simp only [q, List.length_append, List.length_singleton]
          omega
        calc
          _ = evalW q x (n + p.length) := abo_preserve n q [g2] x hx _ h
          _ = (evalW p x (r 0) || evalW p x (r (0 : Fin 1).succ.succ)) :=
            abo_eval_or n p x hx _ _
          _ = _ := by simp only [hp]
      have e2 : evalW v x (n + q.length) = (a 0 || a (0 : Fin 2).succ) := by
        calc
          _ = (evalW q x (r 0) || evalW q x (r (0 : Fin 2).succ)) :=
            abo_eval_or n q x hx _ _
          _ = _ := by simp only [hq]
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [s, Fin.cases_zero, e0, aboHolds, Fin.exists_fin_succ, Fin.exists_fin_zero,
          ne_eq, Fin.succ_inj, Bool.or_eq_true_iff]
        simp [Fin.succ_ne_zero, abo_zero_ne_succ]
      · refine Fin.cases ?_ (fun j => ?_) j
        · simp only [s, Fin.cases_succ, Fin.cases_zero, e1, aboHolds, Fin.exists_fin_succ,
            Fin.exists_fin_zero, ne_eq, Fin.succ_inj, Bool.or_eq_true_iff]
          simp [Fin.succ_ne_zero, abo_zero_ne_succ]
        · have hj : j = 0 := Subsingleton.elim _ _
          subst j
          simp only [s, Fin.cases_succ, e2, aboHolds, Fin.exists_fin_succ, Fin.exists_fin_zero,
            ne_eq, Fin.succ_inj, Bool.or_eq_true_iff]
          simp [Fin.succ_ne_zero, abo_zero_ne_succ]
  | succ t ih =>
    let g := aboOr (r 0) (r (0 : Fin (t + 3)).succ)
    let p := gs ++ [g]
    let rr : Fin (t + 3) → ℕ := aboMerge (m := t + 2) r (n + gs.length)
    have hrr : ∀ i, rr i < n + p.length := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [rr, aboMerge, Fin.cases_zero, p, List.length_append, List.length_singleton]
        omega
      · exact abo_lt_append gs [g] (hr _)
    obtain ⟨hs', s', hvalid, hsize, hbound, hsem⟩ := ih p rr hrr
    let q := p ++ hs'
    let g0 := aboOr (r (0 : Fin (t + 3)).succ) (s' 0)
    let g1 := aboOr (r 0) (s' 0)
    let u := q ++ [g0]
    let v := u ++ [g1]
    let hs := [g] ++ (hs' ++ ([g0] ++ [g1]))
    let s : Fin (t.succ + 3) → ℕ :=
      Fin.cases (n + q.length) (Fin.cases (n + u.length) (fun j => s' j.succ))
    have hv : gs ++ hs = v := by simp only [hs, v, u, q, p, List.append_assoc]
    refine ⟨hs, s, ?_, ?_, ?_, ?_⟩
    · simp only [hs, valid_append]
      exact ⟨abo_or_valid _ _, hvalid, abo_or_valid _ _, abo_or_valid _ _⟩
    · simp only [hs, List.length_append, List.length_singleton]
      omega
    · intro i
      rw [hv]
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [s, Fin.cases_zero, v, u, List.length_append, List.length_singleton]
        omega
      · refine Fin.cases ?_ (fun j => ?_) j
        · simp only [s, Fin.cases_succ, Fin.cases_zero, v, List.length_append,
            List.length_singleton]
          omega
        · exact abo_lt_append u [g1] (abo_lt_append q [g0] (hbound j.succ))
    · intro x hx i
      rw [hv]
      let a : Fin (t.succ + 3) → Bool := fun j => evalW gs x (r j)
      let b : Fin (t + 3) → Bool := aboMerge (m := t + 2) a (a 0 || a (0 : Fin (t + 3)).succ)
      change evalW v x (s i) = true ↔ aboHolds a i
      have hp (j : Fin (t.succ + 3)) : evalW p x (r j) = a j :=
        abo_preserve n gs [g] x hx _ (hr j)
      have hb (j : Fin (t + 3)) : evalW p x (rr j) = b j := by
        refine Fin.cases ?_ (fun l => ?_) j
        · exact abo_eval_or n gs x hx _ _
        · exact hp _
      have hrec (j : Fin (t + 3)) : evalW q x (s' j) = true ↔ aboHolds b j := by
        simpa only [hb] using hsem x hx j
      have hq (j : Fin (t.succ + 3)) : evalW q x (r j) = a j :=
        (abo_preserve n p hs' x hx _ (abo_lt_append gs [g] (hr j))).trans (hp j)
      have hu (j : Fin (t.succ + 3)) : evalW u x (r j) = a j :=
        (abo_preserve n q [g0] x hx _ (abo_lt_append p hs' (abo_lt_append gs [g] (hr j)))).trans
          (hq j)
      have htail (j : Fin (t + 3)) : evalW v x (s' j) = evalW q x (s' j) := by
        simpa only [v, u, List.append_assoc] using
          abo_preserve n q ([g0] ++ [g1]) x hx _ (hbound j)
      have e0 : evalW v x (n + q.length) = (a (0 : Fin (t + 3)).succ || evalW q x (s' 0)) := by
        have h : n + q.length < n + u.length := by
          simp only [u, List.length_append, List.length_singleton]
          omega
        calc
          _ = evalW u x (n + q.length) := abo_preserve n u [g1] x hx _ h
          _ = (evalW q x (r (0 : Fin (t + 3)).succ) || evalW q x (s' 0)) :=
            abo_eval_or n q x hx _ _
          _ = _ := by rw [hq]
      have e1 : evalW v x (n + u.length) = (a 0 || evalW q x (s' 0)) := by
        calc
          _ = (evalW u x (r 0) || evalW u x (s' 0)) := abo_eval_or n u x hx _ _
          _ = _ := by rw [hu, abo_preserve n q [g0] x hx _ (hbound 0)]
      refine Fin.cases ?_ (fun j => ?_) i
      · change evalW v x (n + q.length) = true ↔ aboHolds a 0
        rw [e0, Bool.or_eq_true_iff, hrec 0]
        exact abo_merge_first (m := t + 2) a
      · refine Fin.cases ?_ (fun j => ?_) j
        · change evalW v x (n + u.length) = true ↔ aboHolds a (0 : Fin (t + 3)).succ
          rw [e1, Bool.or_eq_true_iff, hrec 0]
          exact abo_merge_second (m := t + 2) a
        · change evalW v x (s' j.succ) = true ↔ aboHolds a j.succ.succ
          rw [htail, hrec]
          exact abo_merge_tail (m := t + 2) a j

theorem allButOne (k : ℕ) (hk : 3 ≤ k) (n : ℕ) (gs : List Gate)
    (r : Fin k → ℕ) (hr : ∀ i, r i < n + gs.length) :
    ∃ (hs : List Gate) (s : Fin k → ℕ), valid hs ∧ hs.length ≤ 3 * k - 6 ∧
      (∀ i, s i < n + (gs ++ hs).length) ∧
      ∀ (x : List Bool), x.length = n → ∀ i,
        evalW (gs ++ hs) x (s i) = decide (∃ j : Fin k, j ≠ i ∧ evalW gs x (r j) = true) := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, k = t + 3 := ⟨k - 3, by omega⟩
  obtain ⟨hs, s, hh, hlen, hb, hsem⟩ := aboBuild t n gs r hr
  refine ⟨hs, s, hh, hlen, hb, ?_⟩
  intro x hx i
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq, aboHolds] using hsem x hx i

private def railRef (n F : ℕ) (bs : List Gate) (j : ℕ) : Prop :=
  j < n + bs.length ∨ j = F

private def railOK (n F : ℕ) (P : List Bool → Prop) (as bs : List Gate)
    (q : ℕ → ℕ × ℕ) : Prop :=
  (∀ i, railRef n F bs (q i).1 ∧ railRef n F bs (q i).2) ∧
  ∀ x, x.length = n → P x → ∀ i,
    evalW bs x (q i).1 = evalW as x i ∧
    evalW bs x (q i).2 = Bool.not (evalW as x i)

private def railPush (n : ℕ) (as : List Gate) (q : ℕ → ℕ × ℕ) (z : ℕ × ℕ)
    (i : ℕ) : ℕ × ℕ :=
  if i = n + as.length then z else q i

private lemma railEvalKeep {n F : ℕ} {bs ds : List Gate} {x : List Bool} {j : ℕ}
    (hx : x.length = n) (hF : n + (bs ++ ds).length ≤ F) (hj : railRef n F bs j) :
    evalW (bs ++ ds) x j = evalW bs x j := by
  rcases hj with hj | hj
  · exact evalW_append_of_lt bs ds x j (by simpa only [hx] using hj)
  · subst j
    rw [evalW_missing (bs ++ ds) x F (by simpa only [hx] using hF),
        evalW_missing bs x F (by simp only [List.length_append] at hF; omega)]

private lemma railExtend {n F : ℕ} {P : List Bool → Prop} {as bs ds : List Gate}
    {g : Gate} {q : ℕ → ℕ × ℕ} {z : ℕ × ℕ}
    (hF : n + (bs ++ ds).length ≤ F) (hq : railOK n F P as bs q)
    (hz : railRef n F (bs ++ ds) z.1 ∧ railRef n F (bs ++ ds) z.2)
    (he : ∀ x, x.length = n → P x →
      evalW (bs ++ ds) x z.1 = g.op.eval (g.inputs.map (evalW as x)) ∧
      evalW (bs ++ ds) x z.2 = Bool.not (g.op.eval (g.inputs.map (evalW as x)))) :
    railOK n F P (as ++ [g]) (bs ++ ds) (railPush n as q z) := by
  constructor
  · have hkeep (j : ℕ) (hj : railRef n F bs j) : railRef n F (bs ++ ds) j := by
      rcases hj with hj | hj
      · exact Or.inl (by simp only [List.length_append]; omega)
      · exact Or.inr hj
    intro i
    by_cases hi : i = n + as.length
    · simpa only [railPush, if_pos hi] using hz
    · simpa only [railPush, if_neg hi] using
        And.intro (hkeep _ (hq.1 i).1) (hkeep _ (hq.1 i).2)
  · intro x hx hP i
    by_cases hi : i = n + as.length
    · have hgate : evalW (as ++ [g]) x i = g.op.eval (g.inputs.map (evalW as x)) := by
        simpa only [hx, hi] using evalW_append_gate as x g
      simpa only [railPush, if_pos hi, hgate] using he x hx hP
    · have hgate : evalW (as ++ [g]) x i = evalW as x i := by
        by_cases hlt : i < n + as.length
        · exact evalW_append_of_lt as [g] x i (by simpa only [hx] using hlt)
        · rw [evalW_missing (as ++ [g]) x i
                (by simp only [hx, List.length_append, List.length_singleton]; omega),
              evalW_missing as x i (by omega)]
      simpa only [railPush, if_neg hi, hgate,
        railEvalKeep hx hF (hq.1 i).1, railEvalKeep hx hF (hq.1 i).2] using hq.2 x hx hP i

private def railOp : Bool → GateOp
  | true => .and
  | false => .or

private lemma railDeMorgan (b : Bool) (ys : List Bool) :
    (railOp (Bool.not b)).eval (ys.map Bool.not) = Bool.not ((railOp b).eval ys) := by
  cases b
  · exact dualOr ys
  · exact dualAnd ys

private lemma railStepAO (b : Bool) (is : List ℕ) {n F : ℕ} {P : List Bool → Prop}
    {as bs : List Gate} {q : ℕ → ℕ × ℕ} (hB : n + bs.length + 2 ≤ F)
    (hi : is.length ≤ 2) (hq : railOK n F P as bs q) :
    ∃ ds : List Gate, ∃ q' : ℕ → ℕ × ℕ, valid ds ∧ ds.length = 2 ∧
      railOK n F P (as ++ [⟨railOp b, is⟩]) (bs ++ ds) q' := by
  let k := n + bs.length
  let p : Gate := ⟨railOp b, is.map fun i => (q i).1⟩
  let m : Gate := ⟨railOp (Bool.not b), is.map fun i => (q i).2⟩
  have hF : n + (bs ++ [p, m]).length ≤ F := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hmid : n + (bs ++ [p]).length ≤ F := by
    simp only [List.length_append, List.length_singleton]
    omega
  have hsplit : bs ++ [p, m] = (bs ++ [p]) ++ [m] := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine ⟨[p, m], railPush n as q (k, k + 1), ?_, rfl, ?_⟩
  · cases b <;> simp [valid, Monotone2, railOp, p, m, hi]
  · apply railExtend hF hq
    · refine ⟨Or.inl ?_, Or.inl ?_⟩ <;>
        simp only [k, List.length_append, List.length_cons, List.length_nil] <;> omega
    · intro x hx hP
      have hp0 : evalW (bs ++ [p]) x k = p.op.eval (p.inputs.map (evalW bs x)) := by
        simpa only [k, hx] using evalW_append_gate bs x p
      have hp1 : evalW (bs ++ [p, m]) x k = evalW (bs ++ [p]) x k := by
        rw [hsplit]
        exact evalW_append_of_lt _ _ _ _ (by
          simp only [k, hx, List.length_append, List.length_singleton]; omega)
      have hm0 : evalW (bs ++ [p, m]) x (k + 1) =
          m.op.eval (m.inputs.map (evalW (bs ++ [p]) x)) := by
        rw [hsplit]
        simpa only [k, hx, List.length_append, List.length_singleton, Nat.add_assoc] using
          evalW_append_gate (bs ++ [p]) x m
      have hpmap : p.inputs.map (evalW bs x) = is.map (evalW as x) := by
        change (is.map fun i => (q i).1).map (evalW bs x) = _
        rw [List.map_map]
        apply List.map_congr_left
        intro i _
        exact (hq.2 x hx hP i).1
      have hmmap : m.inputs.map (evalW (bs ++ [p]) x) = (is.map (evalW as x)).map Bool.not := by
        change (is.map fun i => (q i).2).map (evalW (bs ++ [p]) x) = _
        simp only [List.map_map]
        apply List.map_congr_left
        intro i _
        exact (railEvalKeep hx hmid (hq.1 i).2).trans (hq.2 x hx hP i).2
      exact ⟨(hp1.trans hp0).trans (congrArg p.op.eval hpmap),
        (hm0.trans (congrArg m.op.eval hmmap)).trans (railDeMorgan b _)⟩

private def railFee (g : Gate) : ℕ :=
  match g.op with
  | .not => 0
  | _ => 2

private def railCost : List Gate → ℕ
  | [] => 0
  | g :: ls => railFee g + railCost ls

private lemma railCost_eq (ls : List Gate) :
    railCost ls = 2 * ((⟨ls, 0⟩ : Circuit).size - PEqualNP.NotBracket.notCount ⟨ls, 0⟩) := by
  induction ls with
  | nil => rfl
  | cons g ls ih =>
    have hle : PEqualNP.NotBracket.notCount ⟨ls, 0⟩ ≤ ls.length := List.length_filter_le _ _
    simp only [Circuit.size, PEqualNP.NotBracket.notCount] at hle ih ⊢
    rcases g with ⟨op, is⟩
    cases op <;> simp [railCost, railFee, List.filter_cons] <;> omega

private lemma railStep (g : Gate) {n F : ℕ} {P : List Bool → Prop}
    {as bs : List Gate} {q : ℕ → ℕ × ℕ} (hB : n + bs.length + railFee g ≤ F)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hq : railOK n F P as bs q) :
    ∃ ds : List Gate, ∃ q' : ℕ → ℕ × ℕ, valid ds ∧ ds.length = railFee g ∧
      railOK n F P (as ++ [g]) (bs ++ ds) q' := by
  rcases g with ⟨op, is⟩
  have hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hg.1
  rcases hop with hop | hop | hop <;> subst op
  · exact railStepAO true is hB hg.2 hq
  · exact railStepAO false is hB hg.2 hq
  · let j := is.headD (n + as.length)
    have hF : n + (bs ++ ([] : List Gate)).length ≤ F := by
      simpa only [List.append_nil, railFee, Nat.add_zero] using hB
    refine ⟨[], railPush n as q ((q j).2, (q j).1), ?_, rfl, ?_⟩
    · simp [valid, Monotone2]
    · apply railExtend hF hq
      · simpa only [List.append_nil] using And.intro (hq.1 j).2 (hq.1 j).1
      · intro x hx hP
        have hh : (is.map (evalW as x)).headD false = evalW as x j := by
          cases is with
          | nil =>
            change false = evalW as x (n + as.length)
            exact (evalW_missing as x _ (by rw [hx])).symm
          | cons i is => rfl
        simpa only [List.append_nil, GateOp.eval, hh, Bool.not_not] using
          And.intro (hq.2 x hx hP j).2 (hq.2 x hx hP j).1

private lemma railRun (ls : List Gate) (n F : ℕ) (P : List Bool → Prop)
    (as bs : List Gate) (q : ℕ → ℕ × ℕ) (o : ℕ) (hls : FanInTwo ⟨ls, 0⟩)
    (hB : n + bs.length + railCost ls ≤ F) (hq : railOK n F P as bs q) :
    ∃ hs : List Gate, ∃ z : ℕ, valid hs ∧ hs.length = railCost ls ∧
      ∀ x, x.length = n → P x → evalW (bs ++ hs) x z = evalW (as ++ ls) x o := by
  induction ls generalizing as bs q with
  | nil =>
    refine ⟨[], (q o).1, ?_, rfl, ?_⟩
    · simp [valid, Monotone2]
    · intro x hx hP
      simpa only [List.append_nil] using (hq.2 x hx hP o).1
  | cons g ls ih =>
    have hg := hls g (by simp)
    have ht : FanInTwo ⟨ls, 0⟩ := by
      intro g' hg'
      exact hls g' (List.mem_cons_of_mem g hg')
    have hBg : n + bs.length + railFee g ≤ F := by
      simp only [railCost] at hB
      omega
    obtain ⟨ds, q', hdv, hdl, hdq⟩ := railStep g hBg hg hq
    have hnext : n + (bs ++ ds).length + railCost ls ≤ F := by
      simp only [List.length_append, hdl, railCost] at hB ⊢
      omega
    obtain ⟨hs, z, hv, hl, he⟩ := ih (as := as ++ [g]) (bs := bs ++ ds) (q := q') ht hnext hdq
    refine ⟨ds ++ hs, z, (valid_append ds hs).2 ⟨hdv, hv⟩, ?_, ?_⟩
    · simp only [List.length_append, hdl, hl, railCost]
    · intro x hx hP
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using he x hx hP

lemma compile (C : Circuit) (hC : FanInTwo C) (n : ℕ) (P : List Bool → Prop)
    (gs : List Gate) (T : ℕ) (r : Fin n → ℕ) (hT : T < n + gs.length)
    (hr : ∀ i, r i < n + gs.length)
    (hTrue : ∀ x, x.length = n → P x → evalW gs x T = true)
    (hNeg : ∀ x (hx : x.length = n), P x → ∀ i : Fin n,
      evalW gs x (r i) = Bool.not (x.getD i false)) :
    ∃ hs : List Gate, ∃ o : ℕ, valid hs ∧
      hs.length ≤ 2 * (C.size - PEqualNP.NotBracket.notCount C) ∧
      ∀ x, x.length = n → P x → evalW (gs ++ hs) x o = C.eval x := by
  let F := n + gs.length + railCost C.gates
  let q : ℕ → ℕ × ℕ := fun i => if hi : i < n then (i, r ⟨i, hi⟩) else (F, T)
  have hq : railOK n F P [] gs q := by
    constructor
    · intro i
      by_cases hi : i < n
      · simpa only [q, dif_pos hi] using
          (show railRef n F gs i ∧ railRef n F gs (r ⟨i, hi⟩) from
            ⟨Or.inl (by omega), Or.inl (hr ⟨i, hi⟩)⟩)
      · simpa only [q, dif_neg hi] using
          (show railRef n F gs F ∧ railRef n F gs T from ⟨Or.inr rfl, Or.inl hT⟩)
    · intro x hx hP i
      have hbase : evalW [] x i = x.getD i false := rfl
      by_cases hi : i < n
      · have he := evalW_append_of_lt [] gs x i (by simpa [hx] using hi)
        simp only [List.nil_append, hbase] at he
        simpa only [q, dif_pos hi, hbase] using And.intro he (hNeg x hx hP ⟨i, hi⟩)
      · have hmiss : evalW [] x i = false := evalW_missing [] x i (by
          simp only [hx, List.length_nil, Nat.add_zero]; omega)
        have hfalse : evalW gs x F = false := evalW_missing gs x F (by dsimp [F]; omega)
        simpa only [q, dif_neg hi, hmiss, Bool.not_false] using And.intro hfalse (hTrue x hx hP)
  obtain ⟨hs, o, hv, hl, he⟩ :=
    railRun C.gates n F P [] gs q C.output (by simpa only [FanInTwo] using hC) (Nat.le_refl _) hq
  refine ⟨hs, o, hv, le_of_eq (hl.trans (railCost_eq C.gates)), ?_⟩
  intro x hx hP
  change evalW (gs ++ hs) x o = evalW C.gates x C.output
  simpa only [List.nil_append] using he x hx hP


lemma evalW_input (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    evalW gs x i = x.getD i false := by
  simpa [evalW, Circuit.wires] using
    evalW_append_of_lt [] gs x i (by simpa using hi)

lemma setup (k : ℕ) (hk : 3 ≤ k) :
    ∃ (gs : List Gate) (r : Fin (k + k) → ℕ),
      valid gs ∧ gs.length ≤ 6 * k - 11 ∧ k + k < k + k + gs.length ∧
      (∀ i, r i < k + k + gs.length) ∧
      (∀ u v : Fin k, evalW gs (oneEach u v) (k + k) = true) ∧
      (∀ (u v : Fin k) (i : Fin (k + k)),
        evalW gs (oneEach u v) (r i) = Bool.not ((oneEach u v).getD i false)) := by
  let base : List Gate := [⟨.and, []⟩]
  obtain ⟨ls, lr, hl, hls, hlr, hle⟩ := allButOne k hk (k + k) base
    (fun i => i.val) (by intro i; have := i.isLt; omega)
  obtain ⟨rs, rr, hr, hrs, hrr, hre⟩ := allButOne k hk (k + k) (base ++ ls)
    (fun i => k + i.val) (by intro i; have := i.isLt; omega)
  let gs := (base ++ ls) ++ rs
  let r := fun i : Fin (k + k) =>
    if h : i.val < k then lr ⟨i.val, h⟩
    else rr ⟨i.val - k, by have := i.isLt; omega⟩
  have hbase : valid base := by simp [base, valid, Monotone2]
  refine ⟨gs, r, (valid_append _ _).2 ⟨(valid_append _ _).2 ⟨hbase, hl⟩, hr⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · simp [gs, base]; omega
  · simp [gs, base]
  · intro i
    dsimp [r]
    split
    · rename_i h
      have ht := hlr ⟨i.val, h⟩
      simp only [gs, List.length_append] at ht ⊢
      omega
    · rename_i h
      exact hrr ⟨i.val - k, by have := i.isLt; omega⟩
  · intro u v
    rw [show gs = base ++ (ls ++ rs) by simp [gs, List.append_assoc]]
    rw [evalW_append_of_lt _ _ _ _ (by simp [base, length_oneEach])]
    simpa [length_oneEach, GateOp.eval, base] using
      evalW_append_gate [] (oneEach u v) ⟨.and, []⟩
  · intro u v i
    let x := oneEach u v
    have hx : x.length = k + k := length_oneEach u v
    change evalW gs x (r i) = Bool.not (x.getD i false)
    have left (j : Fin k) : x.getD j false = decide (j = u) := left_oneEach u v j
    have right (j : Fin k) : x.getD (k + j) false = decide (j = v) := right_oneEach u v j
    dsimp [r]
    split
    · rename_i hi
      let j : Fin k := ⟨i.val, hi⟩
      change evalW ((base ++ ls) ++ rs) x (lr j) = Bool.not (x.getD j false)
      rw [evalW_append_of_lt _ _ _ _ (by rw [hx]; exact hlr j), hle x hx j, left]
      have vals (a : Fin k) : evalW base x a = decide (a = u) := by
        rw [evalW_input _ _ _ (by rw [hx]; have := a.isLt; omega), left]
      simp only [vals, exists_other_eq, decide_not]
    · rename_i hi
      let j : Fin k := ⟨i.val - k, by have := i.isLt; omega⟩
      have hidx : k + j.val = i.val := by dsimp [j]; omega
      change evalW ((base ++ ls) ++ rs) x (rr j) = Bool.not (x.getD i false)
      rw [hre x hx j, ← hidx, right]
      have vals (a : Fin k) : evalW (base ++ ls) x (k + a) = decide (a = v) := by
        rw [evalW_input _ _ _ (by rw [hx]; have := a.isLt; omega), right]
      simp only [vals, exists_other_eq, decide_not]

end PEqualNP.Outside.L_lib_7605

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents PEqualNP.Outside

theorem PEqualNP.Outside.L_lib_7605 :
    ∀ (k : ℕ) (A : Fin k → Fin k → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit),
    3 ≤ k →
    PEqualNP.MetaComplexity.FanInTwo C →
    PEqualNP.Represents.Represents A C →
    PEqualNP.Represents.RepSizeAtMost A (2 * (C.size - PEqualNP.NotBracket.notCount C) + 6 * k - 11) := by
  intro k A C hk hC hA
  obtain ⟨gs, r, hm, hs, hT, hr, htrue, hneg⟩ := L_lib_7605.setup k hk
  let P := fun x : List Bool => ∃ u v : Fin k, x = oneEach u v
  have ht : ∀ x : List Bool, x.length = k + k → P x → L_lib_7605.evalW gs x (k + k) = true := by
    rintro x _ ⟨u, v, rfl⟩
    exact htrue u v
  have hn : ∀ x : List Bool, x.length = k + k → P x → ∀ i : Fin (k + k),
      L_lib_7605.evalW gs x (r i) = Bool.not (x.getD i false) := by
    rintro x _ ⟨u, v, rfl⟩
    exact hneg u v
  obtain ⟨tail, o, hmono, hsize, hsim⟩ := L_lib_7605.compile C hC (k + k) P gs (k + k) r hT hr ht hn
  refine ⟨⟨gs ++ tail, o⟩, ?_, ?_, ?_⟩
  · exact (L_lib_7605.valid_append _ _).2 ⟨hm, hmono⟩
  · simp only [Circuit.size, List.length_append] at hsize ⊢
    omega
  · intro u v
    calc
      _ = C.eval (oneEach u v) := hsim (oneEach u v) (L_lib_7605.length_oneEach u v) ⟨u, v, rfl⟩
      _ = A u v := hA u v
