import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2469

open PEqualNP.ReadOnceFormula

abbrev Expr (k : Nat) := Bool ⊕ Formula k

def eeval {k : Nat} : Expr k → (Fin k → Bool) → Bool
  | .inl b, _ => b
  | .inr p, rho => p.eval rho

def eocc {k : Nat} : Expr k → Fin k → Nat
  | .inl _, _ => 0
  | .inr p, v => p.leaves.count v

def eop {k : Nat} : Op → Expr k → Expr k → Expr k
  | .and, .inl false, _ => .inl false
  | .and, .inl true, b => b
  | .and, .inr _, .inl false => .inl false
  | .and, .inr a, .inl true => .inr a
  | .and, .inr a, .inr b => .inr (.node .and a b)
  | .or, .inl true, _ => .inl true
  | .or, .inl false, b => b
  | .or, .inr _, .inl true => .inl true
  | .or, .inr a, .inl false => .inr a
  | .or, .inr a, .inr b => .inr (.node .or a b)

theorem eeval_eop {k : Nat} (o : Op) (a b : Expr k) (rho : Fin k → Bool) :
    eeval (eop o a b) rho =
      match o with
      | .and => eeval a rho && eeval b rho
      | .or => eeval a rho || eeval b rho := by
  cases o <;> cases a with
  | inl a => cases a <;> simp [eop, eeval]
  | inr a => cases b with
    | inl b => cases b <;> simp [eop, eeval]
    | inr b => rfl

theorem eocc_eop_le {k : Nat} (o : Op) (a b : Expr k) (v : Fin k) :
    eocc (eop o a b) v ≤ eocc a v + eocc b v := by
  cases o <;> cases a with
  | inl a => cases a <;> simp [eop, eocc]
  | inr a => cases b with
    | inl b => cases b <;> simp [eop, eocc]
    | inr b => simp [eop, eocc, Formula.leaves, List.count_append]

def fsubst {k l : Nat} : Formula k → (Fin k → Expr l) → Expr l
  | .leaf v, f => f v
  | .node o a b, f => eop o (fsubst a f) (fsubst b f)

def esubst {k l : Nat} : Expr k → (Fin k → Expr l) → Expr l
  | .inl b, _ => .inl b
  | .inr p, f => fsubst p f

theorem eeval_fsubst {k l : Nat} (p : Formula k) (f : Fin k → Expr l)
    (rho : Fin l → Bool) :
    eeval (fsubst p f) rho = p.eval (fun v => eeval (f v) rho) := by
  induction p with
  | leaf v => rfl
  | node o a b ha hb =>
    simp only [fsubst, eeval_eop, ha, hb]
    cases o <;> rfl

theorem eeval_esubst {k l : Nat} (e : Expr k) (f : Fin k → Expr l)
    (rho : Fin l → Bool) :
    eeval (esubst e f) rho = eeval e (fun v => eeval (f v) rho) := by
  cases e with
  | inl b => rfl
  | inr p => exact eeval_fsubst p f rho

theorem eocc_fsubst_le {k l : Nat} (p : Formula k) (f : Fin k → Expr l)
    (u : Fin l) :
    eocc (fsubst p f) u ≤ ∑ v : Fin k, p.leaves.count v * eocc (f v) u := by
  induction p with
  | leaf v => simp [fsubst, Formula.leaves, List.count_singleton]
  | node o a b ha hb =>
    calc
      eocc (fsubst (.node o a b) f) u ≤
          eocc (fsubst a f) u + eocc (fsubst b f) u := eocc_eop_le o _ _ u
      _ ≤ (∑ v : Fin k, a.leaves.count v * eocc (f v) u) +
          ∑ v : Fin k, b.leaves.count v * eocc (f v) u := Nat.add_le_add ha hb
      _ = ∑ v : Fin k, (Formula.node o a b).leaves.count v * eocc (f v) u := by
        simp [Formula.leaves, List.count_append, Nat.add_mul, Finset.sum_add_distrib]

theorem eocc_esubst_le {k l : Nat} (e : Expr k) (f : Fin k → Expr l)
    (u : Fin l) :
    eocc (esubst e f) u ≤ ∑ v : Fin k, eocc e v * eocc (f v) u := by
  cases e with
  | inl b => simp [esubst, eocc]
  | inr p => exact eocc_fsubst_le p f u

def ereplace {k : Nat} (e : Expr k) (w : Fin k) (t : Expr k) : Expr k :=
  esubst e (fun v => if v = w then t else .inr (.leaf v))

theorem ereplace_eval {k : Nat} (e : Expr k) (w : Fin k) (t : Expr k)
    (rho : Fin k → Bool) :
    eeval (ereplace e w t) rho = eeval e (Function.update rho w (eeval t rho)) := by
  rw [ereplace, eeval_esubst]
  congr 1
  funext v
  by_cases h : v = w
  · subst v; simp
  · simp [h, eeval, Formula.eval]

theorem eocc_ereplace_bound {k : Nat} (e : Expr k) (w : Fin k) (t : Expr k)
    (v : Fin k) :
    eocc (ereplace e w t) v ≤
      eocc e w * eocc t v + if v = w then 0 else eocc e v := by
  have h := eocc_esubst_le e (fun u => if u = w then t else .inr (.leaf u)) v
  change eocc (ereplace e w t) v ≤ _ at h
  have hs : (∑ u : Fin k, eocc e u *
      eocc (if u = w then t else .inr (.leaf u)) v) =
      eocc e w * eocc t v + if v = w then 0 else eocc e v := by
    calc
      _ = ∑ u : Fin k, ((if u = w then eocc e u * eocc t v else 0) +
          (if u = v ∧ u ≠ w then eocc e u else 0)) := by
        apply Finset.sum_congr rfl
        intro u _
        by_cases hw : u = w
        · subst u; simp
        · by_cases hv : u = v
          · subst u; simp [hw, eocc, Formula.leaves]
          · simp [hw, hv, eocc, Formula.leaves, List.count_singleton]
      _ = _ := by
        rw [Finset.sum_add_distrib]
        by_cases hv : v = w
        · subst v; simp
        · have hx : (fun x : Fin k => if x = v ∧ x ≠ w then eocc e x else 0) =
              (fun x : Fin k => if x = v then eocc e v else 0) := by
            funext x
            by_cases h : x = v
            · subst x; simp [hv]
            · simp [h]
          simp only [hx]
          simp [hv]
  exact hs ▸ h

theorem eocc_ereplace_ne {k : Nat} (e : Expr k) (w : Fin k) (t : Expr k)
    (v : Fin k) (h : v ≠ w) :
    eocc (ereplace e w t) v ≤ eocc e v + eocc e w * eocc t v := by
  simpa [h, Nat.add_comm] using eocc_ereplace_bound e w t v

theorem eocc_ereplace_self {k : Nat} (e : Expr k) (w : Fin k) (t : Expr k) :
    eocc (ereplace e w t) w ≤ eocc e w * eocc t w := by
  simpa using eocc_ereplace_bound e w t w

theorem formula_eval_mono {k : Nat} (p : Formula k) (rho sigma : Fin k → Bool)
    (h : ∀ v, rho v = true → sigma v = true) :
    p.eval rho = true → p.eval sigma = true := by
  induction p with
  | leaf v => exact h v
  | node o a b ha hb =>
    cases o <;> simp only [Formula.eval, Bool.and_eq_true, Bool.or_eq_true] at *
    · exact fun hab => ⟨ha hab.1, hb hab.2⟩
    · exact fun hab => hab.elim (fun ha' => Or.inl (ha ha')) (fun hb' => Or.inr (hb hb'))

theorem eeval_mono {k : Nat} (e : Expr k) (rho sigma : Fin k → Bool)
    (h : ∀ v, rho v = true → sigma v = true) :
    eeval e rho = true → eeval e sigma = true := by
  cases e with
  | inl b => exact id
  | inr p => exact formula_eval_mono p rho sigma h


noncomputable def pbudget {k s : ℕ} (out : Fin k) (r : Fin s → Fin k → ℕ)
    (j : ℕ) (v : Fin k) : ℕ :=
  (if out = v then 1 else 0) + ∑ a : Fin s, if j ≤ a.val then r a v else 0

lemma pbudget_step {k s : ℕ} (out : Fin k) (r : Fin s → Fin k → ℕ)
    (j : Fin s) (v : Fin k) :
    pbudget out r j.val v = pbudget out r (j.val + 1) v + r j v := by
  classical
  have hs : ∀ a : Fin s, (if j.val ≤ a.val then r a v else 0) =
      (if j.val + 1 ≤ a.val then r a v else 0) +
        (if a = j then r j v else 0) := by
    intro a
    by_cases h : a = j
    · subst a; simp
    · have hne : a.val ≠ j.val := by simpa [Fin.ext_iff] using h
      split_ifs <;> simp_all <;> omega
  simp only [pbudget, hs, Finset.sum_add_distrib]
  simp
  omega

lemma pbudget_le_full {k s : ℕ} (out : Fin k) (r : Fin s → Fin k → ℕ)
    (j : ℕ) (v : Fin k) : pbudget out r j v ≤ pbudget out r 0 v := by
  classical
  unfold pbudget
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro a _
  split_ifs <;> omega

noncomputable def estep {k : ℕ} (f : Expr k) (w : Fin k) (body : Expr k)
    (fork b : Bool) : Expr k :=
  if fork then
    if b then ereplace f w (Sum.inl true)
    else eop Op.or (ereplace f w (Sum.inl false)) body
  else ereplace f w body

lemma estep_self {k : ℕ} (f : Expr k) (w : Fin k) (body : Expr k)
    (fork b : Bool) (hw : eocc body w = 0) :
    eocc (estep f w body fork b) w = 0 := by
  cases fork <;> cases b
  · change eocc (ereplace f w body) w = 0
    have h := eocc_ereplace_self f w body
    rw [hw, Nat.mul_zero] at h
    exact Nat.eq_zero_of_le_zero h
  · change eocc (ereplace f w body) w = 0
    have h := eocc_ereplace_self f w body
    rw [hw, Nat.mul_zero] at h
    exact Nat.eq_zero_of_le_zero h
  · change eocc (eop Op.or (ereplace f w (Sum.inl false)) body) w = 0
    have h := eocc_eop_le Op.or (ereplace f w (Sum.inl false)) body w
    have h0 : eocc (ereplace f w (Sum.inl false)) w = 0 :=
      Nat.eq_zero_of_le_zero (by
        simpa only [eocc, Nat.mul_zero] using (eocc_ereplace_self f w (Sum.inl false)))
    rw [h0, hw, Nat.zero_add] at h
    exact Nat.eq_zero_of_le_zero h
  · change eocc (ereplace f w (Sum.inl true)) w = 0
    exact Nat.eq_zero_of_le_zero (by
      simpa only [eocc, Nat.mul_zero] using (eocc_ereplace_self f w (Sum.inl true)))

lemma estep_count {k : ℕ} (f : Expr k) (w : Fin k) (body : Expr k)
    (fork b : Bool) (hw : eocc body w = 0)
    (honce : fork = false → eocc f w ≤ 1) (v : Fin k) :
    eocc (estep f w body fork b) v ≤ eocc f v + eocc body v := by
  classical
  by_cases hv : v = w
  · subst v
    rw [estep_self f w body fork b hw]
    exact Nat.zero_le _
  · cases fork with
    | false =>
      have h := eocc_ereplace_ne f w body v hv
      have hm := Nat.mul_le_mul_right (eocc body v) (honce rfl)
      simpa [estep] using h.trans (Nat.add_le_add_left (by simpa using hm) _)
    | true =>
      cases b with
      | false =>
        change eocc (eop Op.or (ereplace f w (Sum.inl false)) body) v ≤ _
        have h := eocc_eop_le Op.or (ereplace f w (Sum.inl false)) body v
        have h0 : eocc (ereplace f w (Sum.inl false)) v ≤ eocc f v := by
          simpa only [eocc, Nat.mul_zero, Nat.add_zero] using
            eocc_ereplace_ne f w (Sum.inl false) v hv
        exact h.trans (Nat.add_le_add_right h0 _)
      | true =>
        change eocc (ereplace f w (Sum.inl true)) v ≤ _
        have h0 : eocc (ereplace f w (Sum.inl true)) v ≤ eocc f v := by
          simpa only [eocc, Nat.mul_zero, Nat.add_zero] using
            eocc_ereplace_ne f w (Sum.inl true) v hv
        exact h0.trans (Nat.le_add_right _ _)

lemma estep_eval_eq {k : ℕ} (f : Expr k) (w : Fin k) (body : Expr k)
    (fork b : Bool) (ρ : Fin k → Bool) (hbody : eeval body ρ = ρ w)
    (hsig : fork = true → ρ w = b) :
    eeval (estep f w body fork b) ρ = eeval f ρ := by
  cases fork with
  | false => simp [estep, ereplace_eval, hbody]
  | true =>
    have h := hsig rfl
    cases b with
    | false =>
      change eeval (eop Op.or (ereplace f w (Sum.inl false)) body) ρ = _
      have hu : Function.update ρ w false = ρ := by rw [← h, Function.update_eq_self]
      rw [eeval_eop, ereplace_eval]
      change (eeval f (Function.update ρ w false) || eeval body ρ) = _
      rw [hu, hbody, h]
      simp
    | true =>
      change eeval (ereplace f w (Sum.inl true)) ρ = _
      rw [ereplace_eval]
      change eeval f (Function.update ρ w true) = _
      rw [← h, Function.update_eq_self]

lemma estep_eval_preserves {k : ℕ} (f : Expr k) (w : Fin k) (body : Expr k)
    (fork b : Bool) (ρ : Fin k → Bool) (hbody : eeval body ρ = ρ w)
    (htrue : fork = true → b = true → ρ w = true) :
    eeval f ρ = true → eeval (estep f w body fork b) ρ = true := by
  cases fork with
  | false => simp [estep, ereplace_eval, hbody]
  | true =>
    cases b with
    | true =>
      intro hf
      have h := htrue rfl rfl
      change eeval (ereplace f w (Sum.inl true)) ρ = true
      rw [ereplace_eval]
      change eeval f (Function.update ρ w true) = true
      rw [← h, Function.update_eq_self]
      simpa only [h] using hf
    | false =>
      intro hf
      change eeval (eop Op.or (ereplace f w (Sum.inl false)) body) ρ = true
      rw [eeval_eop]
      cases hw : ρ w with
      | true => simp [hbody, hw]
      | false =>
        have hu : Function.update ρ w false = ρ := by rw [← hw, Function.update_eq_self]
        rw [ereplace_eval]
        change (eeval f (Function.update ρ w false) || eeval body ρ) = true
        rw [hu, hbody, hw, hf]
        rfl

-- Reverse substitution retains each false fork as one disjunct.
lemma extract_forest {m s : ℕ} (out : Fin (m+s))
    (r : Fin s → Fin (m+s) → ℕ) (body : Fin s → Expr (m+s))
    (b : Fin s → Bool) (D P : Set (Fin (m+s) → Bool))
    (hbody_count : ∀ j v, eocc (body j) v ≤ r j v)
    (hbody_support : ∀ j v, m+j.val ≤ v.val → eocc (body j) v = 0)
    (hbody_eval : ∀ j ρ, ρ ∈ D ∪ P →
      eeval (body j) ρ = ρ ⟨m+j.val, by omega⟩)
    (hdiag : ∀ j ρ, ρ ∈ D →
      2 ≤ pbudget out r 0 ⟨m+j.val, by omega⟩ →
        ρ ⟨m+j.val, by omega⟩ = b j)
    (hpos : ∀ j ρ, ρ ∈ P →
      2 ≤ pbudget out r 0 ⟨m+j.val, by omega⟩ → b j = true →
        ρ ⟨m+j.val, by omega⟩ = true) :
    ∃ e : Expr (m+s),
      (∀ v, eocc e v ≤ pbudget out r 0 v) ∧
      (∀ v, m ≤ v.val → eocc e v = 0) ∧
      (∀ ρ ∈ D, eeval e ρ = ρ out) ∧
      (∀ ρ ∈ P, ρ out = true → eeval e ρ = true) := by
  classical
  have loop : ∀ j : ℕ, j ≤ s → ∀ f : Expr (m+s),
      (∀ v, eocc f v ≤ pbudget out r j v) →
      (∀ v, m+j ≤ v.val → eocc f v = 0) →
      ∃ e : Expr (m+s),
        (∀ v, eocc e v ≤ pbudget out r 0 v) ∧
        (∀ v, m ≤ v.val → eocc e v = 0) ∧
        (∀ ρ ∈ D, eeval e ρ = eeval f ρ) ∧
        (∀ ρ ∈ P, eeval f ρ = true → eeval e ρ = true) := by
    intro j
    induction j with
    | zero =>
      intro _ f hc hs
      exact ⟨f, hc, by simpa using hs, by simp, by simp⟩
    | succ j ih =>
      intro hj f hc hs
      let a : Fin s := ⟨j, by omega⟩
      let w : Fin (m+s) := ⟨m+j, by omega⟩
      let fork := decide (2 ≤ pbudget out r 0 w)
      let f' := estep f w (body a) fork (b a)
      have hw : eocc (body a) w = 0 := hbody_support a w (by simp [a, w])
      have honce : fork = false → eocc f w ≤ 1 := by
        intro hn
        have hn' : ¬ 2 ≤ pbudget out r 0 w := by simpa [fork] using hn
        have h1 := hc w
        have h2 := pbudget_le_full out r (j+1) w
        omega
      have hc' : ∀ v, eocc f' v ≤ pbudget out r j v := by
        intro v
        have h1 := estep_count f w (body a) fork (b a) hw honce v
        have h2 := hc v
        have h3 := hbody_count a v
        have h4 := pbudget_step out r a v
        change pbudget out r j v = pbudget out r (j+1) v + r a v at h4
        dsimp [f']
        omega
      have hs' : ∀ v, m+j ≤ v.val → eocc f' v = 0 := by
        intro v hv
        by_cases heq : v = w
        · subst v; exact estep_self f w (body a) fork (b a) hw
        · have hne : v.val ≠ m+j := by simpa [Fin.ext_iff, w] using heq
          have hz := hs v (by omega)
          have hbz := hbody_support a v (by simpa [a] using hv)
          have h := estep_count f w (body a) fork (b a) hw honce v
          dsimp [f']
          omega
      obtain ⟨e, hec, hes, hed, hep⟩ := ih (by omega) f' hc' hs'
      refine ⟨e, hec, hes, ?_, ?_⟩
      · intro ρ hρ
        rw [hed ρ hρ]
        apply estep_eval_eq
        · exact hbody_eval a ρ (Or.inl hρ)
        · intro hf
          exact hdiag a ρ hρ (by simpa [fork] using hf)
      · intro ρ hρ hf
        apply hep ρ hρ
        apply estep_eval_preserves f w (body a) fork (b a) ρ
        · exact hbody_eval a ρ (Or.inr hρ)
        · intro hfork hb
          exact hpos a ρ hρ (by simpa [fork] using hfork) hb
        · exact hf
  have hc : ∀ v, eocc (Sum.inr (Formula.leaf out) : Expr (m+s)) v ≤
      pbudget out r s v := by
    intro v
    by_cases h : out = v
    · subst v
      simp [eocc, Formula.leaves, pbudget]
    · simp [eocc, Formula.leaves, pbudget, h, Ne.symm h]
  obtain ⟨e, hc, hs, hd, hp⟩ := loop s le_rfl (Sum.inr (Formula.leaf out)) hc
    (by intro v hv; have := v.isLt; omega)
  exact ⟨e, hc, hs, by simpa [eeval, Formula.eval] using hd,
    by simpa [eeval, Formula.eval] using hp⟩

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover PEqualNP.EdgeOwnership

def compilerOp : Op → GateOp
  | .and => .and
  | .or => .or

def emitFormula {n : ℕ} : Formula n → ℕ → List Gate × ℕ
  | .leaf i, _ => ([], i.val)
  | .node o l r, N =>
    let p := emitFormula l N
    let q := emitFormula r (N + p.1.length)
    (p.1 ++ q.1 ++ [⟨compilerOp o, [p.2, q.2]⟩],
      N + p.1.length + q.1.length)

def compileFormula {n : ℕ} (phi : Formula n) : Circuit :=
  ⟨(emitFormula phi n).1, (emitFormula phi n).2⟩

def compilerRun (gs : List Gate) (W : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) W

theorem compilerRun_append (gs hs : List Gate) (W : List Bool) :
    compilerRun (gs ++ hs) W = compilerRun hs (compilerRun gs W) := by
  simp [compilerRun, List.foldl_append]

theorem compilerRun_single (g : Gate) (W : List Bool) :
    compilerRun [g] W = W ++ [g.op.eval (g.inputs.map fun i => W.getD i false)] := rfl

theorem compilerRun_prefix (gs : List Gate) (W : List Bool) :
    ∃ t, compilerRun gs W = W ++ t := by
  induction gs generalizing W with
  | nil => exact ⟨[], by simp [compilerRun]⟩
  | cons g gs ih =>
    obtain ⟨t, ht⟩ := ih (W ++ [g.op.eval (g.inputs.map fun i => W.getD i false)])
    exact ⟨[g.op.eval (g.inputs.map fun i => W.getD i false)] ++ t,
      by change compilerRun gs _ = _; rw [ht, List.append_assoc]⟩

theorem compilerRun_length (gs : List Gate) (W : List Bool) :
    (compilerRun gs W).length = W.length + gs.length := by
  induction gs generalizing W with
  | nil => simp [compilerRun]
  | cons g gs ih =>
    change (compilerRun gs _).length = _
    rw [ih]
    simp
    omega

theorem compilerRun_getD (gs : List Gate) (W : List Bool) (i : ℕ) (hi : i < W.length) :
    (compilerRun gs W).getD i false = W.getD i false := by
  obtain ⟨t, ht⟩ := compilerRun_prefix gs W
  rw [ht, List.getD_append _ _ _ _ hi]

theorem emitFormula_bound {n : ℕ} (phi : Formula n) (N : ℕ) (hN : n ≤ N) :
    (emitFormula phi N).2 < N + (emitFormula phi N).1.length := by
  induction phi generalizing N with
  | leaf i => simpa [emitFormula] using lt_of_lt_of_le i.isLt hN
  | node o l r ihl ihr =>
    simp only [emitFormula, List.length_append, List.length_singleton]
    omega

theorem emitFormula_basic {n : ℕ} (phi : Formula n) (N : ℕ) :
    ∀ g ∈ (emitFormula phi N).1,
      (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2 := by
  induction phi generalizing N with
  | leaf i => simp [emitFormula]
  | node o l r ihl ihr =>
    intro g hg
    simp only [emitFormula, List.mem_append, List.mem_singleton] at hg
    rcases hg with (hg | hg) | rfl
    · exact ihl N g hg
    · exact ihr _ g hg
    · cases o <;> simp [compilerOp]

theorem compilerBack_append (gs hs : List Gate) (N : ℕ)
    (hg : ReadsBack N ⟨gs, 0⟩)
    (hh : ReadsBack (N + gs.length) ⟨hs, 0⟩) :
    ReadsBack N ⟨gs ++ hs, 0⟩ := by
  intro j hj i hi
  change i ∈ ((gs ++ hs).getD j ⟨GateOp.or, []⟩).inputs at hi
  by_cases hjg : j < gs.length
  · rw [List.getD_append _ _ _ _ hjg] at hi
    exact hg j hjg i hi
  · rw [List.getD_append_right _ _ _ _ (by omega)] at hi
    have hjh : j - gs.length < hs.length := by
      simp only [List.length_append] at hj
      omega
    have h := hh (j - gs.length) hjh i hi
    omega

theorem emitFormula_back {n : ℕ} (phi : Formula n) (N : ℕ) (hN : n ≤ N) :
    ReadsBack N ⟨(emitFormula phi N).1, 0⟩ := by
  induction phi generalizing N with
  | leaf i => intro j hj; simp [emitFormula] at hj
  | node o l r ihl ihr =>
    let p := emitFormula l N
    let q := emitFormula r (N + p.1.length)
    have hp := emitFormula_bound l N hN
    have hq := emitFormula_bound r (N + p.1.length) (by omega)
    change p.2 < N + p.1.length at hp
    change q.2 < N + p.1.length + q.1.length at hq
    change ReadsBack N ⟨p.1 ++ q.1 ++ [⟨compilerOp o, [p.2, q.2]⟩], 0⟩
    apply compilerBack_append
    · exact compilerBack_append p.1 q.1 N (ihl N hN) (ihr _ (by omega))
    · intro j hj i hi
      have hj0 : j = 0 := by simpa using hj
      subst j
      change i ∈ [p.2, q.2] at hi
      simp at hi
      simp only [List.length_append]
      rcases hi with rfl | rfl <;> omega

theorem emitFormula_pin_count {n : ℕ} (phi : Formula n) (N k : ℕ) :
    ((emitFormula phi N).1.flatMap Gate.inputs ++ [(emitFormula phi N).2]).count k =
      (phi.leaves.map Fin.val).count k +
        (List.range' N (emitFormula phi N).1.length).count k := by
  induction phi generalizing N with
  | leaf i => simp [emitFormula, Formula.leaves]
  | node o l r ihl ihr =>
    let p := emitFormula l N
    let q := emitFormula r (N + p.1.length)
    have hp := ihl N
    have hq := ihr (N + p.1.length)
    change (p.1.flatMap Gate.inputs ++ [p.2]).count k =
      (l.leaves.map Fin.val).count k + (List.range' N p.1.length).count k at hp
    change (q.1.flatMap Gate.inputs ++ [q.2]).count k =
      (r.leaves.map Fin.val).count k +
        (List.range' (N + p.1.length) q.1.length).count k at hq
    have hrange : List.range' N (p.1.length + q.1.length + 1) =
        List.range' N p.1.length ++ List.range' (N + p.1.length) q.1.length ++
          [N + p.1.length + q.1.length] := by
      calc
        _ = List.range' N (p.1.length + q.1.length) ++
            List.range' (N + (p.1.length + q.1.length)) 1 :=
          (List.range'_append_1).symm
        _ = _ := by rw [← List.range'_append_1]; simp [Nat.add_assoc]
    change ((p.1 ++ q.1 ++ [(⟨compilerOp o, [p.2, q.2]⟩ : Gate)]).flatMap Gate.inputs ++
      [N + p.1.length + q.1.length]).count k =
        ((l.leaves ++ r.leaves).map Fin.val).count k +
          (List.range' N (p.1 ++ q.1 ++ [(⟨compilerOp o, [p.2, q.2]⟩ : Gate)]).length).count k
    simp only [List.length_append, List.length_singleton]
    rw [hrange]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_append, List.count_append, List.count_cons,
      List.count_nil] at hp hq ⊢
    omega

theorem emitFormula_eval {n : ℕ} (phi : Formula n) (W : List Bool) (x : Fin n → Bool)
    (hW : n ≤ W.length) (hx : ∀ i : Fin n, W.getD i.val false = x i) :
    (compilerRun (emitFormula phi W.length).1 W).getD
      (emitFormula phi W.length).2 false = phi.eval x := by
  induction phi generalizing W with
  | leaf i => exact hx i
  | node o l r ihl ihr =>
    let p := emitFormula l W.length
    let V := compilerRun p.1 W
    have hV : V.length = W.length + p.1.length := compilerRun_length p.1 W
    have hxV : ∀ i : Fin n, V.getD i.val false = x i := by
      intro i
      rw [compilerRun_getD _ _ _ (by have := i.isLt; omega)]
      exact hx i
    have hp := ihl W hW hx
    have hq := ihr V (by omega) hxV
    rw [hV] at hq
    let q := emitFormula r (W.length + p.1.length)
    have hpbound := emitFormula_bound l W.length hW
    change p.2 < W.length + p.1.length at hpbound
    have hp' : (compilerRun q.1 V).getD p.2 false = l.eval x := by
      rw [compilerRun_getD _ _ _ (by omega)]
      exact hp
    have hlen : (compilerRun q.1 V).length =
        W.length + p.1.length + q.1.length := by
      rw [compilerRun_length, hV]
    change (compilerRun (p.1 ++ q.1 ++ [⟨compilerOp o, [p.2, q.2]⟩]) W).getD
      (W.length + p.1.length + q.1.length) false = _
    rw [compilerRun_append, compilerRun_append, compilerRun_single]
    change ((compilerRun q.1 V) ++
      [(compilerOp o).eval ([p.2, q.2].map fun i =>
        (compilerRun q.1 V).getD i false)]).getD
          (W.length + p.1.length + q.1.length) false = _
    rw [← hlen]
    rw [List.getD_append_right _ _ _ _ (Nat.le_refl _)]
    simp only [Nat.sub_self]
    change (compilerOp o).eval
      [(compilerRun q.1 V).getD p.2 false, (compilerRun q.1 V).getD q.2 false] = _
    rw [hp', hq]
    cases o <;> simp [compilerOp, GateOp.eval, Formula.eval]

theorem compileFormula_spec {n : ℕ} (phi : Formula n) :
    let D := compileFormula phi
    PEqualNP.TopForm.IsAO2 n D ∧ D.output < n + D.size ∧
      (∀ j : Fin D.size,
        (D.gates.flatMap Gate.inputs ++ [D.output]).count (n + j.val) = 1) ∧
      (∀ x : Fin n → Bool, D.eval (List.ofFn x) = phi.eval x) ∧
      ∀ i : Fin n,
        (D.gates.flatMap Gate.inputs ++ [D.output]).count i.val = phi.leaves.count i := by
  dsimp only
  have hb := emitFormula_basic phi n
  refine ⟨⟨?_, ?_, ?_⟩, emitFormula_bound phi n le_rfl, ?_, ?_, ?_⟩
  · intro g hg
    exact (hb g hg).1
  · exact emitFormula_back phi n le_rfl
  · intro g hg
    exact (hb g hg).2
  · intro j
    rw [show ((compileFormula phi).gates.flatMap Gate.inputs ++
      [(compileFormula phi).output]).count (n + j.val) =
      (phi.leaves.map Fin.val).count (n + j.val) +
      (List.range' n (emitFormula phi n).1.length).count (n + j.val) from
        emitFormula_pin_count phi n (n + j.val)]
    have hz : (phi.leaves.map Fin.val).count (n + j.val) = 0 := by
      apply List.count_eq_zero.mpr
      intro hm
      obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
      have := i.isLt
      omega
    rw [hz]
    have hj : j.val < (emitFormula phi n).1.length := j.isLt
    rw [List.count_range_1']
    simp [show n ≤ n + j.val ∧ n + j.val < n + (emitFormula phi n).1.length by omega]
  · intro x
    have h := emitFormula_eval phi (List.ofFn x) x (by simp) (by intro i; simp)
    simpa [compileFormula, Circuit.eval, Circuit.wires, compilerRun] using h
  · intro i
    change ((emitFormula phi n).1.flatMap Gate.inputs ++ [(emitFormula phi n).2]).count
      i.val = _
    rw [emitFormula_pin_count, List.count_range_1']
    have hi : ¬ (n ≤ i.val ∧ i.val < n + (emitFormula phi n).1.length) := by
      have := i.isLt
      omega
    simp only [hi, ite_false, Nat.add_zero]
    exact List.count_map_of_injective phi.leaves Fin.val Fin.val_injective i

def dupInput {n s : ℕ} (x : Fin n → Bool) (v : Fin (n+n+s)) : Bool :=
  if h : v.val < n then x ⟨v.val,h⟩
  else if h : v.val < n+n then x ⟨v.val-n,by omega⟩ else false

def pins (C : PEqualNP.CircuitLowerBounds.Circuit) : List ℕ :=
  C.gates.flatMap PEqualNP.CircuitLowerBounds.Gate.inputs ++ [C.output]


open PEqualNP.CircuitLowerBounds PEqualNP.ReadOnceFormula
open PEqualNP.TopForm PEqualNP.Represents

namespace CircuitBridge

-- Wire semantics adapted from commit 128c2c787bb028c7e06e622e6a09965ca40121a1,
-- lean/PEqualNP/Outside/L_meta_25480.lean; local namespace and expression bridge added.
def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem getD_snoc (l : List Bool) (b : Bool) (w : ℕ) :
    (l ++ [b]).getD w false = if w < l.length then l.getD w false else if w = l.length then b else false := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left h1]
  · subst h2; simp
  · rw [List.getElem?_eq_none (by simp; omega)]; simp

theorem getD_ge (l : List Bool) (i : ℕ) (h : l.length ≤ i) : l.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem stp_len (W : List Bool) (g : Gate) : (stp W g).length = W.length + 1 := by
  simp [stp]

theorem stp_getD (W : List Bool) (g : Gate) (j : ℕ) : (stp W g).getD j false =
    if j < W.length then W.getD j false else if j = W.length then
      g.op.eval (g.inputs.map fun i => W.getD i false) else false := getD_snoc _ _ _

theorem flen : ∀ (gs : List Gate) (W : List Bool), (gs.foldl stp W).length = W.length + gs.length := by
  intro gs
  induction gs with
  | nil => intro W; simp
  | cons g t ih => intro W; rw [List.foldl_cons, ih, stp_len]; simp; omega

theorem pre : ∀ (gs : List Gate) (W : List Bool) (j : ℕ), j < W.length →
    (gs.foldl stp W).getD j false = W.getD j false := by
  intro gs
  induction gs with
  | nil => intro W j _; rfl
  | cons g t ih =>
    intro W j hj
    rw [List.foldl_cons, ih _ _ (by rw [stp_len]; omega), stp_getD, if_pos hj]

theorem vgate : ∀ (gs : List Gate) (W : List Bool) (r : ℕ) (h : r < gs.length),
    (gs.foldl stp W).getD (W.length + r) false = gs[r].op.eval (gs[r].inputs.map fun a =>
      if a < W.length + r then (gs.foldl stp W).getD a false else false) := by
  intro gs
  induction gs with
  | nil => intro W r h; simp at h
  | cons g t ih =>
    intro W r h
    cases r with
    | zero =>
      simp only [List.foldl_cons, List.getElem_cons_zero, Nat.add_zero]
      rw [pre t (stp W g) W.length (by rw [stp_len]; omega), stp_getD, if_neg (lt_irrefl _), if_pos rfl]
      congr 1
      apply List.map_congr_left
      intro a _
      split_ifs with ha
      · rw [pre t _ a (by rw [stp_len]; omega), stp_getD, if_pos ha]
      · exact getD_ge W a (by omega)
    | succ r =>
      simp only [List.foldl_cons, List.getElem_cons_succ]
      have := ih (stp W g) r (by simp at h; omega)
      rw [stp_len] at this
      rw [show W.length + (r + 1) = W.length + 1 + r by omega]
      exact this

theorem run (R : ℕ → Bool → Prop) : ∀ (gs : List Gate) (W : List Bool),
    (∀ j < W.length, R j (W.getD j false)) →
    (∀ r (h : r < gs.length) (w : List Bool), w.length = W.length + r →
      (∀ j < W.length + r, R j (w.getD j false)) →
      R (W.length + r) (gs[r].op.eval (gs[r].inputs.map fun a => w.getD a false))) →
    ∀ j < W.length + gs.length, R j ((gs.foldl stp W).getD j false) := by
  intro gs
  induction gs with
  | nil => intro W hW _ j hj; exact hW j (by simpa using hj)
  | cons g t ih =>
    intro W hW H j hj
    rw [List.foldl_cons]
    apply ih (stp W g)
    · intro j' hj'
      rw [stp_len] at hj'
      rw [stp_getD]
      by_cases h1 : j' < W.length
      · rw [if_pos h1]; exact hW j' h1
      · have e : j' = W.length := by omega
        rw [if_neg h1, if_pos e]
        subst e
        have := H 0 (by simp) W (by simp) (by intro j2 hj2; exact hW j2 (by omega))
        simpa using this
    · intro r hr w hw hrel
      rw [stp_len] at hw hrel ⊢
      have := H (r + 1) (by simp; omega) w (by omega) (by intro j2 hj2; exact hrel j2 (by omega))
      rw [show W.length + 1 + r = W.length + (r + 1) by omega]
      simpa using this
    · rw [stp_len]; simp at hj; omega
theorem allP (P : Bool → Bool → Prop) (ht : P true true)
    (hand : ∀ a b c d : Bool, P a b → P c d → P (a && c) (b && d)) :
    ∀ (l : List ℕ) (f1 f2 : ℕ → Bool), (∀ a ∈ l, P (f1 a) (f2 a)) →
      P ((l.map f1).all id) ((l.map f2).all id) := by
  intro l
  induction l with
  | nil => intro f1 f2 _; simpa using ht
  | cons x l ih =>
    intro f1 f2 h
    simp only [List.map_cons, List.all_cons, id]
    exact hand _ _ _ _ (h x (by simp)) (by simpa using ih f1 f2 (fun a ha => h a (by simp [ha])))

theorem anyP (P : Bool → Bool → Prop) (hf : P false false)
    (hor : ∀ a b c d : Bool, P a b → P c d → P (a || c) (b || d)) :
    ∀ (l : List ℕ) (f1 f2 : ℕ → Bool), (∀ a ∈ l, P (f1 a) (f2 a)) →
      P ((l.map f1).any id) ((l.map f2).any id) := by
  intro l
  induction l with
  | nil => intro f1 f2 _; simpa using hf
  | cons x l ih =>
    intro f1 f2 h
    simp only [List.map_cons, List.any_cons, id]
    exact hor _ _ _ _ (h x (by simp)) (by simpa using ih f1 f2 (fun a ha => h a (by simp [ha])))


theorem oe_len {n m : ℕ} (u : Fin n) (v : Fin m) : (PEqualNP.Represents.oneEach u v).length = n + m := by
  simp [PEqualNP.Represents.oneEach]


theorem p1and : ∀ a b c d : Bool, (a = true → b = true) → (c = true → d = true) →
    (a && c) = true → (b && d) = true := by decide

theorem p1or : ∀ a b c d : Bool, (a = true → b = true) → (c = true → d = true) →
    (a || c) = true → (b || d) = true := by decide


theorem oe_get {n m : ℕ} (u : Fin n) (v : Fin m) (i : ℕ) :
    (PEqualNP.Represents.oneEach u v).getD i false = decide (i = u.val ∨ i = n + v.val) := by
  unfold PEqualNP.Represents.oneEach
  rw [List.getD_eq_getElem?_getD]
  rcases lt_or_ge i n with h | h
  · rw [List.getElem?_append_left (by simp; omega)]
    simp only [List.getElem?_ofFn, h, dite_true, Option.getD_some, Fin.ext_iff]
    apply decide_eq_decide.2
    constructor <;> intro hh <;> omega
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_ofFn, List.getElem?_ofFn]
    by_cases h2 : i - n < m
    · simp only [h2, dite_true, Option.getD_some, Fin.ext_iff]
      apply decide_eq_decide.2
      constructor <;> intro hh <;> omega
    · simp only [h2, dite_false, Option.getD_none]
      symm
      apply decide_eq_false
      omega

theorem mono (C : Circuit) (hC : PEqualNP.EdgeOwnership.AndOrOnly C) (X Y : List Bool)
    (hl : X.length = Y.length)
    (hXY : ∀ j, X.getD j false = true → Y.getD j false = true) (j : ℕ) :
    (C.wires X).getD j false = true → (C.wires Y).getD j false = true := by
  show (C.gates.foldl stp X).getD j false = true → (C.gates.foldl stp Y).getD j false = true
  have hrun := run (fun j bb => bb = true → (C.gates.foldl stp Y).getD j false = true) C.gates X
    (by
      intro j hj h
      rw [pre _ _ _ (by omega)]
      exact hXY j h)
    (by
      intro r hr w hw hrel
      have hv := vgate C.gates Y r hr
      rw [← hl] at hv
      rw [hv]
      have key : ∀ a ∈ (C.gates[r]).inputs, (fun p q : Bool => p = true → q = true) (w.getD a false)
          (if a < X.length + r then (C.gates.foldl stp Y).getD a false else false) := by
        intro a _
        by_cases ha : a < X.length + r
        · rw [if_pos ha]; exact hrel a ha
        · rw [getD_ge w a (by omega)]; intro h; exact absurd h (by simp)
      rcases hC _ (List.getElem_mem hr) with h | h
      · simp only [h, GateOp.eval]
        exact allP (fun p q : Bool => p = true → q = true) (fun h => h) p1and _ _ _ key
      · simp only [h, GateOp.eval]
        exact anyP (fun p q : Bool => p = true → q = true) (fun h => h) p1or _ _ _ key)
  intro h
  by_cases hj : j < X.length + C.gates.length
  · exact hrun j hj h
  · rw [getD_ge _ _ (by rw [flen]; omega)] at h
    exact absurd h (by simp)

theorem gval (C : Circuit) (N : ℕ) (hrb : PEqualNP.MetaComplexity.NestedCover.ReadsBack N C)
    (X : List Bool) (hX : X.length = N) (k : ℕ) (hk : k < C.gates.length) :
    (C.wires X).getD (N + k) false =
      (C.gates[k]).op.eval ((C.gates[k]).inputs.map fun a => (C.wires X).getD a false) := by
  have hv := vgate C.gates X k hk
  rw [hX] at hv
  show (C.gates.foldl stp X).getD (N + k) false = _
  rw [hv]
  congr 1
  apply List.map_congr_left
  intro a ha
  have : a < N + k := by
    apply hrb k hk a
    unfold PEqualNP.MetaComplexity.NestedCover.gateAt
    rw [List.getD_eq_getElem _ _ hk]
    exact ha
  rw [if_pos this]
  rfl

end CircuitBridge

namespace CircuitBridge

def input {n : ℕ} (x : Fin n → Bool) : List Bool := List.ofFn x ++ List.ofFn x

lemma input_length {n : ℕ} (x : Fin n → Bool) : (input x).length = n+n := by
  simp [input]

lemma input_get {n s : ℕ} (x : Fin n → Bool) (v : Fin (n+n+s))
    (hv : v.val < n+n) : (input x).getD v.val false = dupInput x v := by
  unfold input
  rw [List.getD_eq_getElem?_getD]
  by_cases h : v.val < n
  · rw [List.getElem?_append_left (by simpa using h)]
    simp [input, List.getElem?_ofFn, h, dupInput]
  · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt h)]
    have h' : v.val - n < n := by omega
    simp [input, List.getElem?_ofFn, h, h', hv, dupInput]

lemma input_mono {n : ℕ} (x y : Fin n → Bool)
    (h : ∀ k, x k = true → y k = true) (a : ℕ) :
    (input x).getD a false = true → (input y).getD a false = true := by
  by_cases ha : a < n+n
  · let v : Fin (n+n+0) := ⟨a, by omega⟩
    rw [input_get x v ha, input_get y v ha]
    dsimp [dupInput]
    split_ifs <;> simp_all
  · rw [getD_ge (input x) a (by simp [input]; omega)]
    simp

lemma singleton_input {n : ℕ} (i : Fin n) :
    input (fun k => decide (k=i)) = oneEach i i := rfl

lemma pair_dominates {n : ℕ} (i j : Fin n) (a : ℕ) :
    (oneEach i j).getD a false = true →
      (input (fun k => decide (k=i ∨ k=j))).getD a false = true := by
  intro h
  rw [oe_get] at h
  have ha : a < n+n := by simp only [decide_eq_true_eq] at h; rcases h with h | h <;> omega
  let v : Fin (n+n+0) := ⟨a, by omega⟩
  rw [input_get _ v ha]
  simp only [decide_eq_true_eq] at h
  dsimp only [v, dupInput]
  split_ifs <;> simp only [decide_eq_true_eq, Fin.ext_iff] <;>
    rcases h with h | h <;> omega

lemma eval_support {k : ℕ} (e : Expr k) (ρ σ : Fin k → Bool)
    (h : ∀ v, eocc e v ≠ 0 → ρ v = σ v) : eeval e ρ = eeval e σ := by
  cases e with
  | inl b => rfl
  | inr f =>
    change f.eval ρ = f.eval σ
    have hf : ∀ v ∈ f.leaves, ρ v = σ v := by
      intro v hv
      apply h v
      simpa [eocc, List.count_eq_zero] using hv
    clear h
    induction f with
    | leaf v => exact hf v (by simp [Formula.leaves])
    | node o l r il ir =>
      have hl := il (by intro v hv; exact hf v (by simp [Formula.leaves, hv]))
      have hr := ir (by intro v hv; exact hf v (by simp [Formula.leaves, hv]))
      cases o <;> simp [Formula.eval, hl, hr]

lemma count_gates (gs : List Gate) (v : ℕ) :
    (∑ j : Fin gs.length, gs[j].inputs.count v) = (gs.flatMap Gate.inputs).count v := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simpa [Fin.sum_univ_succ, List.flatMap_cons, List.count_append] using
      congrArg (fun t => g.inputs.count v + t) ih

end CircuitBridge

open CircuitBridge

 theorem circuit_forest (n : ℕ) (C : Circuit) (hn : 2 ≤ n)
    (hAO : IsAO2 (n+n) C) (hout : C.output < n+n+C.size)
    (htrim : ∀ j : Fin C.size, 0 < (pins C).count (n+n+j.val))
    (hrep : Represents (fun i j : Fin n => decide (i≠j)) C)
    (B : Finset (Fin n)) (hB : 2 ≤ B.card)
    (hsig : ∀ i ∈ B, ∀ j ∈ B,
      (((Finset.range C.size).filter (fun k => 2 ≤ (pins C).count (n+n+k))).filter
        (fun k => (C.wires (oneEach i i)).getD (n+n+k) false = true)) =
      (((Finset.range C.size).filter (fun k => 2 ≤ (pins C).count (n+n+k))).filter
        (fun k => (C.wires (oneEach j j)).getD (n+n+k) false = true))) :
    ∃ e : Expr (n+n+C.size),
      (∀ v, eocc e v ≤ (pins C).count v.val) ∧
      (∀ v, n+n ≤ v.val → eocc e v = 0) ∧
      (∀ i ∈ B, eeval e (dupInput (fun k => decide (k=i))) = false) ∧
      (∀ i ∈ B, ∀ j ∈ B, i≠j →
        eeval e (dupInput (fun k => decide (k=i ∨ k=j))) = true) := by
  classical
  have hbne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i₀, hi₀⟩ := hbne
  let N := n+n+C.size
  let out : Fin N := ⟨C.output, hout⟩
  let r : Fin C.size → Fin N → ℕ := fun j v => C.gates[j.val].inputs.count v.val
  have hbgt (v : Fin N) : pbudget out r 0 v = (pins C).count v.val := by
    simp only [pbudget, Nat.zero_le, if_true]
    rw [show (∑ j : Fin C.size, r j v) = (C.gates.flatMap Gate.inputs).count v.val from
      count_gates C.gates v.val]
    simp [pins, out, List.count_append, List.count_cons, Fin.ext_iff, Nat.add_comm]
  have hg : ∀ j : Fin C.size, ∃ (o : Op) (a b : Fin N),
      C.gates[j.val].inputs = [a.val,b.val] ∧
      C.gates[j.val].op = (match o with | .and => GateOp.and | .or => GateOp.or) ∧
      a.val < n+n+j.val ∧ b.val < n+n+j.val := by
    intro j
    have hj : j.val < C.gates.length := j.isLt
    have hlen := hAO.2.2 C.gates[j.val] (List.getElem_mem hj)
    obtain ⟨a,b,hab⟩ := List.length_eq_two.mp hlen
    have hback : ∀ a ∈ C.gates[j.val].inputs, a < n+n+j.val := by
      intro a ha
      apply hAO.2.1 j.val hj a
      unfold PEqualNP.MetaComplexity.NestedCover.gateAt
      rw [List.getD_eq_getElem _ _ hj]
      exact ha
    have ha := hback a (by simp [hab])
    have hb := hback b (by simp [hab])
    rcases hAO.1 C.gates[j.val] (List.getElem_mem hj) with hop | hop
    · exact ⟨.and, ⟨a, by dsimp [N]; omega⟩, ⟨b, by dsimp [N]; omega⟩, hab, hop, ha, hb⟩
    · exact ⟨.or, ⟨a, by dsimp [N]; omega⟩, ⟨b, by dsimp [N]; omega⟩, hab, hop, ha, hb⟩
  choose op a b hab hop ha hb using hg
  let body : Fin C.size → Expr N := fun j =>
    eop (op j) (.inr (.leaf (a j))) (.inr (.leaf (b j)))
  let W : List Bool → Fin N → Bool := fun X v => (C.wires X).getD v.val false
  let D : Set (Fin N → Bool) := {ρ | ∃ i ∈ B, ρ = W (oneEach i i)}
  let P : Set (Fin N → Bool) := {ρ | ∃ i ∈ B, ∃ j ∈ B, i≠j ∧
    ρ = W (input (fun k => decide (k=i ∨ k=j)))}
  let sig : Fin C.size → Bool := fun j => W (oneEach i₀ i₀) ⟨n+n+j.val, by dsimp [N]; omega⟩
  have body_count : ∀ j v, eocc (body j) v ≤ r j v := by
    intro j v
    apply (eocc_eop_le _ _ _ _).trans
    change [a j].count v + [b j].count v ≤ r j v
    rw [← List.count_append]
    change [a j, b j].count v ≤ r j v
    rw [← List.count_map_of_injective [a j, b j] Fin.val Fin.val_injective v]
    simp [r, hab j]
  have body_support : ∀ j v, n+n+j.val ≤ v.val → eocc (body j) v = 0 := by
    intro j v hv
    have hav : a j ≠ v := by intro h; have := ha j; rw [h] at this; omega
    have hbv : b j ≠ v := by intro h; have := hb j; rw [h] at this; omega
    have h := eocc_eop_le (op j) (.inr (.leaf (a j))) (.inr (.leaf (b j))) v
    change eocc (body j) v = 0
    have hz : eocc (.inr (Formula.leaf (a j))) v + eocc (.inr (Formula.leaf (b j))) v = 0 := by
      simp [eocc, Formula.leaves, hav, hbv]
    change eocc (body j) v ≤ _ at h
    omega
  have body_wire (j : Fin C.size) (X : List Bool) (hX : X.length = n+n) :
      eeval (body j) (W X) = W X ⟨n+n+j.val, by dsimp [N]; omega⟩ := by
    change Fin C.gates.length at j
    have hv := gval C (n+n) hAO.2.1 X hX j.val j.isLt
    dsimp [W]
    rw [hv, hab j, hop j]
    dsimp [body]
    rw [eeval_eop]
    cases op j <;> simp [eeval, Formula.eval, GateOp.eval]
  have body_eval : ∀ j ρ, ρ ∈ D ∪ P →
      eeval (body j) ρ = ρ ⟨n+n+j.val, by dsimp [N]; omega⟩ := by
    intro j ρ hρ
    rcases hρ with hρ | hρ
    · obtain ⟨i, hi, rfl⟩ := hρ
      exact body_wire j _ (oe_len i i)
    · obtain ⟨i, hi, k, hk, hik, rfl⟩ := hρ
      exact body_wire j _ (input_length _)
  have diag : ∀ j ρ, ρ ∈ D →
      2 ≤ pbudget out r 0 ⟨n+n+j.val, by dsimp [N]; omega⟩ →
      ρ ⟨n+n+j.val, by dsimp [N]; omega⟩ = sig j := by
    intro j ρ hρ hcount
    obtain ⟨i, hi, rfl⟩ := hρ
    rw [hbgt] at hcount
    have heq := hsig i hi i₀ hi₀
    have hmem : j.val ∈ (Finset.range C.size).filter (fun k => 2 ≤ (pins C).count (n+n+k)) := by
      simp [j.isLt, hcount]
    have ht : W (oneEach i i) ⟨n+n+j.val, by dsimp [N]; omega⟩ = true ↔ sig j = true := by
      have := Finset.ext_iff.mp heq j.val
      simpa only [Finset.mem_filter, hmem, true_and, W, sig] using this
    cases h₁ : W (oneEach i i) ⟨n+n+j.val, by dsimp [N]; omega⟩ <;>
      cases h₂ : sig j <;> simp_all
  have pos : ∀ j ρ, ρ ∈ P →
      2 ≤ pbudget out r 0 ⟨n+n+j.val, by dsimp [N]; omega⟩ → sig j = true →
      ρ ⟨n+n+j.val, by dsimp [N]; omega⟩ = true := by
    intro k ρ hρ hcount hsigtrue
    obtain ⟨i, hi, j, hj, hij, rfl⟩ := hρ
    have hd := diag k (W (oneEach i i)) ⟨i, hi, rfl⟩ hcount
    rw [hsigtrue] at hd
    apply mono C hAO.1 (oneEach i i) (input (fun k => decide (k=i ∨ k=j)))
      (by simp [oe_len, input_length]) _ (n+n+k.val) hd
    intro w hw
    rw [← singleton_input i] at hw
    exact input_mono _ _ (by intro t ht; simp only [decide_eq_true_eq] at ht ⊢; exact Or.inl ht) w hw
  obtain ⟨e, hecount, hesupp, heD, heP⟩ :=
    extract_forest out r body sig D P body_count body_support body_eval diag pos
  have transfer (x : Fin n → Bool) : eeval e (W (input x)) = eeval e (dupInput x) := by
    apply eval_support
    intro v hv
    have hvin : v.val < n+n := by
      by_contra hh
      exact hv (hesupp v (by omega))
    dsimp [W]
    change (C.gates.foldl stp (input x)).getD v.val false = _
    rw [pre _ _ _ (by rw [input_length]; exact hvin)]
    exact input_get x v hvin
  refine ⟨e, ?_, hesupp, ?_, ?_⟩
  · intro v
    simpa only [hbgt] using hecount v
  · intro i hi
    have hd := heD (W (oneEach i i)) ⟨i, hi, rfl⟩
    have heval : W (oneEach i i) out = false := by
      exact (hrep i i).trans (by simp)
    rw [heval] at hd
    rw [← transfer (fun k => decide (k=i)), singleton_input]
    exact hd
  · intro i hi j hj hij
    have houttrue : W (input (fun k => decide (k=i ∨ k=j))) out = true := by
      apply mono C hAO.1 (oneEach i j) (input (fun k => decide (k=i ∨ k=j)))
        (by simp [oe_len, input_length]) (pair_dominates i j) C.output
      exact (hrep i j).trans (by simp [hij])
    rw [← transfer (fun k => decide (k=i ∨ k=j))]
    exact heP _ ⟨i, hi, j, hj, hij, rfl⟩ houttrue



open PEqualNP.ReadOnceFormula

-- Append after the expression helpers and dupInput.
def trMask {n : ℕ} (B : Finset (Fin n)) (x : Fin n → Bool) (i : Fin n) : Bool :=
  if i ∈ B then x i else false

def trSub {n s : ℕ} (B : Finset (Fin n)) (v : Fin (n+n+s)) : Expr n :=
  if h : v.val < n then
    if (⟨v.val, h⟩ : Fin n) ∈ B then .inr (.leaf ⟨v.val, h⟩) else .inl false
  else if h : v.val < n+n then
    if (⟨v.val-n, by omega⟩ : Fin n) ∈ B then
      .inr (.leaf ⟨v.val-n, by omega⟩) else .inl false
  else .inl false

lemma trSub_eval {n s : ℕ} (B : Finset (Fin n)) (x : Fin n → Bool)
    (v : Fin (n+n+s)) :
    eeval (trSub B v) x = dupInput (trMask B x) v := by
  unfold trSub dupInput trMask
  split_ifs <;> rfl

lemma tr_dup_mono {n s : ℕ} (B : Finset (Fin n)) (x y : Fin n → Bool)
    (h : ∀ i ∈ B, x i = true → y i = true) (v : Fin (n+n+s)) :
    dupInput (trMask B x) v = true → dupInput (trMask B y) v = true := by
  unfold dupInput trMask
  split_ifs <;> simp_all

lemma trSub_occ {n s : ℕ} (B : Finset (Fin n)) (v : Fin (n+n+s)) (i : Fin n) :
    eocc (trSub B v) i =
      if i ∈ B then
        (if v = (⟨i.val, by omega⟩ : Fin (n+n+s)) then 1 else 0) +
        (if v = (⟨n+i.val, by omega⟩ : Fin (n+n+s)) then 1 else 0)
      else 0 := by
  classical
  by_cases hv : v.val < n
  · let j : Fin n := ⟨v.val, hv⟩
    have hr : v = (⟨j.val, by omega⟩ : Fin (n+n+s)) := rfl
    have hncol : v ≠ (⟨n+i.val, by omega⟩ : Fin (n+n+s)) := by
      intro he
      have hvEq : v.val = n+i.val := congrArg Fin.val he
      omega
    by_cases hj : j = i
    · subst i
      by_cases hbj : j ∈ B <;>
        simp [trSub, hv, j, hbj, eocc, Formula.leaves, Fin.ext_iff, hncol]
    · have hnr : v ≠ (⟨i.val, by omega⟩ : Fin (n+n+s)) := by
        intro he
        apply hj
        apply Fin.ext
        change v.val = i.val
        exact congrArg Fin.val he
      by_cases hb : j ∈ B
      · simp [trSub, hv, j, hb, eocc, Formula.leaves, hj, hnr, hncol]
      · simp [trSub, hv, j, hb, eocc, hnr, hncol]
  · by_cases hv' : v.val < n+n
    · let j : Fin n := ⟨v.val-n, by omega⟩
      have hc : v = (⟨n+j.val, by omega⟩ : Fin (n+n+s)) := by
        apply Fin.ext
        dsimp [j]
        omega
      have hnrow : v ≠ (⟨i.val, by omega⟩ : Fin (n+n+s)) := by
        intro he
        have hvEq : v.val = i.val := congrArg Fin.val he
        omega
      by_cases hj : j = i
      · subst i
        have hEq : n+(v.val-n) = v.val := by omega
        by_cases hbj : j ∈ B <;>
          simp [trSub, hv, hv', j, hbj, eocc, Formula.leaves, Fin.ext_iff, hnrow, hEq]
      · have hnc : v ≠ (⟨n+i.val, by omega⟩ : Fin (n+n+s)) := by
          intro he
          apply hj
          apply Fin.ext
          have hvEq : v.val = n+i.val := congrArg Fin.val he
          dsimp [j]
          omega
        by_cases hb : j ∈ B
        · simp [trSub, hv, hv', j, hb, eocc, Formula.leaves, hj, hnrow, hnc]
        · simp [trSub, hv, hv', j, hb, eocc, hnrow, hnc]
    · have hnr : v ≠ (⟨i.val, by omega⟩ : Fin (n+n+s)) := by
        intro he
        have hvEq : v.val = i.val := congrArg Fin.val he
        omega
      have hnc : v ≠ (⟨n+i.val, by omega⟩ : Fin (n+n+s)) := by
        intro he
        have hvEq : v.val = n+i.val := congrArg Fin.val he
        omega
      simp [trSub, hv, hv', eocc, hnr, hnc]

 theorem restrict_threshold {n s : ℕ} (hn : 2 ≤ n) (B : Finset (Fin n))
    (hB : 2 ≤ B.card) (e : Expr (n+n+s)) (r : Fin (n+n+s) → ℕ)
    (hc : ∀ v, eocc e v ≤ r v)
    (hs : ∀ v, n+n ≤ v.val → eocc e v = 0)
    (hd : ∀ i ∈ B, eeval e (dupInput (fun k => decide (k=i))) = false)
    (hp : ∀ i ∈ B, ∀ j ∈ B, i ≠ j →
      eeval e (dupInput (fun k => decide (k=i ∨ k=j))) = true) :
    ∃ phi : Formula n,
      (∀ x, phi.eval x = decide (2 ≤ (B.filter (fun i => x i = true)).card)) ∧
      ∀ i : Fin n, phi.leaves.count i ≤
        if i ∈ B then r ⟨i.val, by omega⟩ + r ⟨n+i.val, by omega⟩ else 0 := by
  classical
  let t : Expr n := esubst e (trSub B)
  have ht (x : Fin n → Bool) : eeval t x = eeval e (dupInput (trMask B x)) := by
    rw [show t = esubst e (trSub B) from rfl, eeval_esubst]
    congr 1
    funext v
    exact trSub_eval B x v
  have hcount (i : Fin n) : eocc t i ≤
      if i ∈ B then r ⟨i.val, by omega⟩ + r ⟨n+i.val, by omega⟩ else 0 := by
    have hh := eocc_esubst_le e (trSub B) i
    change eocc t i ≤ _ at hh
    by_cases hi : i ∈ B
    · simp only [trSub_occ, hi, if_true, Nat.mul_add] at hh
      have hsum : (∑ v : Fin (n+n+s),
          (eocc e v * (if v = (⟨i.val, by omega⟩ : Fin (n+n+s)) then 1 else 0) +
          eocc e v * (if v = (⟨n+i.val, by omega⟩ : Fin (n+n+s)) then 1 else 0))) =
          eocc e ⟨i.val, by omega⟩ + eocc e ⟨n+i.val, by omega⟩ := by
        simp [Finset.sum_add_distrib, mul_ite]
      rw [hsum] at hh
      simpa only [hi, if_true] using hh.trans (Nat.add_le_add (hc _) (hc _))
    · simpa [trSub_occ, hi] using hh
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < B.card by omega)
  have hsingle (i : Fin n) (hi : i ∈ B) :
      eeval t (fun k => decide (k=i)) = false := by
    rw [ht]
    have hm : trMask B (fun k => decide (k=i)) = (fun k => decide (k=i)) := by
      funext k
      by_cases hk : k ∈ B
      · simp [trMask, hk]
      · have hki : k ≠ i := by intro he; subst k; exact hk hi
        simp [trMask, hk, hki]
    rw [hm]
    exact hd i hi
  have hpair (i : Fin n) (hi : i ∈ B) (j : Fin n) (hj : j ∈ B) (hij : i ≠ j) :
      eeval t (fun k => decide (k=i ∨ k=j)) = true := by
    rw [ht]
    have hm : trMask B (fun k => decide (k=i ∨ k=j)) =
        (fun k => decide (k=i ∨ k=j)) := by
      funext k
      by_cases hk : k ∈ B
      · simp [trMask, hk]
      · have hki : k ≠ i := by intro he; subst k; exact hk hi
        have hkj : k ≠ j := by intro he; subst k; exact hk hj
        simp [trMask, hk, hki, hkj]
    rw [hm]
    exact hp i hi j hj hij
  have hsem (x : Fin n → Bool) :
      eeval t x = decide (2 ≤ (B.filter (fun i => x i = true)).card) := by
    let A := B.filter (fun i => x i = true)
    by_cases hA : 2 ≤ A.card
    · obtain ⟨i, hi, j, hj, hij⟩ :=
        Finset.one_lt_card.mp (show 1 < A.card by omega)
      have hi' := Finset.mem_filter.mp hi
      have hj' := Finset.mem_filter.mp hj
      have hh : eeval t x = true := by
        rw [ht]
        apply eeval_mono e _ _ (tr_dup_mono B _ x ?_)
          (show eeval e (dupInput (trMask B (fun k => decide (k=i ∨ k=j)))) = true by
            rw [← ht]; exact hpair i hi'.1 j hj'.1 hij)
        intro k hk hki
        have hkij : k=i ∨ k=j := of_decide_eq_true hki
        rcases hkij with rfl | rfl
        · exact hi'.2
        · exact hj'.2
      simpa only [show (B.filter (fun i => x i = true)).card = A.card from rfl,
        hA, decide_true] using hh
    · have hsmall : A.card ≤ 1 := by omega
      have hupper : ∃ i ∈ B, ∀ k ∈ B, x k = true → k=i := by
        by_cases hne : A.Nonempty
        · obtain ⟨i, hi⟩ := hne
          refine ⟨i, (Finset.mem_filter.mp hi).1, ?_⟩
          intro k hk hx
          exact Finset.card_le_one.mp hsmall k (Finset.mem_filter.mpr ⟨hk, hx⟩) i hi
        · refine ⟨a, ha, ?_⟩
          intro k hk hx
          exact False.elim (hne ⟨k, Finset.mem_filter.mpr ⟨hk, hx⟩⟩)
      obtain ⟨i, hi, hupper⟩ := hupper
      have hh : eeval t x = false := by
        cases hv : eeval t x with
        | false => rfl
        | true =>
          have htrue : eeval t (fun k => decide (k=i)) = true := by
            rw [ht] at hv ⊢
            exact eeval_mono e _ _ (tr_dup_mono B x _ (by
              intro k hk hx
              simpa using hupper k hk hx)) hv
          rw [hsingle i hi] at htrue
          contradiction
      simpa only [show (B.filter (fun i => x i = true)).card = A.card from rfl,
        hA, decide_false] using hh
  cases htcase : t with
  | inl c =>
    have h0 := hsingle a ha
    have h1 := hpair a ha b hb hab
    rw [htcase] at h0 h1
    simp only [eeval] at h0 h1
    exact False.elim (Bool.false_ne_true (h0.symm.trans h1))
  | inr phi =>
    refine ⟨phi, ?_, ?_⟩
    · intro x
      simpa only [htcase, eeval] using hsem x
    · intro i
      simpa only [htcase, eocc] using hcount i


end PEqualNP.Outside.L_lib_2469

theorem PEqualNP.Outside.L_lib_2469 :
let pins := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.flatMap (fun g => g.inputs) ++ [C.output]
∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), 2 ≤ n →
  PEqualNP.TopForm.IsAO2 (n+n) C → C.output < n+n+C.size →
  (∀ j : Fin C.size, 0 < (pins C).count (n+n+j.val)) →
  PEqualNP.Represents.Represents (fun (i j : Fin n) => decide (i ≠ j)) C →
  let forks := (Finset.range C.size).filter (fun j => 2 ≤ (pins C).count (n+n+j))
  let sig := fun (i : Fin n) => forks.filter (fun j =>
    (C.wires (PEqualNP.Represents.oneEach i i)).getD (n+n+j) false = true)
  ∀ B : Finset (Fin n), 2 ≤ B.card →
    (∀ i ∈ B, ∀ j ∈ B, sig i = sig j) →
    ∃ D : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.TopForm.IsAO2 n D ∧ D.output < n+D.size ∧
      (∀ j : Fin D.size, (pins D).count (n+j.val) = 1) ∧
      (∀ x : Fin n → Bool, D.eval (List.ofFn x) =
        decide (2 ≤ (B.filter (fun i => x i = true)).card)) ∧
      ∀ i : Fin n, (pins D).count i.val ≤
        (if i ∈ B then (pins C).count i.val + (pins C).count (n+i.val) else 0) := by
  dsimp only
  intro n C hn hAO hout htrim hrep
  intro B hB hsig
  obtain ⟨e, hc, hs, hd, hp⟩ :=
    PEqualNP.Outside.L_lib_2469.circuit_forest n C hn hAO hout htrim hrep B hB hsig
  obtain ⟨phi, hphi, hleaves⟩ :=
    PEqualNP.Outside.L_lib_2469.restrict_threshold hn B hB e
      (fun v => (C.gates.flatMap PEqualNP.CircuitLowerBounds.Gate.inputs ++ [C.output]).count v.val)
      hc hs hd hp
  obtain ⟨hmodel, hbound, hinternal, heval, hinput⟩ :=
    PEqualNP.Outside.L_lib_2469.compileFormula_spec phi
  refine ⟨PEqualNP.Outside.L_lib_2469.compileFormula phi,
    hmodel, hbound, hinternal, ?_, ?_⟩
  · intro x
    rw [heval, hphi]
  · intro i
    rw [hinput]
    exact hleaves i
