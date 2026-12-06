import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60470_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

noncomputable section
local instance (priority := 2000) cdec (P : Prop) : Decidable P := Classical.propDecidable P
variable {n : ℕ}

def cpl (x : Finset (Fin n)) : Finset (Fin n) := Finset.univ \ x
def Fs (n : ℕ) : Finset (Finset (Fin n) → Bool) :=
  Finset.univ.filter (fun f : Finset (Fin n) → Bool => ∀ x, f (cpl x) = !(f x))
def bit (i : Fin n) (x : Finset (Fin n)) : Bool := decide (i ∈ x)
def neg (i : Fin n) (x : Finset (Fin n)) : Bool := !(bit i x)
def raw (n : ℕ) : Finset (Finset (Fin n) → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
def Lof (S : Finset (Fin n)) : List (Finset (Fin n) → Bool) := (raw n ∪ S.image neg).toList
def protects (i : Fin n) (k : Nat) (w : Finset (Fin n) → Nat) : Prop :=
    ∀ lost : Finset (Fin n) → Nat, (∑ x, lost x) < k → ∀ (S : Finset (Fin n)) (p : Nat),
      (Finset.univ.erase i) ⊆ S →
      (let L := Lof S
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ target : Fin n, ∃ j < L.length+C.size,
          ∀ x : Finset (Fin n), lost x < w x → (C.wires (L.map (fun g => g x))).getD j false = neg target x) ↔
        S = Finset.univ)
def flip (i : Fin n) (x : Finset (Fin n)) : Finset (Fin n) := if i ∈ x then x.erase i else insert i x
def wt (t : Nat) (z : Finset (Fin n)) (f : Finset (Fin n) → Bool) (x : Finset (Fin n)) : ℕ :=
    if x = z ∨ x = cpl z then t else t/2 + (if f x then 1 else 0)
def margin (v : Finset (Fin n) → Nat) (i : Fin n) : ℕ :=
    ∑ x ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun x => i ∉ x), min (v x) (v (flip i x))
def Kset (J : Finset (Fin n)) : Finset (Fin n) := Finset.univ \ J
def Vset (J : Finset (Fin n)) (a : Fin n) : Finset (Finset (Fin n)) := ((Kset J).erase a).powerset
def rep (J : Finset (Fin n)) (a : Fin n) (x : Finset (Fin n)) : Finset (Fin n) :=
  if a ∈ x then Kset J \ x else x ∩ Kset J
def phase (J A : Finset (Fin n)) (a : Fin n) (P : Finset (Finset (Fin n))) (x : Finset (Fin n)) : Bool :=
  xor (decide (rep J a x ∈ P)) (decide (a ∈ x ∧ A.card % 2 = 0))
def par (A x : Finset (Fin n)) : Bool := decide ((x ∩ A).card % 2 = 1)
def lift (J A : Finset (Fin n)) (a : Fin n) (P : Finset (Finset (Fin n))) (x : Finset (Fin n)) : Bool :=
  xor (phase J A a P x) (par A x)
def loss (t : ℕ) (z : Finset (Fin n)) (f : Finset (Fin n) → Bool) (i : Fin n) : ℕ :=
  t * 2^(n-2) - margin (wt t z f) i
def fixed (J A : Finset (Fin n)) (t : ℕ) (f : Finset (Fin n) → Bool) : Prop :=
  ∀ i ∈ J, loss t ∅ f i = if i ∈ A then 2^(n-2)-1 else 0
def change (J A : Finset (Fin n)) (a : Fin n) (P : Finset (Finset (Fin n))) (x : Finset (Fin n)) (i : Fin n) : Prop :=
  phase J A a P x ≠ phase J A a P (flip i x)
def chB (J A : Finset (Fin n)) (a : Fin n) (P : Finset (Finset (Fin n))) (x : Finset (Fin n)) (i : Fin n) : ℕ :=
  if change J A a P x i then 1 else 0
def VcardCh (J A : Finset (Fin n)) (a : Fin n) (P : Finset (Finset (Fin n))) (i : Fin n) : ℕ :=
  ((Vset J a).filter (fun y => change J A a P y i)).card
theorem VcardCh_eq (J A : Finset (Fin n)) (a : Fin n) (P : Finset (Finset (Fin n))) (i : Fin n) :
    VcardCh J A a P i = ∑ y ∈ Vset J a, chB J A a P y i := by
  unfold VcardCh chB; rw [Finset.card_filter]
end

section P1
variable {n : ℕ}

def ev (w : List Bool) (gs : List Gate) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem ev_append (w : List Bool) (gs hs : List Gate) : ev w (gs ++ hs) = ev (ev w gs) hs := by
  simp [ev, List.foldl_append]

theorem ev_cons (w : List Bool) (g : Gate) (gs : List Gate) :
    ev w (g :: gs) = ev (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) gs := rfl

theorem ev_single (w : List Bool) (g : Gate) :
    ev w [g] = w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)] := rfl

theorem ev_prefix (w : List Bool) (gs : List Gate) : ∃ r, ev w gs = w ++ r := by
  induction gs generalizing w with
  | nil => exact ⟨[], by simp [ev]⟩
  | cons g gs ih =>
    obtain ⟨r, hr⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    exact ⟨_ :: r, by rw [ev_cons, hr, List.append_assoc]; rfl⟩

theorem ev_length (w : List Bool) (gs : List Gate) : (ev w gs).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [ev]
  | cons g gs ih => rw [ev_cons, ih]; simp; omega

theorem ev_getD_lt (w : List Bool) (gs : List Gate) (k : ℕ) (h : k < w.length) :
    (ev w gs).getD k false = w.getD k false := by
  obtain ⟨r, hr⟩ := ev_prefix w gs
  rw [hr, List.getD_append _ _ _ _ h]

inductive Fm where
  | lit (k : ℕ)
  | tt
  | ff
  | conj (a b : Fm)
  | disj (a b : Fm)

def Fm.eval (w : List Bool) : Fm → Bool
  | .lit k => w.getD k false
  | .tt => true
  | .ff => false
  | .conj a b => a.eval w && b.eval w
  | .disj a b => a.eval w || b.eval w

def Fm.lt (m : ℕ) : Fm → Prop
  | .lit k => k < m
  | .tt => True
  | .ff => True
  | .conj a b => a.lt m ∧ b.lt m
  | .disj a b => a.lt m ∧ b.lt m

theorem Fm.lt_mono {m m' : ℕ} (h : m ≤ m') : ∀ f : Fm, f.lt m → f.lt m'
  | .lit k, hf => by simp [Fm.lt] at *; omega
  | .tt, _ => trivial
  | .ff, _ => trivial
  | .conj a b, hf => ⟨a.lt_mono h hf.1, b.lt_mono h hf.2⟩
  | .disj a b, hf => ⟨a.lt_mono h hf.1, b.lt_mono h hf.2⟩

theorem Fm.eval_congr {m : ℕ} {u v : List Bool} (huv : ∀ k < m, u.getD k false = v.getD k false) :
    ∀ f : Fm, f.lt m → f.eval u = f.eval v
  | .lit k, hf => huv k hf
  | .tt, _ => rfl
  | .ff, _ => rfl
  | .conj a b, hf => by simp [Fm.eval, a.eval_congr huv hf.1, b.eval_congr huv hf.2]
  | .disj a b, hf => by simp [Fm.eval, a.eval_congr huv hf.1, b.eval_congr huv hf.2]

def comp : Fm → ℕ → List Gate
  | .lit k, _ => [⟨.and, [k]⟩]
  | .tt, _ => [⟨.and, []⟩]
  | .ff, _ => [⟨.or, []⟩]
  | .conj a b, base => comp a base ++ comp b (base + (comp a base).length) ++
      [⟨.and, [base + (comp a base).length - 1,
        base + (comp a base).length + (comp b (base + (comp a base).length)).length - 1]⟩]
  | .disj a b, base => comp a base ++ comp b (base + (comp a base).length) ++
      [⟨.or, [base + (comp a base).length - 1,
        base + (comp a base).length + (comp b (base + (comp a base).length)).length - 1]⟩]

theorem comp_pos (f : Fm) (b : ℕ) : 0 < (comp f b).length := by
  cases f <;> simp [comp]

theorem comp_mono : ∀ (f : Fm) (b : ℕ), ∀ g ∈ comp f b,
    (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2
  | .lit k, b => by simp [comp]
  | .tt, b => by simp [comp]
  | .ff, b => by simp [comp]
  | .conj x y, b => by
      intro g hg
      simp only [comp, List.mem_append, List.mem_singleton] at hg
      rcases hg with (hg | hg) | hg
      · exact comp_mono x b g hg
      · exact comp_mono y _ g hg
      · subst hg; simp
  | .disj x y, b => by
      intro g hg
      simp only [comp, List.mem_append, List.mem_singleton] at hg
      rcases hg with (hg | hg) | hg
      · exact comp_mono x b g hg
      · exact comp_mono y _ g hg
      · subst hg; simp

theorem comp_eval : ∀ (f : Fm) (base : ℕ) (w : List Bool), w.length = base → f.lt base →
    (ev w (comp f base)).getD (base + (comp f base).length - 1) false = f.eval w
  | .lit k, base, w, hw, hf => by
      simp only [comp, ev_single, List.length_singleton]
      rw [List.getD_append_right _ _ _ _ (by omega)]
      simp [GateOp.eval, Fm.eval, hw]
  | .tt, base, w, hw, hf => by
      simp only [comp, ev_single, List.length_singleton]
      rw [List.getD_append_right _ _ _ _ (by omega)]
      simp [GateOp.eval, Fm.eval, hw]
  | .ff, base, w, hw, hf => by
      simp only [comp, ev_single, List.length_singleton]
      rw [List.getD_append_right _ _ _ _ (by omega)]
      simp [GateOp.eval, Fm.eval, hw]
  | .conj x y, base, w, hw, hf => by
      have hx := comp_eval x base w hw hf.1
      have hpx := comp_pos x base
      set la := (comp x base).length with hla
      have hlx : (ev w (comp x base)).length = base + la := by rw [ev_length, hw]
      have hy := comp_eval y (base + la) (ev w (comp x base)) hlx (Fm.lt_mono (by omega) _ hf.2)
      have hpy := comp_pos y (base + la)
      set lb := (comp y (base + la)).length with hlb
      have hly : (ev (ev w (comp x base)) (comp y (base + la))).length = base + la + lb := by
        rw [ev_length, hlx]
      have hy' : y.eval (ev w (comp x base)) = y.eval w :=
        Fm.eval_congr (m := base) (fun k hk => ev_getD_lt _ _ _ (by omega)) _ hf.2
      simp only [comp, ev_append, ev_single, List.length_append, List.length_singleton]
      rw [← hla, ← hlb, List.getD_append_right _ _ _ _ (by omega), hly]
      simp only [Nat.add_sub_cancel, show base + (la + lb + 1) - 1 - (base + la + lb) = 0 by omega]
      simp only [List.getD_cons_zero, List.map_cons, List.map_nil, GateOp.eval, List.all_cons,
        List.all_nil, Bool.and_true, id, Fm.eval]
      rw [ev_getD_lt _ _ _ (by omega), hx, hy, hy']
  | .disj x y, base, w, hw, hf => by
      have hx := comp_eval x base w hw hf.1
      have hpx := comp_pos x base
      set la := (comp x base).length with hla
      have hlx : (ev w (comp x base)).length = base + la := by rw [ev_length, hw]
      have hy := comp_eval y (base + la) (ev w (comp x base)) hlx (Fm.lt_mono (by omega) _ hf.2)
      have hpy := comp_pos y (base + la)
      set lb := (comp y (base + la)).length with hlb
      have hly : (ev (ev w (comp x base)) (comp y (base + la))).length = base + la + lb := by
        rw [ev_length, hlx]
      have hy' : y.eval (ev w (comp x base)) = y.eval w :=
        Fm.eval_congr (m := base) (fun k hk => ev_getD_lt _ _ _ (by omega)) _ hf.2
      simp only [comp, ev_append, ev_single, List.length_append, List.length_singleton]
      rw [← hla, ← hlb, List.getD_append_right _ _ _ _ (by omega), hly]
      simp only [Nat.add_sub_cancel, show base + (la + lb + 1) - 1 - (base + la + lb) = 0 by omega]
      simp only [List.getD_cons_zero, List.map_cons, List.map_nil, GateOp.eval, List.any_cons,
        List.any_nil, Bool.or_false, id, Fm.eval]
      rw [ev_getD_lt _ _ _ (by omega), hx, hy, hy']

def RB (base : ℕ) (gs : List Gate) : Prop :=
  ∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < base + j

theorem RB_append {b : ℕ} {gs hs : List Gate} (h1 : RB b gs) (h2 : RB (b + gs.length) hs) :
    RB b (gs ++ hs) := by
  intro j hj i hi
  by_cases hjl : j < gs.length
  · rw [List.getD_append _ _ _ _ hjl] at hi
    exact h1 j hjl i hi
  · rw [List.getD_append_right _ _ _ _ (by omega)] at hi
    have := h2 (j - gs.length) (by simp at hj; omega) i hi
    omega

theorem RB_single {b : ℕ} {g : Gate} (h : ∀ i ∈ g.inputs, i < b) : RB b [g] := by
  intro j hj i hi
  simp at hj; subst hj; simp at hi; have := h i hi; omega

theorem comp_RB : ∀ (f : Fm) (b : ℕ), f.lt b → RB b (comp f b)
  | .lit k, b, hf => RB_single (by simp [Fm.lt] at hf ⊢; exact hf)
  | .tt, b, _ => RB_single (by simp)
  | .ff, b, _ => RB_single (by simp)
  | .conj x y, b, hf => by
      have hpx := comp_pos x b
      have hpy := comp_pos y (b + (comp x b).length)
      refine RB_append (RB_append (comp_RB x b hf.1) (comp_RB y _ (Fm.lt_mono (by omega) _ hf.2))) ?_
      apply RB_single; simp; omega
  | .disj x y, b, hf => by
      have hpx := comp_pos x b
      have hpy := comp_pos y (b + (comp x b).length)
      refine RB_append (RB_append (comp_RB x b hf.1) (comp_RB y _ (Fm.lt_mono (by omega) _ hf.2))) ?_
      apply RB_single; simp; omega

def LeL (u v : List Bool) : Prop := u.length = v.length ∧ ∀ k, u.getD k false = true → v.getD k false = true

theorem ev_mono : ∀ (gs : List Gate), (∀ g ∈ gs, g.op = .and ∨ g.op = .or) →
    ∀ u v : List Bool, LeL u v → LeL (ev u gs) (ev v gs)
  | [], _, u, v, h => h
  | g :: gs, hg, u, v, h => by
      rw [ev_cons, ev_cons]
      apply ev_mono gs (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg'))
      have hx : g.op.eval (g.inputs.map fun i => u.getD i false) = true →
          g.op.eval (g.inputs.map fun i => v.getD i false) = true := by
        rcases hg g (List.mem_cons_self) with ho | ho <;> rw [ho] <;>
          simp [GateOp.eval, List.all_eq_true, List.any_eq_true]
        · exact fun hh i hi => h.2 i (hh i hi)
        · exact fun i hi hh => ⟨i, hi, h.2 i hh⟩
      refine ⟨by simp [h.1], fun k hk => ?_⟩
      by_cases hku : k < u.length
      · rw [List.getD_append _ _ _ _ hku] at hk
        rw [List.getD_append _ _ _ _ (by rw [← h.1]; exact hku)]
        exact h.2 k hk
      · rw [List.getD_append_right _ _ _ _ (by omega)] at hk
        rw [List.getD_append_right _ _ _ _ (by rw [← h.1]; omega), ← h.1]
        rcases hkk : k - u.length with _ | m
        · rw [hkk] at hk; simp at hk ⊢; exact hx hk
        · rw [hkk] at hk; simp at hk
end P1

section P1b
variable {n : ℕ}

theorem mem_flip (i j : Fin n) (x : Finset (Fin n)) :
    j ∈ flip i x ↔ (if j = i then i ∉ x else j ∈ x) := by
  unfold flip
  by_cases h : i ∈ x <;> by_cases hj : j = i <;> simp [h, hj]

theorem self_mem_flip (i : Fin n) (x : Finset (Fin n)) : i ∈ flip i x ↔ i ∉ x := by
  simp [mem_flip]

theorem flip_flip (i : Fin n) (x : Finset (Fin n)) : flip i (flip i x) = x := by
  ext j; rw [mem_flip, mem_flip]; by_cases hj : j = i
  · subst hj; simp
  · simp [hj, mem_flip]

theorem sum_split_flip (g : Finset (Fin n) → ℕ) (i : Fin n) :
    ∑ x, g x = ∑ x ∈ Finset.univ.filter (fun x => i ∉ x), (g x + g (flip i x)) := by
  rw [Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => i ∉ x)]
  congr 1
  symm
  apply Finset.sum_nbij' (flip i) (flip i) <;> simp [self_mem_flip, flip_flip]

theorem margin_std (v : Finset (Fin n) → ℕ) (i : Fin n) :
    margin v i = ∑ x ∈ Finset.univ.filter (fun x => i ∉ x), min (v x) (v (flip i x)) := by
  unfold margin; congr 1; ext x; simp

theorem survive (v lost : Finset (Fin n) → ℕ) (i : Fin n) (h : (∑ x, lost x) < margin v i) :
    ∃ x, i ∉ x ∧ lost x < v x ∧ lost (flip i x) < v (flip i x) := by
  by_contra hc
  push_neg at hc
  have : margin v i ≤ ∑ x, lost x := by
    rw [margin_std, sum_split_flip lost i]
    apply Finset.sum_le_sum
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have h1 := min_le_left (v x) (v (flip i x))
    have h2 := min_le_right (v x) (v (flip i x))
    by_cases hl : lost x < v x
    · have := hc x hx hl; omega
    · omega
  omega

theorem kill (v : Finset (Fin n) → ℕ) (i : Fin n) :
    ∃ lost : Finset (Fin n) → ℕ, (∑ x, lost x) = margin v i ∧
      ∀ x, i ∉ x → ¬ (lost x < v x ∧ lost (flip i x) < v (flip i x)) := by
  classical
  refine ⟨fun y => if i ∈ y then (if v (flip i y) ≤ v y then 0 else v y)
      else (if v y ≤ v (flip i y) then v y else 0), ?_, ?_⟩
  · rw [margin_std, sum_split_flip _ i]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have h1 : i ∈ flip i x := (self_mem_flip i x).2 hx
    simp only [hx, h1, flip_flip, if_true, if_false]
    split_ifs <;> rw [min_def] <;> split_ifs <;> omega
  · intro x hx
    have h1 : i ∈ flip i x := (self_mem_flip i x).2 hx
    simp only [hx, h1, flip_flip, if_true, if_false]
    split_ifs <;> omega

def bigOr : List Fm → Fm
  | [] => .ff
  | f :: l => .disj f (bigOr l)

def bigAnd : List Fm → Fm
  | [] => .tt
  | f :: l => .conj f (bigAnd l)

theorem bigOr_eval (w : List Bool) : ∀ l : List Fm, (bigOr l).eval w = true ↔ ∃ f ∈ l, f.eval w = true
  | [] => by simp [bigOr, Fm.eval]
  | f :: l => by simp [bigOr, Fm.eval, bigOr_eval w l]

theorem bigAnd_eval (w : List Bool) : ∀ l : List Fm, (bigAnd l).eval w = true ↔ ∀ f ∈ l, f.eval w = true
  | [] => by simp [bigAnd, Fm.eval]
  | f :: l => by simp [bigAnd, Fm.eval, bigAnd_eval w l]

theorem bigOr_lt (m : ℕ) : ∀ l : List Fm, (∀ f ∈ l, f.lt m) → (bigOr l).lt m
  | [] => fun _ => trivial
  | f :: l => fun h => ⟨h f List.mem_cons_self, bigOr_lt m l (fun g hg => h g (List.mem_cons_of_mem _ hg))⟩

theorem bigAnd_lt (m : ℕ) : ∀ l : List Fm, (∀ f ∈ l, f.lt m) → (bigAnd l).lt m
  | [] => fun _ => trivial
  | f :: l => fun h => ⟨h f List.mem_cons_self, bigAnd_lt m l (fun g hg => h g (List.mem_cons_of_mem _ hg))⟩

theorem memL (S : Finset (Fin n)) (g : Finset (Fin n) → Bool) :
    g ∈ (Lof S) ↔
      (g = fun _ => false) ∨ (g = fun _ => true) ∨ (∃ j, bit j = g) ∨ ∃ j ∈ S, neg j = g := by
  unfold Lof; simp [raw, or_assoc]

theorem getD_idx (L : List (Finset (Fin n) → Bool)) (g : Finset (Fin n) → Bool) (hg : g ∈ L)
    (x : Finset (Fin n)) : (L.map (fun h => h x)).getD (L.idxOf g) false = g x := by
  have hl : L.idxOf g < L.length := List.idxOf_lt_length_iff.2 hg
  rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, List.getElem_idxOf]

theorem idx_lt (L : List (Finset (Fin n) → Bool)) (g : Finset (Fin n) → Bool) (hg : g ∈ L) :
    L.idxOf g < L.length := List.idxOf_lt_length_iff.2 hg

theorem wires_ev (C : Circuit) (x : List Bool) : C.wires x = ev x C.gates := rfl

theorem input_mono (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S) (x : Finset (Fin n)) (hx : i ∉ x) :
    LeL ((Lof S).map (fun g => g x))
      ((Lof S).map (fun g => g (flip i x))) := by
  refine ⟨by simp, fun k hk => ?_⟩
  set L := (Lof S)
  by_cases hkl : k < L.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hkl), List.getElem_map] at hk ⊢
    have hm : L[k] ∈ L := List.getElem_mem _
    rw [memL] at hm
    rcases hm with h | h | ⟨j, h⟩ | ⟨j, hj, h⟩
    · rw [h] at hk; simp at hk
    · rw [h]
    · rw [← h] at hk ⊢
      simp only [bit, decide_eq_true_eq] at hk ⊢
      rw [mem_flip]; split_ifs with hji
      · exact hx
      · exact hk
    · rw [← h] at hk ⊢
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      simp only [neg, bit, Bool.not_eq_true', decide_eq_false_iff_not] at hk ⊢
      rw [mem_flip, if_neg hji]; exact hk
  · rw [List.getD_eq_default _ _ (by simpa using hkl)] at hk; simp at hk

theorem no_circuit (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S) (x : Finset (Fin n)) (hx : i ∉ x)
    (C : Circuit) (hC : Monotone2 C) (j : ℕ)
    (h1 : (C.wires ((Lof S).map (fun g => g x))).getD j false = neg i x)
    (h2 : (C.wires ((Lof S).map (fun g => g (flip i x)))).getD j false =
      neg i (flip i x)) : False := by
  have hm := ev_mono C.gates (fun g hg => by
      have := (hC g hg).1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      exact this) _ _ (input_mono S i hi x hx)
  rw [wires_ev] at h1 h2
  have h3 := hm.2 j (by rw [h1]; simp [neg, bit, hx])
  rw [h2] at h3
  simp [neg, bit, self_mem_flip, hx] at h3

theorem exists_circ (S : Finset (Fin n)) (i : Fin n) (hS : ∀ j, j ≠ i → j ∈ S)
    (surv : Finset (Fin n) → Prop) (hno : ∀ x, i ∉ x → ¬ (surv x ∧ surv (flip i x))) :
    ∃ C : Circuit, Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (Lof S).length C ∧
      C.output < (Lof S).length + C.size ∧
      ∀ target : Fin n, ∃ j < (Lof S).length + C.size,
        ∀ x, surv x → (C.wires ((Lof S).map (fun g => g x))).getD j false =
          neg target x := by
  classical
  set L := (Lof S) with hL
  have hbit : ∀ j, bit j ∈ L := fun j => (memL S _).2 (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))
  have hneg : ∀ j, j ≠ i → neg j ∈ L := fun j hj =>
    (memL S _).2 (Or.inr (Or.inr (Or.inr ⟨j, hS j hj, rfl⟩)))
  let lit : Finset (Fin n) → Fin n → Fm := fun T j =>
    Fm.lit (if j ∈ T then L.idxOf (bit j) else L.idxOf (neg j))
  let φ : Fm := bigOr ((Finset.univ.filter (fun T => i ∉ T ∧ surv T)).toList.map
    (fun T => bigAnd ((Finset.univ.erase i).toList.map (lit T))))
  have hlt : φ.lt L.length := by
    apply bigOr_lt; intro f hf; simp only [List.mem_map] at hf
    obtain ⟨T, -, rfl⟩ := hf
    apply bigAnd_lt; intro f hf; simp only [List.mem_map, Finset.mem_toList, Finset.mem_erase] at hf
    obtain ⟨j, ⟨hj, -⟩, rfl⟩ := hf
    simp only [lit, Fm.lt]; split_ifs
    · exact idx_lt L _ (hbit j)
    · exact idx_lt L _ (hneg j hj)
  have hev : ∀ x, surv x → φ.eval (L.map (fun g => g x)) = neg i x := by
    intro x hx
    have key : φ.eval (L.map (fun g => g x)) = true ↔
        ∃ T, (i ∉ T ∧ surv T) ∧ ∀ j, j ≠ i → (j ∈ T ↔ j ∈ x) := by
      simp only [φ, bigOr_eval, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨f, ⟨T, hT, rfl⟩, hf⟩
        refine ⟨T, hT, fun j hj => ?_⟩
        rw [bigAnd_eval] at hf
        have := hf (lit T j) (List.mem_map.2 ⟨j, by simp [hj], rfl⟩)
        simp only [lit, Fm.eval] at this
        split_ifs at this with hjT
        · rw [getD_idx L _ (hbit j)] at this; simp [bit] at this; simp [hjT, this]
        · rw [getD_idx L _ (hneg j hj)] at this; simp [neg, bit] at this; simp [hjT, this]
      · rintro ⟨T, hT, hTx⟩
        refine ⟨_, ⟨T, hT, rfl⟩, ?_⟩
        rw [bigAnd_eval]
        intro f hf
        simp only [List.mem_map, Finset.mem_toList, Finset.mem_erase] at hf
        obtain ⟨j, ⟨hj, -⟩, rfl⟩ := hf
        simp only [lit, Fm.eval]
        split_ifs with hjT
        · rw [getD_idx L _ (hbit j)]; simp [bit, (hTx j hj).1 hjT]
        · rw [getD_idx L _ (hneg j hj)]; simp [neg, bit]; exact fun h => hjT ((hTx j hj).2 h)
    by_cases hix : i ∈ x
    · have : neg i x = false := by simp [neg, bit, hix]
      rw [this]
      by_contra hne
      have hne' : φ.eval (L.map (fun g => g x)) = true := by simpa using hne
      obtain ⟨T, ⟨hiT, hsT⟩, hTx⟩ := key.1 hne'
      have hfx : flip i T = x := by
        ext j; rw [mem_flip]; split_ifs with hj
        · subst hj; simp [hiT, hix]
        · exact hTx j hj
      exact hno T hiT ⟨hsT, hfx ▸ hx⟩
    · have : neg i x = true := by simp [neg, bit, hix]
      rw [this]
      exact key.2 ⟨x, ⟨hix, hx⟩, fun _ _ => Iff.rfl⟩
  refine ⟨⟨comp φ L.length, 0⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    have := comp_mono φ L.length g hg
    refine ⟨?_, this.2⟩
    rcases this.1 with h | h <;> simp [h]
  · exact comp_RB φ L.length hlt
  · have := comp_pos φ L.length
    show 0 < L.length + (comp φ L.length).length
    omega
  · intro target
    by_cases ht : target = i
    · subst ht
      have := comp_pos φ L.length
      refine ⟨L.length + (comp φ L.length).length - 1, by show _ < L.length + (comp φ L.length).length; omega, ?_⟩
      intro x hx
      rw [wires_ev]
      show (ev _ (comp φ L.length)).getD _ false = _
      rw [comp_eval φ L.length (L.map (fun g => g x)) (by simp) hlt, hev x hx]
    · refine ⟨L.idxOf (neg target), by have := idx_lt L _ (hneg target ht); omega, ?_⟩
      intro x _
      rw [wires_ev, ev_getD_lt _ _ _ (by simpa using idx_lt L _ (hneg target ht)),
        getD_idx L _ (hneg target ht)]

theorem protects_iff (v : Finset (Fin n) → ℕ) (i : Fin n) (k : ℕ) :
    protects i k v ↔ k ≤ margin v i := by
  constructor
  · intro hp
    unfold protects at hp
    by_contra hk
    push_neg at hk
    obtain ⟨lost, hsum, hno⟩ := kill v i
    obtain ⟨C, h1, h2, h3, h4⟩ := exists_circ (Finset.univ.filter (fun j => j ≠ i)) i
      (fun j hj => by simp [hj]) (fun x => lost x < v x) hno
    have hl : (∑ x, lost x) < k := by rw [hsum]; exact hk
    have := (hp lost hl (Finset.univ.filter (fun j => j ≠ i)) C.size
      (fun j hj => by simp at hj ⊢; exact hj)).1 ⟨C, h1, h2, h3, le_refl _, h4⟩
    have hi : i ∈ Finset.univ.filter (fun j => j ≠ i) := by rw [this]; simp
    simp at hi
  · intro hk
    unfold protects
    intro lost hl S p hS
    dsimp only
    by_cases hSu : S = Finset.univ
    · subst hSu
      simp only [iff_true]
      set L := (Lof Finset.univ)
      have hneg : ∀ j, neg j ∈ L := fun j =>
        (memL _ _).2 (Or.inr (Or.inr (Or.inr ⟨j, Finset.mem_univ _, rfl⟩)))
      refine ⟨⟨[], 0⟩, fun g hg => by simp at hg, fun j hj => by simp [Circuit.size] at hj, ?_,
        by simp [Circuit.size], fun target => ⟨L.idxOf (neg target), ?_, fun x _ => ?_⟩⟩
      · have := idx_lt L _ ((memL _ _).2 (Or.inl rfl))
        show 0 < L.length + 0; omega
      · have := idx_lt L _ (hneg target); simp [Circuit.size]; omega
      · exact getD_idx L _ (hneg target) x
    · have hi : i ∉ S := by
        intro hi; apply hSu; ext j; simp only [Finset.mem_univ, iff_true]
        by_cases hj : j = i
        · exact hj ▸ hi
        · exact hS (by simp [hj])
      simp only [hSu, iff_false]
      rintro ⟨C, hm, -, -, -, ht⟩
      obtain ⟨x, hx, hs1, hs2⟩ := survive v lost i (by omega)
      obtain ⟨j, -, hj⟩ := ht i
      exact no_circuit S i hi x hx C hm j (hj x hs1) (hj (flip i x) hs2)
end P1b

section P2
variable {n : ℕ}

theorem mem_cpl (x : Finset (Fin n)) (j : Fin n) : j ∈ cpl x ↔ j ∉ x := by simp [cpl]

theorem mem_Fs (f : Finset (Fin n) → Bool) : f ∈ Fs n ↔ ∀ x, f (cpl x) = !(f x) := by simp [Fs]

theorem cpl_cpl (x : Finset (Fin n)) : cpl (cpl x) = x := by ext j; simp [mem_cpl]

theorem flip_cpl (i : Fin n) (x : Finset (Fin n)) : flip i (cpl x) = cpl (flip i x) := by
  ext j; simp only [mem_flip, mem_cpl]; split_ifs <;> simp

theorem flip_eq_insert {i : Fin n} {x : Finset (Fin n)} (h : i ∉ x) : flip i x = insert i x := by
  ext j; rw [mem_flip]; by_cases hj : j = i <;> simp [hj, h]

theorem flip_eq_erase {i : Fin n} {x : Finset (Fin n)} (h : i ∈ x) : flip i x = x.erase i := by
  ext j; rw [mem_flip]; by_cases hj : j = i <;> simp [hj, h]

theorem flip_ne_self (i : Fin n) (x : Finset (Fin n)) : flip i x ≠ x := by
  intro h; have := self_mem_flip i x; rw [h] at this; tauto

theorem exists_ne (hn : 2 ≤ n) (i : Fin n) : ∃ j : Fin n, j ≠ i := by
  by_cases h : i.val = 0
  · exact ⟨⟨1, by omega⟩, fun e => by rw [← e] at h; simp at h⟩
  · exact ⟨⟨0, by omega⟩, fun e => by rw [← e] at h; simp at h⟩

theorem flip_ne_cpl (hn : 2 ≤ n) (i : Fin n) (x : Finset (Fin n)) : flip i x ≠ cpl x := by
  intro h
  obtain ⟨j, hj⟩ := exists_ne hn i
  have := congrArg (j ∈ ·) h
  simp only [mem_flip, mem_cpl, hj, if_false] at this
  tauto

theorem self_ne_cpl (hn : 2 ≤ n) (x : Finset (Fin n)) : x ≠ cpl x := by
  intro h
  have := congrArg ((⟨0, by omega⟩ : Fin n) ∈ ·) h
  simp only [mem_cpl] at this
  tauto

noncomputable def chN (f : Finset (Fin n) → Bool) (i : Fin n) (x : Finset (Fin n)) : ℕ :=
  if f x = f (flip i x) then 0 else 1

def Xs (i : Fin n) : Finset (Finset (Fin n)) := Finset.univ.filter (fun x => i ∉ x)

theorem card_Xs (i : Fin n) : (Xs i).card = 2 ^ (n - 1) := by
  have : Xs i = (Finset.univ.erase i).powerset := by
    ext x; simp only [Xs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
    constructor
    · intro h j hj; simp only [Finset.mem_erase, Finset.mem_univ, and_true]; rintro rfl; exact h hj
    · intro h hi; simpa using h hi
  rw [this, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]

theorem margin_Xs (v : Finset (Fin n) → ℕ) (i : Fin n) :
    margin v i = ∑ x ∈ Xs i, min (v x) (v (flip i x)) := margin_std v i

theorem pair_cases (i : Fin n) (z : Finset (Fin n)) :
    (z.erase i = z ∧ flip i (z.erase i) = flip i z) ∨
      (z.erase i = flip i z ∧ flip i (z.erase i) = z) := by
  by_cases h : i ∈ z
  · right; rw [← flip_eq_erase h, flip_flip]; exact ⟨rfl, rfl⟩
  · left; rw [Finset.erase_eq_of_notMem h]; exact ⟨rfl, rfl⟩

theorem wt_special (hn : 2 ≤ n) (t : ℕ) (ht : t % 2 = 1) (z z' : Finset (Fin n)) (f : Finset (Fin n) → Bool)
    (hz : z' = z ∨ z' = cpl z) (i : Fin n) :
    min (wt t z f (z'.erase i)) (wt t z f (flip i (z'.erase i))) =
      t / 2 + (if f (flip i z') then 1 else 0) := by
  have h1 : wt t z f z' = t := by unfold wt; rw [if_pos hz]
  have hc : ¬ (flip i z' = z ∨ flip i z' = cpl z) := by
    rcases hz with rfl | rfl
    · rintro (h | h)
      · exact flip_ne_self i _ h
      · exact flip_ne_cpl hn i _ h
    · rintro (h | h)
      · exact flip_ne_cpl hn i _ (by rw [h, cpl_cpl])
      · exact flip_ne_self i _ h
  have h2 : wt t z f (flip i z') = t / 2 + (if f (flip i z') then 1 else 0) := by
    unfold wt; rw [if_neg hc]; cases f (flip i z') <;> simp
  have h3 : t / 2 + 1 ≤ t := by omega
  rcases pair_cases i z' with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e2, e1, h1, h2]; split_ifs <;> omega
  · rw [e2, e1, h1, h2]; split_ifs <;> omega

theorem wt_generic (t : ℕ) (z x : Finset (Fin n)) (f : Finset (Fin n) → Bool)
    (h : ¬ (x = z ∨ x = cpl z)) : wt t z f x = t / 2 + (if f x then 1 else 0) := by
  unfold wt; rw [if_neg h]; cases f x <;> simp

theorem loss_main (hn : 2 ≤ n) (t : ℕ) (ht : t % 2 = 1) (f : Finset (Fin n) → Bool) (hf : f ∈ Fs n)
    (z : Finset (Fin n)) (i : Fin n) :
    2 * loss t z f i = ∑ x ∈ (Xs i).filter (fun x => x ≠ z.erase i ∧ x ≠ (cpl z).erase i), chN f i x ∧
    ∑ x ∈ Xs i, chN f i x =
      ∑ x ∈ (Xs i).filter (fun x => x ≠ z.erase i ∧ x ≠ (cpl z).erase i), chN f i x +
        2 * (if f z = f (flip i z) then 0 else 1) := by
  rw [mem_Fs] at hf
  set z0 := z.erase i with hz0
  set c0 := (cpl z).erase i with hc0
  set X' := (Xs i).filter (fun x => x ≠ z0 ∧ x ≠ c0) with hX'
  have hz0X : z0 ∈ Xs i := by simp [Xs, z0]
  have hc0X : c0 ∈ Xs i := by simp [Xs, c0]
  have hne : z0 ≠ c0 := by
    obtain ⟨j, hj⟩ := exists_ne hn i
    intro h
    have := congrArg (j ∈ ·) h
    simp only [z0, c0, Finset.mem_erase, mem_cpl] at this
    tauto
  have hrest : (Xs i).filter (fun x => ¬ (x ≠ z0 ∧ x ≠ c0)) = {z0, c0} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h⟩; tauto
    · rintro (rfl | rfl)
      · exact ⟨hz0X, by tauto⟩
      · exact ⟨hc0X, by tauto⟩
  have hsplit : ∀ g : Finset (Fin n) → ℕ, ∑ x ∈ Xs i, g x = ∑ x ∈ X', g x + g z0 + g c0 := by
    intro g
    rw [← Finset.sum_filter_add_sum_filter_not (Xs i) (fun x => x ≠ z0 ∧ x ≠ c0), hrest,
      Finset.sum_pair hne, add_assoc]

  have hgen : ∀ x ∈ X', ¬ (x = z ∨ x = cpl z) ∧ ¬ (flip i x = z ∨ flip i x = cpl z) := by
    intro x hx
    simp only [X', Xs, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨hix, hxz, hxc⟩ := hx
    have hfi : i ∈ flip i x := (self_mem_flip i x).2 hix
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl)
      · exact hxz (Finset.erase_eq_of_notMem hix).symm
      · exact hxc (Finset.erase_eq_of_notMem hix).symm
    · rintro (h | h)
      · apply hxz; rw [hz0, ← h, ← flip_eq_erase hfi, flip_flip]
      · apply hxc; rw [hc0, ← h, ← flip_eq_erase hfi, flip_flip]
  set u := flip i z with hu
  have hfu : f (flip i (cpl z)) = !(f u) := by rw [flip_cpl, hf]

  have hm : margin (wt t z f) i = ∑ x ∈ X', (t / 2 + min (if f x then 1 else 0)
      (if f (flip i x) then 1 else 0)) + (t / 2 + (if f u then 1 else 0)) +
      (t / 2 + (if f u then 0 else 1)) := by
    rw [margin_Xs, hsplit]
    congr 1
    · congr 1
      · apply Finset.sum_congr rfl
        intro x hx
        rw [wt_generic t z x f (hgen x hx).1, wt_generic t z _ f (hgen x hx).2, min_add_add_left]
      · exact wt_special hn t ht z z f (Or.inl rfl) i
    · rw [wt_special hn t ht z (cpl z) f (Or.inr rfl) i, hfu]
      cases f u <;> simp

  let σ : Finset (Fin n) → Finset (Fin n) := fun x => cpl (flip i x)
  have hσσ : ∀ x, σ (σ x) = x := by
    intro x; simp only [σ]; rw [flip_cpl, cpl_cpl, flip_flip]
  have hσz0 : σ z0 = c0 := by
    simp only [σ, z0, c0]; ext j; simp only [mem_cpl, mem_flip, Finset.mem_erase]
    split_ifs with hj <;> simp [hj]
  have hσc0 : σ c0 = z0 := by rw [← hσz0, hσσ]
  have hσX : ∀ x ∈ X', σ x ∈ X' := by
    intro x hx
    simp only [X', Xs, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    refine ⟨?_, ?_, ?_⟩
    · simp only [σ, mem_cpl, self_mem_flip]; exact fun h => h hx.1
    · intro h; apply hx.2.2; rw [← hσσ x, h, hσz0]
    · intro h; apply hx.2.1; rw [← hσσ x, h, hσc0]
  have hbn : ∑ x ∈ X', min (if f x then 1 else 0) (if f (flip i x) then 1 else 0) =
      ∑ x ∈ X', min (if f x then 0 else 1) (if f (flip i x) then 0 else 1) := by
    apply Finset.sum_nbij' σ σ hσX hσX (fun x _ => hσσ x) (fun x _ => hσσ x)
    intro x _
    simp only [σ]
    rw [flip_cpl, flip_flip, hf, hf]
    cases f x <;> cases f (flip i x) <;> simp
  have hone : ∀ x ∈ X', min (if f x then 1 else 0) (if f (flip i x) then 1 else 0) +
      min (if f x then 0 else 1) (if f (flip i x) then 0 else 1) + chN f i x = 1 := by
    intro x _
    simp only [chN]
    cases f x <;> cases f (flip i x) <;> simp
  have hsum1 : ∑ x ∈ X', (min (if f x then 1 else 0) (if f (flip i x) then 1 else 0) +
      min (if f x then 0 else 1) (if f (flip i x) then 0 else 1) + chN f i x) = X'.card := by
    rw [Finset.card_eq_sum_ones]; exact Finset.sum_congr rfl hone
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hbn] at hsum1
  have hcard : X'.card + 2 = 2 ^ (n - 1) := by
    have := Finset.card_filter_add_card_filter_not (s := Xs i) (fun x => x ≠ z0 ∧ x ≠ c0)
    rw [hrest, Finset.card_pair hne, card_Xs i] at this
    rw [hX']; omega
  have hQ : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    rw [← pow_succ']; congr 1; omega
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hm
  refine ⟨?_, ?_⟩
  · unfold loss
    rw [hm]
    set T := t / 2
    set Q := 2 ^ (n - 2)
    set Sb := ∑ x ∈ X', min (if f x then 1 else 0) (if f (flip i x) then 1 else 0)
    set N := ∑ x ∈ X', chN f i x
    have ht' : t = 2 * T + 1 := by omega
    have e1 : t * Q = 2 * (Q * T) + Q := by rw [ht']; ring
    have e2 : X'.card * T + 2 * T = 2 * (Q * T) := by
      have : (X'.card + 2) * T = 2 * Q * T := by rw [hcard, hQ]
      linarith [this]
    have hu1 : (if f u then 1 else 0) + (if f u then 0 else 1) = 1 := by cases f u <;> simp
    omega
  · rw [hsplit]
    have hz0' : chN f i z0 = if f z = f (flip i z) then 0 else 1 := by
      simp only [chN]
      rcases pair_cases i z with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [hz0, e2, e1]
      · rw [hz0, e2, e1]; cases f z <;> cases f (flip i z) <;> simp
    have hc0' : chN f i c0 = if f z = f (flip i z) then 0 else 1 := by
      simp only [chN]
      rcases pair_cases i (cpl z) with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [hc0, e2, e1, flip_cpl, hf, hf]; cases f z <;> cases f (flip i z) <;> simp
      · rw [hc0, e2, e1, flip_cpl, hf, hf]; cases f z <;> cases f (flip i z) <;> simp
    rw [hz0', hc0']; ring
end P2

section P3
variable {n : ℕ}

theorem mem_Kset (J : Finset (Fin n)) (j : Fin n) : j ∈ Kset J ↔ j ∉ J := by simp [Kset]

theorem mem_Vset (J : Finset (Fin n)) (a : Fin n) (y : Finset (Fin n)) :
    y ∈ Vset J a ↔ ∀ j ∈ y, j ∉ J ∧ j ≠ a := by
  simp only [Vset, Finset.mem_powerset, Finset.subset_iff, Finset.mem_erase, mem_Kset]
  exact forall₂_congr (fun _ _ => and_comm)

theorem mem_rep (J : Finset (Fin n)) (a j : Fin n) (x : Finset (Fin n)) :
    j ∈ rep J a x ↔ (if a ∈ x then j ∉ J ∧ j ∉ x else j ∈ x ∧ j ∉ J) := by
  unfold rep; split_ifs <;> simp [Kset]

theorem rep_mem_Vset (J : Finset (Fin n)) (a : Fin n) (x : Finset (Fin n)) : rep J a x ∈ Vset J a := by
  rw [mem_Vset]; intro j hj; rw [mem_rep] at hj
  split_ifs at hj with ha
  · exact ⟨hj.1, fun e => hj.2 (e ▸ ha)⟩
  · exact ⟨hj.2, fun e => ha (e ▸ hj.1)⟩

theorem par_std (A x : Finset (Fin n)) : par A x = decide ((x ∩ A).card % 2 = 1) := by
  unfold par
  apply decide_eq_decide.2
  constructor <;> intro h <;> convert h using 3 <;> (ext j; simp)

theorem card_inter_insert (i : Fin n) (x A : Finset (Fin n)) (hx : i ∉ x) :
    (insert i x ∩ A).card = (x ∩ A).card + (if i ∈ A then 1 else 0) := by
  by_cases hA : i ∈ A
  · rw [Finset.insert_inter_of_mem hA, Finset.card_insert_of_notMem (by simp [hx]), if_pos hA]
  · rw [Finset.insert_inter_of_notMem hA, if_neg hA]; rfl

theorem parity_step (c : ℕ) : decide ((c + 1) % 2 = 1) = !decide (c % 2 = 1) := by
  rcases Nat.mod_two_eq_zero_or_one c with h | h
  · have : (c + 1) % 2 = 1 := by omega
    simp [h, this]
  · have : (c + 1) % 2 = 0 := by omega
    simp [h, this]

theorem par_flip (i : Fin n) (x A : Finset (Fin n)) :
    par A (flip i x) = xor (par A x) (decide (i ∈ A)) := by
  rw [par_std, par_std]
  by_cases hix : i ∈ x
  · rw [flip_eq_erase hix]
    have := card_inter_insert i (x.erase i) A (Finset.notMem_erase i x)
    rw [Finset.insert_erase hix] at this
    rw [this]
    generalize (x.erase i ∩ A).card = c
    by_cases hA : i ∈ A
    · simp only [hA, if_true, decide_true, Bool.xor_true, parity_step, Bool.not_not]
    · simp [hA]
  · rw [flip_eq_insert hix, card_inter_insert i x A hix]
    generalize (x ∩ A).card = c
    by_cases hA : i ∈ A
    · simp only [hA, if_true, decide_true, Bool.xor_true, parity_step]
    · simp [hA]

theorem par_cpl (x A : Finset (Fin n)) :
    par A (cpl x) = xor (par A x) (decide (A.card % 2 = 1)) := by
  rw [par_std, par_std]
  have e1 : cpl x ∩ A = A \ x := by ext j; simp [mem_cpl, and_comm]
  have e2 : x ∩ A = A ∩ x := Finset.inter_comm _ _
  have hc := Finset.card_sdiff_add_card_inter A x
  rw [e1, e2]
  rcases Nat.mod_two_eq_zero_or_one ((A \ x).card) with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one ((A ∩ x).card) with h' | h' <;>
    · have : A.card % 2 = ((A \ x).card % 2 + (A ∩ x).card % 2) % 2 := by omega
      rw [h, h'] at this; simp [h, h', this]

theorem rep_flipJ (J : Finset (Fin n)) (a i : Fin n) (ha : a ∉ J) (hi : i ∈ J) (x : Finset (Fin n)) :
    rep J a (flip i x) = rep J a x := by
  have hai : a ≠ i := fun e => ha (e ▸ hi)
  have hax : a ∈ flip i x ↔ a ∈ x := by rw [mem_flip, if_neg hai]
  ext j; rw [mem_rep, mem_rep]
  by_cases hji : j = i
  · subst hji; simp [hi]
  · have : j ∈ flip i x ↔ j ∈ x := by rw [mem_flip, if_neg hji]
    by_cases hx : a ∈ x
    · rw [if_pos (hax.2 hx), if_pos hx, this]
    · rw [if_neg (fun h => hx (hax.1 h)), if_neg hx, this]

theorem phase_flipJ (J A : Finset (Fin n)) (a i : Fin n) (ha : a ∉ J) (hi : i ∈ J)
    (P : Finset (Finset (Fin n))) (x : Finset (Fin n)) :
    phase J A a P (flip i x) = phase J A a P x := by
  have hai : a ≠ i := fun e => ha (e ▸ hi)
  have hax : a ∈ flip i x ↔ a ∈ x := by rw [mem_flip, if_neg hai]
  unfold phase
  rw [rep_flipJ J a i ha hi x]
  by_cases h : a ∈ x <;> simp [h, hax]

theorem lift_flipJ (J A : Finset (Fin n)) (a i : Fin n) (ha : a ∉ J) (hi : i ∈ J)
    (P : Finset (Finset (Fin n))) (x : Finset (Fin n)) :
    lift J A a P (flip i x) = xor (lift J A a P x) (decide (i ∈ A)) := by
  unfold lift
  rw [phase_flipJ J A a i ha hi, par_flip, Bool.xor_assoc]

theorem lift_flipK (J A : Finset (Fin n)) (a i : Fin n) (hA : A ⊆ J) (hi : i ∈ Kset J)
    (P : Finset (Finset (Fin n))) (x : Finset (Fin n)) :
    lift J A a P (flip i x) = lift J A a P x ↔ phase J A a P (flip i x) = phase J A a P x := by
  have hiA : i ∉ A := fun h => (mem_Kset J i).1 hi (hA h)
  unfold lift
  rw [par_flip]
  simp [hiA]

theorem rep_cpl (J : Finset (Fin n)) (a : Fin n) (x : Finset (Fin n)) : rep J a (cpl x) = rep J a x := by
  ext j; rw [mem_rep, mem_rep]
  by_cases h : a ∈ x
  · have : a ∉ cpl x := by simp [mem_cpl, h]
    rw [if_neg this, if_pos h, mem_cpl]; tauto
  · have : a ∈ cpl x := by simp [mem_cpl, h]
    rw [if_pos this, if_neg h, mem_cpl]; tauto

theorem lift_cpl (J A : Finset (Fin n)) (a : Fin n) (P : Finset (Finset (Fin n))) (x : Finset (Fin n)) :
    lift J A a P (cpl x) = !(lift J A a P x) := by
  unfold lift phase
  rw [rep_cpl, par_cpl]
  have hax : a ∈ cpl x ↔ a ∉ x := mem_cpl x a
  rcases Nat.mod_two_eq_zero_or_one A.card with hA | hA <;>
    by_cases h1 : rep J a x ∈ P <;> by_cases h2 : a ∈ x <;> cases par A x <;>
      simp [hA, h1, h2, hax]

theorem lift_mem_Fs (J A : Finset (Fin n)) (a : Fin n) (P : Finset (Finset (Fin n))) :
    lift J A a P ∈ Fs n := (mem_Fs _).2 (lift_cpl J A a P)

theorem card_X' (hn : 2 ≤ n) (z : Finset (Fin n)) (i : Fin n) :
    ((Xs i).filter (fun x => x ≠ z.erase i ∧ x ≠ (cpl z).erase i)).card + 2 = 2 * 2 ^ (n - 2) := by
  have hz0X : z.erase i ∈ Xs i := by simp [Xs]
  have hc0X : (cpl z).erase i ∈ Xs i := by simp [Xs]
  have hne : z.erase i ≠ (cpl z).erase i := by
    obtain ⟨j, hj⟩ := exists_ne hn i
    intro h
    have := congrArg (j ∈ ·) h
    simp only [Finset.mem_erase, mem_cpl] at this
    tauto
  have hrest : (Xs i).filter (fun x => ¬ (x ≠ z.erase i ∧ x ≠ (cpl z).erase i)) =
      {z.erase i, (cpl z).erase i} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h⟩; tauto
    · rintro (rfl | rfl)
      · exact ⟨hz0X, by tauto⟩
      · exact ⟨hc0X, by tauto⟩
  have := Finset.card_filter_add_card_filter_not (s := Xs i)
    (fun x => x ≠ z.erase i ∧ x ≠ (cpl z).erase i)
  rw [hrest, Finset.card_pair hne, card_Xs i] at this
  have hQ : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    rw [← pow_succ']; congr 1; omega
  omega

theorem lift_fixed (hn : 2 ≤ n) (J A : Finset (Fin n)) (a : Fin n) (ha : a ∉ J) (t : ℕ) (ht : t % 2 = 1)
    (P : Finset (Finset (Fin n))) : fixed J A t (lift J A a P) := by
  intro i hi
  have hl := (loss_main hn t ht (lift J A a P) (lift_mem_Fs J A a P) ∅ i).1
  have hc := card_X' hn ∅ i
  have hch : ∀ x, chN (lift J A a P) i x = if i ∈ A then 1 else 0 := by
    intro x; unfold chN; rw [lift_flipJ J A a i ha hi]
    by_cases h : i ∈ A <;> simp [h]
  simp only [hch, Finset.sum_const, smul_eq_mul] at hl
  split_ifs at hl ⊢ with h
  · omega
  · omega
end P3

section P4
variable {n : ℕ}

theorem card_fiber_sdiff (J Y : Finset (Fin n)) (hY : ∀ j ∈ Y, j ∉ J) :
    (Finset.univ.filter (fun x : Finset (Fin n) => x \ J = Y)).card = 2 ^ J.card := by
  rw [← Finset.card_powerset J]
  symm
  apply Finset.card_bij (fun B _ => Y ∪ B)
  · intro B hB
    simp only [Finset.mem_powerset] at hB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    ext j; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd (hB h1) h2
    · intro h; exact ⟨Or.inl h, hY j h⟩
  · intro B1 hB1 B2 hB2 h
    simp only [Finset.mem_powerset] at hB1 hB2
    ext j
    have := congrArg (j ∈ ·) h
    simp only [Finset.mem_union, eq_iff_iff] at this
    constructor
    · intro hj
      rcases this.1 (Or.inr hj) with h' | h'
      · exact absurd (hB1 hj) (hY j h')
      · exact h'
    · intro hj
      rcases this.2 (Or.inr hj) with h' | h'
      · exact absurd (hB2 hj) (hY j h')
      · exact h'
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨x ∩ J, by simp [Finset.inter_subset_right], ?_⟩
    rw [← hx]; ext j; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto

theorem rep_eq_iff (J : Finset (Fin n)) (a : Fin n) (ha : a ∉ J) (y : Finset (Fin n))
    (hy : y ∈ Vset J a) (x : Finset (Fin n)) :
    rep J a x = y ↔ (x \ J = y ∨ x \ J = (Finset.univ \ J) \ y) := by
  rw [mem_Vset] at hy
  have hay : a ∉ y := fun h => (hy a h).2 rfl
  simp only [Finset.ext_iff, mem_rep, Finset.mem_sdiff, Finset.mem_univ, true_and]
  by_cases hax : a ∈ x
  · simp only [hax, if_true]
    constructor
    · intro h; right; intro j; have := h j; have := hy j; tauto
    · rintro (h | h)
      · exact absurd ((h a).1 ⟨hax, ha⟩) hay
      · intro j; have := h j; have := hy j; tauto
  · simp only [hax, if_false]
    constructor
    · intro h; left; intro j; exact h j
    · rintro (h | h)
      · exact h
      · exact absurd ((h a).2 ⟨ha, hay⟩).1 hax

theorem card_fiber_rep (J : Finset (Fin n)) (a : Fin n) (ha : a ∉ J) (y : Finset (Fin n))
    (hy : y ∈ Vset J a) :
    (Finset.univ.filter (fun x => rep J a x = y)).card = 2 * 2 ^ J.card := by
  have hy' := (mem_Vset J a y).1 hy
  have hay : a ∉ y := fun h => (hy' a h).2 rfl
  rw [Finset.filter_congr (fun x _ => rep_eq_iff J a ha y hy x), Finset.filter_or,
    Finset.card_union_of_disjoint, card_fiber_sdiff J y (fun j hj => (hy' j hj).1),
    card_fiber_sdiff J _ (fun j hj => by simp at hj; exact hj.1)]
  · ring
  · rw [Finset.disjoint_filter]
    intro x _ h1 h2
    rw [h1] at h2
    have := congrArg (a ∈ ·) h2
    simp [hay, ha] at this

theorem rep_rep (J : Finset (Fin n)) (a : Fin n) (x : Finset (Fin n)) :
    rep J a (rep J a x) = rep J a x := by
  have haR : a ∉ rep J a x := fun h => ((mem_Vset J a _).1 (rep_mem_Vset J a x) a h).2 rfl
  ext j; rw [mem_rep, if_neg haR]
  constructor
  · exact fun h => h.1
  · intro h; exact ⟨h, ((mem_Vset J a _).1 (rep_mem_Vset J a x) j h).1⟩

theorem rep_flip_rep (J : Finset (Fin n)) (a i : Fin n) (hi : i ∉ J) (x : Finset (Fin n)) :
    rep J a (flip i (rep J a x)) = rep J a (flip i x) := by
  ext j
  by_cases hia : i = a
  · subst hia
    by_cases hax : i ∈ x <;> by_cases hji : j = i <;> by_cases hjJ : j ∈ J <;> by_cases hjx : j ∈ x <;>
      simp [mem_rep, mem_flip, hax, hji, hjJ, hjx, hi]
  · have hai : a ≠ i := Ne.symm hia
    by_cases hax : a ∈ x <;> by_cases hji : j = i <;> by_cases hjJ : j ∈ J <;> by_cases hjx : j ∈ x <;>
      simp [mem_rep, mem_flip, hax, hji, hjJ, hjx, hi, hai]

theorem change_rep (J A : Finset (Fin n)) (a i : Fin n) (hi : i ∉ J) (P : Finset (Finset (Fin n)))
    (x : Finset (Fin n)) : change J A a P x i ↔ change J A a P (rep J a x) i := by
  have haR : a ∉ rep J a x := fun h => ((mem_Vset J a _).1 (rep_mem_Vset J a x) a h).2 rfl
  unfold change phase
  rw [rep_flip_rep J a i hi x, rep_rep]
  by_cases hia : i = a
  · subst hia
    have e1 : i ∈ flip i (rep J i x) := (self_mem_flip _ _).2 haR
    have e2 : (i ∈ flip i x ↔ i ∉ x) := self_mem_flip _ _
    by_cases p1 : rep J i x ∈ P <;> by_cases p2 : rep J i (flip i x) ∈ P <;> by_cases p3 : i ∈ x <;>
      by_cases p5 : A.card % 2 = 0 <;> simp [p1, p2, p3, p5, e1, e2, haR]
  · have e1 : a ∉ flip i (rep J a x) := by rw [mem_flip, if_neg (Ne.symm hia)]; exact haR
    have e2 : a ∈ flip i x ↔ a ∈ x := by rw [mem_flip, if_neg (Ne.symm hia)]
    by_cases p1 : rep J a x ∈ P <;> by_cases p2 : rep J a (flip i x) ∈ P <;> by_cases p3 : a ∈ x <;>
      by_cases p5 : A.card % 2 = 0 <;> simp [p1, p2, p3, p5, e1, e2, haR]

theorem chB_rep (J A : Finset (Fin n)) (a i : Fin n) (hi : i ∉ J) (P : Finset (Finset (Fin n)))
    (x : Finset (Fin n)) : chB J A a P x i = chB J A a P (rep J a x) i := by
  unfold chB
  by_cases h : change J A a P x i
  · rw [if_pos h, if_pos ((change_rep J A a i hi P x).1 h)]
  · rw [if_neg h, if_neg (fun h' => h ((change_rep J A a i hi P x).2 h'))]

theorem chB_flip (J A : Finset (Fin n)) (a i : Fin n) (P : Finset (Finset (Fin n)))
    (x : Finset (Fin n)) : chB J A a P (flip i x) i = chB J A a P x i := by
  unfold chB change
  rw [flip_flip]
  by_cases h : phase J A a P x = phase J A a P (flip i x)
  · rw [if_neg (fun h' => h' h.symm), if_neg (fun h' => h' h)]
  · rw [if_pos (fun h' => h h'.symm), if_pos h]

theorem chN_lift (J A : Finset (Fin n)) (a i : Fin n) (hA : A ⊆ J) (hi : i ∈ Kset J)
    (P : Finset (Finset (Fin n))) (x : Finset (Fin n)) :
    chN (lift J A a P) i x = chB J A a P x i := by
  unfold chN chB change
  have := lift_flipK J A a i hA hi P x
  by_cases h : phase J A a P x = phase J A a P (flip i x)
  · rw [if_pos (this.2 h.symm).symm, if_neg (fun h' => h' h)]
  · rw [if_neg (fun h' => h (this.1 h'.symm).symm), if_pos h]

theorem count_change (J A : Finset (Fin n)) (a i : Fin n) (ha : a ∉ J) (hi : i ∈ Kset J)
    (P : Finset (Finset (Fin n))) :
    ∑ x ∈ Xs i, chB J A a P x i = 2 ^ J.card * ∑ y ∈ Vset J a, chB J A a P y i := by
  have hiJ : i ∉ J := (mem_Kset J i).1 hi
  have h1 : ∑ x, chB J A a P x i = 2 * ∑ x ∈ Xs i, chB J A a P x i := by
    rw [sum_split_flip _ i, two_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _; rw [chB_flip]
  have h2 : ∑ x, chB J A a P x i = ∑ y ∈ Vset J a, 2 * 2 ^ J.card * chB J A a P y i := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Vset J a) (g := rep J a)
      (fun x _ => rep_mem_Vset J a x)]
    apply Finset.sum_congr rfl
    intro y hy
    have : ∀ x ∈ Finset.univ.filter (fun x => rep J a x = y), chB J A a P x i = chB J A a P y i := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [chB_rep J A a i hiJ P x, hx]
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, card_fiber_rep J a ha y hy]
  rw [h2, ← Finset.mul_sum] at h1
  have : 2 * (2 ^ J.card * ∑ y ∈ Vset J a, chB J A a P y i) = 2 * ∑ x ∈ Xs i, chB J A a P x i := by
    rw [← h1]; ring
  omega

theorem conj3c (hn : 2 ≤ n) (J A : Finset (Fin n)) (a : Fin n) (hJ : J.Nonempty) (hA : A ⊆ J)
    (ha : a ∉ J) (t : ℕ) (ht : t % 2 = 1) (P : Finset (Finset (Fin n))) (z : Finset (Fin n)) (i : Fin n)
    (hi : i ∈ Kset J) :
    loss t z (lift J A a P) i + chB J A a P z i = 2 ^ (J.card - 1) * VcardCh J A a P i := by
  obtain ⟨h1, h2⟩ := loss_main hn t ht (lift J A a P) (lift_mem_Fs J A a P) z i
  have hc := count_change J A a i ha hi P
  have e : ∀ x, chN (lift J A a P) i x = chB J A a P x i := chN_lift J A a i hA hi P
  simp only [e] at h1 h2
  have hz : (if lift J A a P z = lift J A a P (flip i z) then 0 else 1) = chB J A a P z i := by
    rw [← e]; rfl
  rw [hz] at h2
  rw [VcardCh_eq]
  have hJc : 2 ^ J.card = 2 * 2 ^ (J.card - 1) := by
    rw [← pow_succ']; congr 1; have := hJ.card_pos; omega
  rw [hJc] at hc
  set S := ∑ y ∈ Vset J a, chB J A a P y i
  have : 2 * (loss t z (lift J A a P) i + chB J A a P z i) = 2 * (2 ^ (J.card - 1) * S) := by
    rw [mul_add, h1, ← h2, hc]; ring
  omega
end P4

section P5
variable {n : ℕ}

def Gp (J A : Finset (Fin n)) (f : Finset (Fin n) → Bool) : Prop :=
  ∀ i ∈ J, ∀ x, i ∉ x → x ≠ ∅ → flip i x ≠ Finset.univ → f (flip i x) = xor (f x) (decide (i ∈ A))

theorem mem_X0 (i : Fin n) (x : Finset (Fin n)) :
    x ∈ (Xs i).filter (fun x => x ≠ (∅ : Finset (Fin n)).erase i ∧ x ≠ (cpl ∅).erase i) ↔
      i ∉ x ∧ x ≠ ∅ ∧ flip i x ≠ Finset.univ := by
  rw [Finset.mem_filter, Xs, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Finset.erase_empty]
  constructor
  · rintro ⟨hix, hx0, hx1⟩
    refine ⟨hix, hx0, fun h => hx1 ?_⟩
    ext j; simp only [Finset.mem_erase, mem_cpl, Finset.notMem_empty, not_false_eq_true, and_true]
    have := congrArg (j ∈ ·) h
    simp only [mem_flip, Finset.mem_univ, eq_iff_iff, iff_true] at this
    by_cases hj : j = i
    · subst hj; simp [hix]
    · rw [if_neg hj] at this; simp [hj, this]
  · rintro ⟨hix, hx0, hx1⟩
    refine ⟨hix, hx0, fun h => hx1 ?_⟩
    ext j
    simp only [mem_flip, Finset.mem_univ, iff_true]
    split_ifs with hj
    · exact hix
    · rw [h]; simp [hj, mem_cpl]

theorem sum_le_one_eq_card {s : Finset (Finset (Fin n))} {h : Finset (Fin n) → ℕ}
    (hh : ∀ x ∈ s, h x ≤ 1) : (∑ x ∈ s, h x = s.card ↔ ∀ x ∈ s, h x = 1) := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_eq_sum_iff_of_le hh

theorem fixed_iff_G (hn : 2 ≤ n) (J A : Finset (Fin n)) (t : ℕ) (ht : t % 2 = 1)
    (f : Finset (Fin n) → Bool) (hf : f ∈ Fs n) : fixed J A t f ↔ Gp J A f := by
  unfold fixed Gp
  apply forall₂_congr
  intro i hi
  have hl := (loss_main hn t ht f hf ∅ i).1
  have hc := card_X' hn ∅ i
  set X0 := (Xs i).filter (fun x => x ≠ (∅ : Finset (Fin n)).erase i ∧ x ≠ (cpl ∅).erase i)
  have hle : ∀ x ∈ X0, chN f i x ≤ 1 := by intro x _; unfold chN; split_ifs <;> omega
  split_ifs with hA
  · have : loss t ∅ f i = 2 ^ (n - 2) - 1 ↔ ∑ x ∈ X0, chN f i x = X0.card := by omega
    rw [this, sum_le_one_eq_card hle]
    constructor
    · intro H x hix hx0 hx1
      have := H x ((mem_X0 i x).2 ⟨hix, hx0, hx1⟩)
      unfold chN at this; split_ifs at this with h
      simp only [hA, decide_true]
      cases hfx : f x <;> cases hff : f (flip i x) <;> simp_all
    · intro H x hx
      obtain ⟨hix, hx0, hx1⟩ := (mem_X0 i x).1 hx
      have := H x hix hx0 hx1
      unfold chN; rw [this]; simp [hA]
  · have : loss t ∅ f i = 0 ↔ ∑ x ∈ X0, chN f i x = 0 := by omega
    rw [this, Finset.sum_eq_zero_iff]
    constructor
    · intro H x hix hx0 hx1
      have := H x ((mem_X0 i x).2 ⟨hix, hx0, hx1⟩)
      unfold chN at this; split_ifs at this with h
      simp only [hA, decide_false, Bool.xor_false]; exact h.symm
    · intro H x hx
      obtain ⟨hix, hx0, hx1⟩ := (mem_X0 i x).1 hx
      have := H x hix hx0 hx1
      unfold chN; rw [this]; simp [hA]

theorem walk (J A : Finset (Fin n)) (a j0 : Fin n) (ha : a ∉ J) (hj0 : j0 ∈ J)
    (g : Finset (Fin n) → Bool)
    (hg : ∀ i ∈ J, ∀ x, i ∉ x → x ≠ ∅ → flip i x ≠ Finset.univ → g (flip i x) = g x)
    (Y : Finset (Fin n)) (hY : ∀ j ∈ Y, j ∉ J ∧ j ≠ a) :
    ∀ s : Finset (Fin n), s ⊆ J → g (insert j0 (Y ∪ s)) = g (insert j0 Y) := by
  have haj0 : a ≠ j0 := fun e => ha (e ▸ hj0)
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert j s hjs ih =>
    intro hs
    have hjJ : j ∈ J := hs (Finset.mem_insert_self j s)
    have hsJ : s ⊆ J := fun x hx => hs (Finset.mem_insert_of_mem hx)
    rw [← ih hsJ]
    by_cases hjj : j = j0
    · subst hjj
      congr 1; ext k; simp only [Finset.mem_insert, Finset.mem_union]; tauto
    · set x := insert j0 (Y ∪ s)
      have hjx : j ∉ x := by
        simp only [x, Finset.mem_insert, Finset.mem_union, not_or]
        exact ⟨hjj, fun h => (hY j h).1 hjJ, hjs⟩
      have hfx : flip j x = insert j0 (Y ∪ insert j s) := by
        rw [flip_eq_insert hjx]; ext k; simp only [x, Finset.mem_insert, Finset.mem_union]; tauto
      rw [← hfx]
      apply hg j hjJ x hjx
      · exact Finset.ne_empty_of_mem (Finset.mem_insert_self j0 _)
      · rw [hfx]; intro h
        have : a ∈ insert j0 (Y ∪ insert j s) := by rw [h]; exact Finset.mem_univ a
        simp only [Finset.mem_insert, Finset.mem_union] at this
        rcases this with h1 | (h1 | h1 | h1)
        · exact haj0 h1
        · exact (hY a h1).2 rfl
        · exact ha (h1 ▸ hjJ)
        · exact ha (hsJ h1)

theorem G_iff (J A : Finset (Fin n)) (a : Fin n) (hJ : J.Nonempty) (hA : A ⊆ J) (ha : a ∉ J)
    (f : Finset (Fin n) → Bool) (hf : f ∈ Fs n) :
    Gp J A f ↔ ∃! P : Finset (Finset (Fin n)), P ⊆ Vset J a ∧
      ∀ x : Finset (Fin n), x ≠ ∅ → x ≠ Finset.univ → f x = lift J A a P x := by
  rw [mem_Fs] at hf
  obtain ⟨j0, hj0⟩ := hJ
  have haj0 : a ≠ j0 := fun e => ha (e ▸ hj0)

  have huniq : ∀ P1 P2 : Finset (Finset (Fin n)), P1 ⊆ Vset J a → P2 ⊆ Vset J a →
      (∀ x : Finset (Fin n), x ≠ ∅ → x ≠ Finset.univ → lift J A a P1 x = lift J A a P2 x) → P1 = P2 := by
    intro P1 P2 h1 h2 H
    ext y
    by_cases hy : y ∈ Vset J a
    · have hy' := (mem_Vset J a y).1 hy
      have hay : a ∉ y := fun h => (hy' a h).2 rfl
      have hx0 : insert j0 y ≠ ∅ := Finset.ne_empty_of_mem (Finset.mem_insert_self j0 _)
      have hax : a ∉ insert j0 y := by simp [haj0, hay]
      have hx1 : insert j0 y ≠ Finset.univ := fun h => hax (h ▸ Finset.mem_univ a)
      have hrep : rep J a (insert j0 y) = y := by
        ext k; rw [mem_rep, if_neg hax]; simp only [Finset.mem_insert]
        constructor
        · rintro ⟨h | h, hk⟩
          · exact absurd (h ▸ hj0) hk
          · exact h
        · intro h; exact ⟨Or.inr h, (hy' k h).1⟩
      have := H _ hx0 hx1
      unfold lift phase at this
      rw [hrep] at this
      by_cases p1 : y ∈ P1 <;> by_cases p2 : y ∈ P2 <;> simp_all
    · exact ⟨fun h => absurd (h1 h) hy, fun h => absurd (h2 h) hy⟩
  constructor
  · intro hG
    set g : Finset (Fin n) → Bool := fun x => xor (f x) (par A x)
    have hg : ∀ i ∈ J, ∀ x, i ∉ x → x ≠ ∅ → flip i x ≠ Finset.univ → g (flip i x) = g x := by
      intro i hi x h1 h2 h3
      simp only [g]; rw [hG i hi x h1 h2 h3, par_flip]
      cases f x <;> cases par A x <;> cases decide (i ∈ A) <;> rfl
    set H : Finset (Fin n) → Bool := fun Y => g (insert j0 Y)

    have hnoa : ∀ y, a ∉ y → y ≠ ∅ → g y = H (y \ J) := by
      intro y hay hy0
      have hY : ∀ j ∈ y \ J, j ∉ J ∧ j ≠ a := by
        intro j hj; simp only [Finset.mem_sdiff] at hj; exact ⟨hj.2, fun e => hay (e ▸ hj.1)⟩
      have key : ∀ y', a ∉ y' → j0 ∈ y' → y' \ J = y \ J → g y' = H (y \ J) := by
        intro y' hay' hj0' hyy
        have := walk J A a j0 ha hj0 g hg (y \ J) hY (y' ∩ J) Finset.inter_subset_right
        simp only [H]; rw [← this]
        congr 1; ext k; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hk
          by_cases hkJ : k ∈ J
          · right; right; exact ⟨hk, hkJ⟩
          · right; left; rw [← hyy]; exact Finset.mem_sdiff.2 ⟨hk, hkJ⟩
        · rintro (rfl | h | h)
          · exact hj0'
          · rw [← hyy] at h; exact (Finset.mem_sdiff.1 h).1
          · exact h.1
      by_cases hj0y : j0 ∈ y
      · exact key y hay hj0y rfl
      · have hfl : flip j0 y = insert j0 y := flip_eq_insert hj0y
        have hne : flip j0 y ≠ Finset.univ := by
          rw [hfl]; intro h; have := h ▸ Finset.mem_univ a; simp [haj0, hay] at this
        rw [← hg j0 hj0 y hj0y hy0 hne, hfl]
        apply key _ (by simp [haj0, hay]) (Finset.mem_insert_self _ _)
        ext k; simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨h | h, hk⟩
          · exact absurd (h ▸ hj0) hk
          · exact ⟨h, hk⟩
        · rintro ⟨h, hk⟩; exact ⟨Or.inr h, hk⟩
    have hcplg : ∀ y, g (cpl y) = xor (g y) (decide (A.card % 2 = 0)) := by
      intro y; simp only [g]; rw [hf, par_cpl]
      rcases Nat.mod_two_eq_zero_or_one A.card with h | h <;> cases f y <;> cases par A y <;> simp [h]
    set P := (Vset J a).filter (fun Y => H Y = true)
    have hPV : P ⊆ Vset J a := Finset.filter_subset _ _
    have hphase : ∀ x, x ≠ ∅ → x ≠ Finset.univ → phase J A a P x = g x := by
      intro x hx0 hx1
      unfold phase
      have hrepV := rep_mem_Vset J a x
      have hmem : rep J a x ∈ P ↔ H (rep J a x) = true := by
        simp only [P, Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hrepV, h⟩⟩
      by_cases hax : a ∈ x
      · have hc0 : cpl x ≠ ∅ := by
          intro h; apply hx1; ext k; have := congrArg (k ∈ ·) h; simp [mem_cpl] at this; simp [this]
        have hca : a ∉ cpl x := by simp [mem_cpl, hax]
        have h1 := hnoa (cpl x) hca hc0
        have hr : rep J a x = cpl x \ J := by
          ext k; rw [mem_rep, if_pos hax]; simp [mem_cpl, and_comm]
        have h2 := hcplg x
        rw [h1] at h2
        rw [← hr] at h2
        by_cases p : H (rep J a x) = true
        · have : rep J a x ∈ P := hmem.2 p
          rcases Nat.mod_two_eq_zero_or_one A.card with h | h <;>
            cases hgx : g x <;> simp_all
        · have : rep J a x ∉ P := fun h => p (hmem.1 h)
          rcases Nat.mod_two_eq_zero_or_one A.card with h | h <;>
            cases hgx : g x <;> simp_all
      · have hr : rep J a x = x \ J := by
          ext k; rw [mem_rep, if_neg hax]; simp
        have h1 := hnoa x hax hx0
        rw [← hr] at h1
        by_cases p : H (rep J a x) = true
        · have : rep J a x ∈ P := hmem.2 p
          simp only [hax, false_and, decide_false, Bool.xor_false]
          rw [h1, p]; simp [this]
        · have : rep J a x ∉ P := fun h => p (hmem.1 h)
          simp only [hax, false_and, decide_false, Bool.xor_false]
          rw [h1]; simp only [Bool.not_eq_true] at p; rw [p]; simp [this]
    refine ⟨P, ⟨hPV, fun x hx0 hx1 => ?_⟩, fun P' hP' => huniq P' P hP'.1 hPV ?_⟩
    · unfold lift; rw [hphase x hx0 hx1]; simp only [g]
      cases f x <;> cases par A x <;> rfl
    · intro x hx0 hx1
      rw [← hP'.2 x hx0 hx1]
      unfold lift; rw [hphase x hx0 hx1]; simp only [g]
      cases f x <;> cases par A x <;> rfl
  · rintro ⟨P, ⟨hPV, hP⟩, -⟩
    intro i hi x hix hx0 hx1
    have hxu : x ≠ Finset.univ := fun h => hix (h ▸ Finset.mem_univ i)
    have hfx0 : flip i x ≠ ∅ := Finset.ne_empty_of_mem ((self_mem_flip i x).2 hix)
    rw [hP x hx0 hxu, hP _ hfx0 hx1, lift_flipJ J A a i ha hi]
end P5

theorem aux_main : ∀ n : Nat, 2 ≤ n → ∀ (J A : Finset (Fin n)) (a : Fin n), J.Nonempty → A ⊆ J → a ∉ J →
    ∀ t : Nat, t % 2 = 1 →
      (∀ f ∈ Fs n, ∀ (z : Finset (Fin n)) (i : Fin n) (k : Nat), protects i k (wt t z f) ↔ k ≤ margin (wt t z f) i) ∧
      (∀ f ∈ Fs n, fixed J A t f ↔ ∃! P : Finset (Finset (Fin n)), P ⊆ Vset J a ∧
        ∀ x : Finset (Fin n), x ≠ ∅ → x ≠ Finset.univ → f x = lift J A a P x) ∧
      (∀ P ⊆ Vset J a, lift J A a P ∈ Fs n ∧ fixed J A t (lift J A a P) ∧ ∀ (z : Finset (Fin n)) (i : Fin n), i ∈ Kset J →
        loss t z (lift J A a P) i + chB J A a P z i =
          2^(J.card-1) * VcardCh J A a P i) := by
  intro n hn J A a hJ hA ha t ht
  refine ⟨fun f _ z i k => protects_iff _ i k, fun f hf => ?_, fun P _ => ?_⟩
  · rw [fixed_iff_G hn J A t ht f hf]; exact G_iff J A a hJ hA ha f hf
  · exact ⟨lift_mem_Fs J A a P, lift_fixed hn J A a ha t ht P,
      fun z i hi => conj3c hn J A a hJ hA ha t ht P z i hi⟩

end PEqualNP.Outside.L_meta_60470_aux

theorem PEqualNP.Outside.L_meta_60470 : ∀ n : Nat, 2 ≤ n →
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let W := Finset (Fin n)
  let compl := fun x : W => Finset.univ \ x
  let F := Finset.univ.filter (fun f : W → Bool => ∀ x, f (compl x) = !(f x))
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
  let protects := fun (i : Fin n) (k : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < k → ∀ (S : W) (p : Nat),
      (Finset.univ.erase i) ⊆ S →
      (let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ target : Fin n, ∃ j < L.length+C.size,
          ∀ x : W, lost x < w x → (C.wires (L.map (fun g => g x))).getD j false = neg target x) ↔
        S = Finset.univ)
  let flip := fun (i : Fin n) (x : W) => if i ∈ x then x.erase i else insert i x
  let Q := 2^(n-2)
  let w := fun (t : Nat) (z : W) (f : W → Bool) (x : W) =>
    if x = z ∨ x = compl z then t else t/2 + (if f x then 1 else 0)
  let margin := fun (v : W → Nat) (i : Fin n) =>
    ∑ x ∈ (Finset.univ : Finset W).filter (fun x => i ∉ x), min (v x) (v (flip i x))
  ∀ (J A : W) (a : Fin n), J.Nonempty → A ⊆ J → a ∉ J →
    let K := (Finset.univ : W) \ J
    let V := (K.erase a).powerset
    let rep := fun x : W => if a ∈ x then K \ x else x ∩ K
    let phase := fun (P : Finset W) (x : W) =>
      xor (decide (rep x ∈ P)) (decide (a ∈ x ∧ A.card % 2 = 0))
    let lift := fun (P : Finset W) (x : W) => xor (phase P x) (decide ((x ∩ A).card % 2 = 1))
    ∀ t : Nat, t % 2 = 1 →
      let loss := fun (z : W) (f : W → Bool) (i : Fin n) => t*Q - margin (w t z f) i
      let fixed := fun (f : W → Bool) => ∀ i ∈ J, loss ∅ f i = if i ∈ A then Q-1 else 0
      let change := fun (P : Finset W) (x : W) (i : Fin n) => phase P x ≠ phase P (flip i x)
      (∀ f ∈ F, ∀ (z : W) (i : Fin n) (k : Nat), protects i k (w t z f) ↔ k ≤ margin (w t z f) i) ∧
      (∀ f ∈ F, fixed f ↔ ∃! P : Finset W, P ⊆ V ∧
        ∀ x : W, x ≠ ∅ → x ≠ Finset.univ → f x = lift P x) ∧
      (∀ P ⊆ V, lift P ∈ F ∧ fixed (lift P) ∧ ∀ (z : W) (i : Fin n), i ∈ K →
        loss z (lift P) i + (if change P z i then 1 else 0) =
          2^(J.card-1) * (V.filter (fun y => change P y i)).card) := by
  intro n hn
  exact L_meta_60470_aux.aux_main n hn
