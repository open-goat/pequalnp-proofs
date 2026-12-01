import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_123641__k8

namespace Value641Shannon

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

theorem final_gates (v : List Bool) (k o0 o1 : ℕ) (hk : k < v.length) (h0 : o0 < v.length)
    (h1 : o1 < v.length) :
    (wiresFrom [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [v.length, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [v.length + 1, v.length + 2]⟩] v).getD (v.length + 3) false
      = ((!(v.getD k false) && v.getD o0 false) || (v.getD k false && v.getD o1 false)) := by
  have A : ∀ (t : List Bool) (i : ℕ), i < v.length → (v ++ t)[i]?.getD false = v[i]?.getD false := by
    intro t i h; rw [List.getElem?_append_left h]
  simp [wiresFrom, GateOp.eval, A _ _ hk, A _ _ h0, A _ _ h1]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem shannon (k : ℕ) : ∀ (f : (Fin k → Bool) → Bool) (m : ℕ), k ≤ m →
    ∃ (gs : List Gate) (out : ℕ), (∀ g ∈ gs, Ok g) ∧ gs.length + 4 ≤ 5 * 2 ^ k ∧
      out < m + gs.length ∧
      ∀ w : List Bool, w.length = m →
        (wiresFrom gs w).getD out false = f (fun i : Fin k => w.getD i false) := by
  induction k with
  | zero =>
    intro f m _
    refine ⟨[⟨if f (fun i => i.elim0) = true then GateOp.and else GateOp.or, []⟩], m, ?_, by simp,
      by simp, ?_⟩
    · intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      refine ⟨?_, by simp⟩
      by_cases h : f (fun i => i.elim0) = true <;> simp [h]
    · intro w hw
      have hf : (fun i : Fin 0 => w.getD i false) = (fun i => i.elim0) := Subsingleton.elim _ _
      rw [hf]
      by_cases h : f (fun i => i.elim0) = true <;>
        simp [wiresFrom, h, ← hw, GateOp.eval]
  | succ k ih =>
    intro f m hm
    obtain ⟨gs0, o0, ok0, len0, ho0, ev0⟩ :=
      ih (fun y => f (Fin.snoc y false)) m (by omega)
    obtain ⟨gs1, o1, ok1, len1, ho1, ev1⟩ :=
      ih (fun y => f (Fin.snoc y true)) (m + gs0.length) (by omega)
    let M := m + gs0.length + gs1.length
    refine ⟨gs0 ++ gs1 ++ [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [M, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [M + 1, M + 2]⟩], M + 3, ?_, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with (hg | hg) | hg | hg | hg | hg
      · exact ok0 g hg
      · exact ok1 g hg
      all_goals (subst hg; simp [Ok])
    · simp only [List.length_append, List.length_cons, List.length_nil]
      rw [pow_succ]; omega
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · intro w hw
      rw [wiresFrom_append, wiresFrom_append]
      set w1 := wiresFrom gs0 w with hw1
      set w2 := wiresFrom gs1 w1 with hw2
      have l1 : w1.length = m + gs0.length := by rw [hw1, length_wiresFrom, hw]
      have l2 : w2.length = M := by rw [hw2, length_wiresFrom, l1]
      have e0 : w2.getD o0 false = f (Fin.snoc (fun i : Fin k => w.getD i false) false) := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega)]; exact ev0 w hw
      have e1 : w2.getD o1 false = f (Fin.snoc (fun i : Fin k => w.getD i false) true) := by
        rw [ev1 w1 l1]
        congr 2; funext i
        exact getD_wiresFrom _ _ _ (by have := i.isLt; omega)
      have ek : w2.getD k false = w.getD k false := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega), hw1, getD_wiresFrom _ _ _ (by omega)]
      have hx : (fun i : Fin (k + 1) => w.getD i false)
          = Fin.snoc (fun i : Fin k => w.getD i false) (w.getD k false) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hx]
      have hk2 : k < w2.length := by omega
      have h02 : o0 < w2.length := by omega
      have h12 : o1 < w2.length := by omega
      rw [show M = w2.length from l2.symm, final_gates w2 k o0 o1 hk2 h02 h12, ek, e0, e1]
      cases w.getD k false <;> simp

end Value641Shannon

namespace Value641RepReads

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Value641Shannon
open PEqualNP.Represents

theorem wiresFrom_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    wiresFrom (gs ++ [g]) x = wiresFrom gs x ++
      [g.op.eval (g.inputs.map fun i => (wiresFrom gs x).getD i false)] := by
  rw [wiresFrom_append]; rfl

theorem getD_snoc (V : List Bool) (e : Bool) (i : ℕ) :
    (V ++ [e]).getD i false = if i = V.length then e else V.getD i false := by
  split_ifs with h
  · subst h; simp
  · rcases Nat.lt_or_gt_of_ne h with h | h
    · exact List.getD_append _ _ _ _ h
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem needed (n : ℕ) (gs : List Gate) (hg : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    ∀ N : Finset ℕ, ∃ N' : Finset ℕ, N'.card ≤ N.card + gs.length ∧
      ∀ x y : List Bool, x.length = n → y.length = n →
        (∀ i ∈ N', x.getD i false = y.getD i false) →
        ∀ i ∈ N, (wiresFrom gs x).getD i false = (wiresFrom gs y).getD i false := by
  induction gs using List.reverseRecOn with
  | nil => intro N; exact ⟨N, by simp, fun x y _ _ h => h⟩
  | append_singleton gs g ih =>
    intro N
    have hgs : ∀ g ∈ gs, g.inputs.length ≤ 2 := fun g' h => hg g' (List.mem_append_left _ h)
    have hg2 : g.inputs.length ≤ 2 := hg g (by simp)
    by_cases hm : n + gs.length ∈ N
    · obtain ⟨N', hc, hN⟩ := ih hgs (N.erase (n + gs.length) ∪ g.inputs.toFinset)
      refine ⟨N', ?_, fun x y hx hy h i hi => ?_⟩
      · have h1 := Finset.card_union_le (N.erase (n + gs.length)) g.inputs.toFinset
        have h2 := Finset.card_erase_of_mem hm
        have h3 := List.toFinset_card_le g.inputs
        have h4 : 0 < N.card := Finset.card_pos.2 ⟨_, hm⟩
        rw [List.length_append, List.length_singleton]
        omega
      · have H := hN x y hx hy h
        rw [wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc, length_wiresFrom,
          length_wiresFrom, hx, hy]
        split_ifs with hk
        · congr 1
          apply List.map_congr_left
          intro a ha
          exact H a (Finset.mem_union_right _ (List.mem_toFinset.2 ha))
        · exact H i (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hk, hi⟩))
    · obtain ⟨N', hc, hN⟩ := ih hgs N
      refine ⟨N', ?_, fun x y hx hy h i hi => ?_⟩
      · rw [List.length_append, List.length_singleton]; omega
      · rw [wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc, length_wiresFrom,
          length_wiresFrom, hx, hy]
        have hk : i ≠ n + gs.length := fun h => hm (h ▸ hi)
        rw [if_neg hk, if_neg hk]
        exact hN x y hx hy h i hi

theorem op_mono (g : Gate) (hop : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (S T : ℕ → Bool) (h : ∀ i, S i = true → T i = true)
    (he : g.op.eval (g.inputs.map S) = true) : g.op.eval (g.inputs.map T) = true := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop <;> rw [hop] at he ⊢
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id] at he ⊢
    exact fun i hi => h i (he i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id] at he ⊢
    obtain ⟨i, hi, hv⟩ := he
    exact ⟨i, hi, h i hv⟩

theorem mono (gs : List Gate) (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (x y : List Bool) (hl : x.length = y.length)
    (h : ∀ i, x.getD i false = true → y.getD i false = true) :
    ∀ i, (wiresFrom gs x).getD i false = true → (wiresFrom gs y).getD i false = true := by
  induction gs using List.reverseRecOn with
  | nil => exact h
  | append_singleton gs g ih =>
    have H := ih fun g' h' => hg g' (List.mem_append_left _ h')
    intro i
    rw [wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc, length_wiresFrom, length_wiresFrom,
      hl]
    split_ifs with hk
    · exact op_mono g (hg g (by simp)) _ _ H
    · exact H i

def inp (N : ℕ) (P : Finset ℕ) : List Bool := List.ofFn fun i : Fin N => decide ((i : ℕ) ∈ P)

theorem inp_getD (N : ℕ) (P : Finset ℕ) (i : ℕ) :
    (inp N P).getD i false = decide (i < N ∧ i ∈ P) := by
  unfold inp
  by_cases h : i < N <;> simp [List.getD_eq_getElem?_getD, h]

theorem oneEach_eq {n m : ℕ} (u : Fin n) (v : Fin m) :
    oneEach u v = inp (n + m) {(u : ℕ), n + (v : ℕ)} := by
  have hu := u.2
  have hv := v.2
  apply List.ext_getElem
  · simp [oneEach, inp]
  · intro i h1 h2
    simp only [oneEach, inp, List.length_append, List.length_ofFn] at h1 h2 ⊢
    by_cases hi : i < n
    · rw [List.getElem_append_left (by simpa using hi)]
      simp only [List.getElem_ofFn, Fin.ext_iff, Finset.mem_insert, Finset.mem_singleton,
        decide_eq_decide]
      omega
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_ofFn, List.length_ofFn, Fin.ext_iff, Finset.mem_insert,
        Finset.mem_singleton, decide_eq_decide]
      omega

def forcedL {n m : ℕ} (A : Fin n → Fin m → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun u => ∃ v, A u v = true ∧ ∃ u', A u' v = false

def forcedR {n m : ℕ} (A : Fin n → Fin m → Bool) : Finset (Fin m) :=
  Finset.univ.filter fun v => ∃ u, A u v = true ∧ ∃ w, A u w = false

theorem reads_le {n m s : ℕ} (A : Fin n → Fin m → Bool) (h : RepSizeAtMost A s) :
    (forcedL A).card + (forcedR A).card ≤ s + 1 := by
  obtain ⟨C, hC, hs, hR⟩ := h
  obtain ⟨S, hcard, hS⟩ := needed (n + m) C.gates (fun g hg => (hC g hg).2) {C.output}
  have hop : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) :=
    fun g hg => (hC g hg).1
  have hev : ∀ P, C.eval (inp (n + m) P) =
      (wiresFrom C.gates (inp (n + m) P)).getD C.output false := fun P => rfl

  have hoff : ∀ P w, w ∉ S → C.eval (inp (n + m) P) = C.eval (inp (n + m) (P.erase w)) := by
    intro P w hw
    rw [hev, hev]
    refine hS _ _ (by simp [inp]) (by simp [inp]) (fun i hi => ?_) _ (Finset.mem_singleton_self _)
    rw [inp_getD, inp_getD, decide_eq_decide, Finset.mem_erase]
    have : i ≠ w := fun e => hw (e ▸ hi)
    tauto
  have hmono : ∀ P Q : Finset ℕ, P ⊆ Q → C.eval (inp (n + m) P) = true →
      C.eval (inp (n + m) Q) = true := by
    intro P Q hPQ
    rw [hev, hev]
    refine mono C.gates hop _ _ (by simp [inp]) (fun i => ?_) _
    rw [inp_getD, inp_getD, decide_eq_true_eq, decide_eq_true_eq]
    exact fun ⟨a, b⟩ => ⟨a, hPQ b⟩
  have hA : ∀ (u : Fin n) (v : Fin m), C.eval (inp (n + m) {(u : ℕ), n + (v : ℕ)}) = A u v := by
    intro u v
    rw [← oneEach_eq]; exact hR u v
  have hL : ∀ u ∈ forcedL A, (u : ℕ) ∈ S := by
    intro u hu
    obtain ⟨v, h1, u', h2⟩ := (Finset.mem_filter.1 hu).2
    by_contra hw
    have e := hoff {(u : ℕ), n + (v : ℕ)} u hw
    rw [hA, h1] at e
    have := hmono _ {(u' : ℕ), n + (v : ℕ)} (fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      tauto) e.symm
    rw [hA, h2] at this
    exact Bool.noConfusion this
  have hRr : ∀ v ∈ forcedR A, n + (v : ℕ) ∈ S := by
    intro v hv
    obtain ⟨u, h1, w, h2⟩ := (Finset.mem_filter.1 hv).2
    by_contra hw
    have e := hoff {(u : ℕ), n + (v : ℕ)} (n + v) hw
    rw [hA, h1] at e
    have := hmono _ {(u : ℕ), n + (w : ℕ)} (fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      tauto) e.symm
    rw [hA, h2] at this
    exact Bool.noConfusion this
  have hsub : (forcedL A).image (fun u : Fin n => (u : ℕ)) ∪
      (forcedR A).image (fun v : Fin m => n + (v : ℕ)) ⊆ S := by
    intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hi; exact hL u hu
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi; exact hRr v hv
  have hdis : Disjoint ((forcedL A).image (fun u : Fin n => (u : ℕ)))
      ((forcedR A).image (fun v : Fin m => n + (v : ℕ))) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨v, _, hv⟩ := Finset.mem_image.1 h2
    have := u.2
    omega
  have hcc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ (fun a b h => Fin.ext h),
    Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using h))] at hcc
  rw [Finset.card_singleton] at hcard
  have : C.gates.length ≤ s := hs
  omega

end Value641RepReads
namespace From11165For123641
namespace Basis1868
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev Sig := Nat × Nat
def top : Nat := 0xffffffff
def bnot (x : Nat) : Nat := x ^^^ top
def zero : Sig := (0, 0)
def one : Sig := (top, top)
def target : Sig := (top, 0)
def neg (a : Sig) : Sig := (bnot a.1, bnot a.2)
def bin (isOr : Bool) (a b : Sig) : Sig :=
  if isOr then (a.1 ||| b.1, a.2 ||| b.2) else (a.1 &&& b.1, a.2 &&& b.2)
def sep (d : Bool) (a : Sig) : Nat :=
  if d then a.1 ^^^ a.2 else a.1 &&& bnot a.2
def Valid1 (x : Nat) : Prop := ∀ j, 32 ≤ j → x.testBit j = false
def Valid (a : Sig) : Prop := Valid1 a.1 ∧ Valid1 a.2
def proper (a : Sig) : Prop := Valid a ∧ a ≠ zero ∧ a ≠ one
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma top_eq_pow : top = 2 ^ 16 * 2 ^ 16 - 1 := by decide
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma pow_add_testBit (a b j : Nat) : (2 ^ a * 2 ^ b - 1).testBit j = decide (j < a + b) := by
  rw [← Nat.pow_add, Nat.testBit_two_pow_sub_one]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma testBit_top (j : Nat) : top.testBit j = decide (j < 32) := by
  rw [top_eq_pow]; exact pow_add_testBit 16 16 j
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma testBit_bnot {x : Nat} (hx : Valid1 x) (j : Nat) :
    (bnot x).testBit j = if j < 32 then !(x.testBit j) else false := by
  simp only [bnot, Nat.testBit_xor, testBit_top]
  by_cases hj : j < 32
  · simp [hj]
  · simp [hj, hx j (by omega)]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma valid1_zero : Valid1 0 := fun _ _ => Nat.zero_testBit _
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma valid1_top : Valid1 top := fun j hj => by rw [testBit_top]; simp [show ¬ j < 32 by omega]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma valid1_bnot {x : Nat} (hx : Valid1 x) : Valid1 (bnot x) := fun j hj => by
  rw [testBit_bnot hx]; simp [show ¬ j < 32 by omega]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma valid1_and {x y : Nat} (hx : Valid1 x) : Valid1 (x &&& y) := fun j hj => by
  rw [Nat.testBit_and, hx j hj]; rfl
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma valid1_or {x y : Nat} (hx : Valid1 x) (hy : Valid1 y) : Valid1 (x ||| y) := fun j hj => by
  rw [Nat.testBit_or, hx j hj, hy j hj]; rfl
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma lt_pow_mul_testBit {a b x j : Nat} (hx : x < 2 ^ a * 2 ^ b) (hj : a + b ≤ j) :
    x.testBit j = false := by
  rw [← Nat.pow_add] at hx
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hj))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma valid1_of_le_top {x : Nat} (h : x ≤ top) : Valid1 x := fun j hj => by
  have hlt : x < 2 ^ 16 * 2 ^ 16 := by
    have hp : 0 < 2 ^ 16 * 2 ^ 16 := by decide
    rw [top_eq_pow] at h; omega
  exact lt_pow_mul_testBit hlt hj
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma valid_zero : Valid zero := ⟨valid1_zero, valid1_zero⟩
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma valid_one : Valid one := ⟨valid1_top, valid1_top⟩
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma valid_target : Valid target := ⟨valid1_top, valid1_zero⟩
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma valid_neg {a : Sig} (ha : Valid a) : Valid (neg a) := ⟨valid1_bnot ha.1, valid1_bnot ha.2⟩
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma valid_bin {d : Bool} {a b : Sig} (ha : Valid a) (hb : Valid b) : Valid (bin d a b) := by
  cases d
  · exact ⟨valid1_and ha.1, valid1_and ha.2⟩
  · exact ⟨valid1_or ha.1 hb.1, valid1_or ha.2 hb.2⟩
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma bin_comm (d : Bool) (a b : Sig) : bin d a b = bin d b a := by
  cases d
  · simp [bin, Nat.and_comm]
  · simp [bin, Nat.or_comm]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma bin_laws {a : Sig} (ha : Valid a) :
    bin false a one = a ∧ bin true a zero = a ∧
    bin false a zero = zero ∧ bin true a one = one ∧
    bin false a a = a ∧ bin true a a = a := by
  obtain ⟨p, n⟩ := a
  obtain ⟨hp, hn⟩ := ha
  have land_top {x : Nat} (hx : Valid1 x) : x &&& top = x := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, testBit_top]
    by_cases hj : j < 32 <;> simp [hj]
    exact hx j (by omega)
  have lor_top {x : Nat} (hx : Valid1 x) : x ||| top = top := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_or, testBit_top]
    by_cases hj : j < 32 <;> simp [hj]
    exact hx j (by omega)
  simp [bin, one, zero, land_top hp, land_top hn, lor_top hp, lor_top hn]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma neg_laws : neg zero = one ∧ neg one = zero := by
  have h1 : bnot 0 = top := by simp [bnot]
  have h2 : bnot top = 0 := by simp [bnot]
  exact ⟨Prod.ext h1 h1, Prod.ext h2 h2⟩
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma target_proper : proper target :=
  ⟨valid_target, by unfold target zero top; decide, by unfold target one top; decide⟩
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
inductive Live : Nat → Nat → Finset Sig → Prop
  | stop : Live 0 0 {target}
  | unary {k t : Nat} {U : Finset Sig} {a : Sig} (ha : proper a)
      (hfresh : neg a ∉ insert a U) (tail : Live k t (insert (neg a) U)) :
      Live (k + 1) (t + 1) (insert a U)
  | binary {k t : Nat} {U : Finset Sig} {a b : Sig} {d : Bool}
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live k t (insert (bin d a b) U)) :
      Live (k + 1) t (insert a (insert b U))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma live_proper {k t S} (h : Live k t S) : ∀ a ∈ S, proper a := by
  induction h with
  | stop => simpa using target_proper
  | unary ha _ _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb _ _ _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma live_size {k t S} (h : Live k t S) : t ≤ k ∧ S.card + t ≤ k + 1 := by
  induction h with
  | stop => simp
  | @unary k t U a _ hf _ ih =>
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega, by omega⟩
  | @binary k t U a b d _ _ _ hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega, by omega⟩
open PEqualNP.CircuitLowerBounds
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (bin false) one
  | .or => xs.foldr (bin true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma valid_getD {w : List Sig} (hw : ∀ a ∈ w, Valid a) (i : Nat) : Valid (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact valid_zero
  | some a => exact hw a (List.mem_of_getElem? h)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma gv_valid {w : List Sig} (hw : ∀ a ∈ w, Valid a) (g : Gate) : Valid (gv w g) := by
  obtain ⟨o, l⟩ := g
  cases o with
  | and =>
    change Valid ((l.map (fun i => w.getD i zero)).foldr (bin false) one)
    induction l with
    | nil => exact valid_one
    | cons i l ih => exact valid_bin (valid_getD hw i) ih
  | or =>
    change Valid ((l.map (fun i => w.getD i zero)).foldr (bin true) zero)
    induction l with
    | nil => exact valid_zero
    | cons i l ih => exact valid_bin (valid_getD hw i) ih
  | not =>
    cases l with
    | nil => exact valid_neg valid_zero
    | cons i _ => exact valid_neg (valid_getD hw i)
  | mod _ => exact valid_zero
  | maj => exact valid_zero
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬ proper v
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma get_rep (w : List Sig) (i : Nat) : represented w (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact Or.inr (fun h => h.2.1 rfl)
  | some a => exact Or.inl (List.mem_of_getElem? h)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma operand_cases {w : List Sig} {a : Sig} (hva : Valid a) (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hva, hz, ho⟩), hva, hz, ho⟩)
def witness (w : List Sig) (z : Sig) : Prop :=
  (∃ a ∈ w, proper a ∧ z = neg a) ∨
  (∃ d a b, a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma bin_rep {w a b} (d : Bool) (hva : Valid a) (hvb : Valid b)
    (ha : represented w a) (hb : represented w b) :
    represented w (bin d a b) ∨ witness w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.2.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2.2 rfl)
  obtain ⟨a1, a0, az, ao, aa, aa'⟩ := bin_laws hva
  obtain ⟨b1, b0, bz, bo, bb, bb'⟩ := bin_laws hvb
  rcases operand_cases hva ha with rfl | rfl | ⟨ham, hap⟩
  · rw [bin_comm]; cases d <;> simp_all
  · rw [bin_comm]; cases d <;> simp_all
  rcases operand_cases hvb hb with rfl | rfl | ⟨hbm, hbp⟩
  · cases d <;> simp_all
  · cases d <;> simp_all
  by_cases he : a = b
  · subst b; cases d <;> simp_all
  exact Or.inr (Or.inr ⟨d, a, b, ham, hbm, hap, hbp, he, rfl⟩)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma gate_rep {w : List Sig} (hw : ∀ a ∈ w, Valid a) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    represented w (gv w g) ∨ witness w (gv w g) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have rz : represented w zero := Or.inr (fun h => h.2.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2.2 rfl)
  have nx (a : Sig) (hva : Valid a) (ha : represented w a) :
      represented w (neg a) ∨ witness w (neg a) := by
    rcases operand_cases hva ha with rfl | rfl | ⟨hm, hp⟩
    · exact Or.inl (neg_laws.1 ▸ ro)
    · exact Or.inl (neg_laws.2 ▸ rz)
    · exact Or.inr (Or.inl ⟨a, hm, hp, rfl⟩)
  cases l with
  | nil =>
    rcases ho with rfl | rfl | rfl
    · exact Or.inl ro
    · exact Or.inl rz
    · exact nx _ valid_zero rz
  | cons i l =>
    cases l with
    | nil =>
      rcases ho with rfl | rfl | rfl
      · simpa only [gv, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
          (bin_laws (valid_getD hw i)).1] using Or.inl (b := witness w (w.getD i zero)) (get_rep w i)
      · simpa only [gv, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
          (bin_laws (valid_getD hw i)).2.1] using Or.inl (b := witness w (w.getD i zero)) (get_rep w i)
      · exact nx _ (valid_getD hw i) (get_rep w i)
    | cons j l =>
      cases l with
      | cons _ _ => simp at hl
      | nil =>
        rcases ho with rfl | rfl | rfl
        · simpa only [gv, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
            (bin_laws (valid_getD hw j)).1] using
            bin_rep false (valid_getD hw i) (valid_getD hw j) (get_rep w i) (get_rep w j)
        · simpa only [gv, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
            (bin_laws (valid_getD hw j)).2.1] using
            bin_rep true (valid_getD hw i) (valid_getD hw j) (get_rep w i) (get_rep w j)
        · exact nx _ (valid_getD hw i) (get_rep w i)
def bit (side : Bool) (i : Fin 32) (a : Sig) : Bool :=
  (if side then a.1 else a.2).testBit i.val
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma bit_zero (s i) : bit s i zero = false := by cases s <;> simp [bit, zero]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma bit_one (s i) : bit s i one = true := by
  cases s <;> simp [bit, one, testBit_top, i.isLt]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma bit_neg (s i) {a : Sig} (ha : Valid a) : bit s i (neg a) = !(bit s i a) := by
  cases s
  · simp [bit, neg, testBit_bnot ha.2, i.isLt]
  · simp [bit, neg, testBit_bnot ha.1, i.isLt]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma bit_bin (s i d) (a b : Sig) : bit s i (bin d a b) =
    (if d then bit s i a || bit s i b else bit s i a && bit s i b) := by
  cases s <;> cases d <;> simp [bit, bin, Nat.testBit_and, Nat.testBit_or]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma b_read (s i) (w : List Sig) (j : Nat) :
    (w.map (bit s i)).getD j false = bit s i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _ _).symm
  | some a => rfl
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma run_bit (s i) (g : Gate) (w : List Sig) (hw : ∀ a ∈ w, Valid a)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit s i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit s i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _ _
    | cons a l ih =>
      change bit s i (bin false _ _) = (_ && _)
      rw [bit_bin]; exact congrArg (fun x => bit s i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _ _
    | cons a l ih =>
      change bit s i (bin true _ _) = (_ || _)
      rw [bit_bin]; exact congrArg (fun x => bit s i (w.getD a zero) || x) ih
  · cases l with
    | nil => exact (bit_neg s i valid_zero).trans (by rw [bit_zero]; rfl)
    | cons a l => exact bit_neg s i (valid_getD hw a)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma execute_bits (gs : List Gate) (s i) (w : List Sig) (hw : ∀ a ∈ w, Valid a)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit s i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)])
      (w.map (bit s i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have hw' : ∀ a ∈ w ++ [gv w g], Valid a := by
      intro a ha; rcases List.mem_append.mp ha with ha | ha
      · exact hw a ha
      · simp only [List.mem_singleton] at ha; exact ha ▸ gv_valid hw g
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ hw' (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit s i g w hw (hg g (by simp))]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma execute_valid (gs : List Gate) (w : List Sig) (hw : ∀ a ∈ w, Valid a) :
    ∀ a ∈ execute gs w, Valid a := by
  induction gs generalizing w with
  | nil => exact hw
  | cons g gs ih =>
    apply ih (w ++ [gv w g])
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hw a ha
    · simp only [List.mem_singleton] at ha; exact ha ▸ gv_valid hw g
def scanPairs {α : Type} (p : α → α → Bool) : List α → Bool
  | [] => false
  | a :: t => t.any (p a) || scanPairs p t
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma scanPairs_complete {α : Type} (p : α → α → Bool) {a b : α} {v : List α}
    (ha : a ∈ v) (hb : b ∈ v) (hne : a ≠ b)
    (hab : p a b = true) (hba : p b a = true) : scanPairs p v = true := by
  induction v with
  | nil => simp at ha
  | cons h v ih =>
    simp only [scanPairs, Bool.or_eq_true]
    by_cases eqA : a = h
    · subst h; exact Or.inl (List.any_eq_true.mpr ⟨b, (List.mem_cons.mp hb).resolve_left (Ne.symm hne), hab⟩)
    · have ha' := (List.mem_cons.mp ha).resolve_left eqA
      by_cases eqB : b = h
      · subst h; exact Or.inl (List.any_eq_true.mpr ⟨a, ha', hba⟩)
      · exact Or.inr (ih ha' ((List.mem_cons.mp hb).resolve_left eqB))
end Basis1868
namespace Conflict1868
open Basis1868

abbrev I := Fin 32
abbrev P (a : Sig) (p : I) := bit true p a
abbrev N (a : Sig) (n : I) := bit false n a
def D (p n : I) (a : Sig) : Prop := P a p ≠ N a n
def op (d x y : Bool) : Bool := if d then x || y else x && y

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma bop (s i d a b) : bit s i (bin d a b) = op d (bit s i a) (bit s i b) := bit_bin s i d a b
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma d_bin {d p n a b} (hd : D p n (bin d a b)) : D p n a ∨ D p n b := by
  by_contra! hn
  apply hd
  unfold P N
  rw [bop,bop]
  exact congrArg₂ (op d) (not_ne_iff.mp hn.1) (not_ne_iff.mp hn.2)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma d_neg {p n a} (hv : Valid a) : D p n (neg a) ↔ D p n a := by
  unfold D P N
  rw [bit_neg _ _ hv,bit_neg _ _ hv]
  cases bit true p a <;> cases bit false n a <;> decide

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma pair_sep {k t S} (hl : Live k t S) (p n : I) : ∃ a ∈ S, D p n a := by
  induction hl with
  | stop =>
    refine ⟨target, by simp, ?_⟩
    simp [D,P,N,bit,target,testBit_top,p.isLt]
  | unary ha _ _ ih =>
    obtain ⟨c,hc,h⟩ := ih
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact ⟨_, Finset.mem_insert_self _ _, (d_neg ha.1).mp h⟩
    · exact ⟨_, Finset.mem_insert_of_mem hc, h⟩
  | binary ha hb _ _ _ ih =>
    obtain ⟨c,hc,h⟩ := ih
    rcases Finset.mem_insert.mp hc with rfl | hc
    · rcases d_bin h with h | h
      · exact ⟨_, Finset.mem_insert_self _ _, h⟩
      · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), h⟩
    · exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc),h⟩

end Conflict1868
namespace Free1868
open Basis1868
open Conflict1868

def flip (s : Bool) (a : Sig) := if s then neg a else a
def sign (a : Sig) := bit true 0 a
def can (a : Sig) := flip (sign a) a

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma neg2 (a : Sig) : neg (neg a) = a := by
  obtain ⟨u,v⟩ := a
  simp [neg,bnot,Nat.xor_assoc]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma flip2 (s a) : flip s (flip s a) = a := by cases s <;> simp [flip,neg2]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma flipFalse (a) : flip false a = a := rfl
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma vf {a} (s) (h : Valid a) : Valid (flip s a) := by cases s <;> first | exact h | exact valid_neg h
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma sign_neg {a} (h : Valid a) : sign (neg a) = !sign a := bit_neg true 0 h
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma can_neg {a} (v : Valid a) : can (neg a) = can a := by
  unfold can
  rw [sign_neg v]
  cases sign a <;> simp [flip,neg2]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma can_flip {a} (s) (v : Valid a) : can (flip s a) = can a := by
  cases s with
  | false => rfl
  | true => exact can_neg v
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma can2 {a} (v : Valid a) : can (can a) = can a := can_flip _ v
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma recover (a) : flip (sign a) (can a) = a := flip2 _ _
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma can_zero : can zero = zero := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma can_one : can one = zero := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma flipProper (s) {a} (ha : proper a) : proper (flip s a) := by
  cases s
  · exact ha
  · refine ⟨valid_neg ha.1,?_,?_⟩
    · intro h
      exact ha.2.2 ((neg2 a).symm.trans ((congrArg neg h).trans neg_laws.1))
    · intro h
      exact ha.2.1 ((neg2 a).symm.trans ((congrArg neg h).trans neg_laws.2))
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma canProper {a} (h : proper a) : proper (can a) := flipProper _ h

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma sameClass {a b} (h : can a = can b) : a = b ∨ a = neg b := by
  have ha := recover a
  rw [h] at ha
  unfold can at ha
  cases ea : sign a <;> cases eb : sign b <;> simp [ea,eb,flip,neg2] at ha <;> aesop

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma bin_neg_self (d : Bool) {a} (h : Valid a) :
    bin d a (neg a) = (if d then one else zero) := by
  have op {x : Nat} (hx : Valid1 x) :
      x &&& bnot x = 0 ∧ x ||| bnot x = top := by
    constructor <;> apply Nat.eq_of_testBit_eq <;> intro j <;>
      simp only [Nat.testBit_and,Nat.testBit_or,testBit_bnot hx,testBit_top,Nat.zero_testBit] <;>
      by_cases hj : j < 32
    all_goals first | (rw [hx j (by omega)] <;> simp [hj]) | (cases x.testBit j <;> simp [hj])
  cases d
  · exact Prod.ext (op h.1).1 (op h.2).1
  · exact Prod.ext (op h.1).2 (op h.2).2

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma distinctClass {d a b} (ha : proper a) (hab : a ≠ b) (hg : proper (bin d a b)) :
    can a ≠ can b := by
  intro h
  rcases sameClass h with e | e
  · exact hab e
  · have eb : b = neg a := by rw [e,neg2]
    rw [eb,bin_neg_self _ ha.1] at hg
    cases d
    · exact hg.2.1 rfl
    · exact hg.2.2 rfl

def blend (d s t : Bool) (a b : Sig) := can (bin d (flip s a) (flip t b))

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
inductive BL : Nat → Finset Sig → Prop where
  | stop : BL 0 {can target}
  | step {k U a b d s t} (ha : proper a) (hb : proper b)
      (ac : can a = a) (bc : can b = b) (hab : a ≠ b)
      (fresh : blend d s t a b ∉ insert a (insert b U))
      (tail : BL k (insert (blend d s t a b) U)) : BL (k+1) (insert a (insert b U))

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma compress {k t S} (l : Live k t S) :
    ∃ j T, j+t ≤ k ∧ BL j T ∧ T ⊆ S.image can := by
  induction l with
  | stop => exact ⟨0,_,by omega,BL.stop,by simp⟩
  | @unary k t U a ha _ _ ih =>
    obtain ⟨j,T,le,h,sub⟩ := ih
    refine ⟨j,T,by omega,h,?_⟩
    simpa only [Finset.image_insert,can_neg ha.1] using sub
  | @binary k t U a b d ha hb hab _ tail ih =>
    obtain ⟨j,T,le,h,sub⟩ := ih
    let g := bin d a b
    let z := can g
    let w := insert (can a) (insert (can b) (U.image can))
    have hsource : (insert a (insert b U)).image can = w := by simp [w]
    rw [hsource]
    have hs : T ⊆ insert z (U.image can) := by simpa [g,z] using sub
    by_cases need : z ∈ T ∧ z ∉ w
    · have hu : T.erase z ⊆ U.image can := by
        intro c hc
        exact (Finset.mem_insert.mp (hs (Finset.mem_of_mem_erase hc))).resolve_left (Finset.ne_of_mem_erase hc)
      have hp : proper g := live_proper tail _ (Finset.mem_insert_self ..)
      have nz := distinctClass ha hab hp
      have id : blend d (sign a) (sign b) (can a) (can b) = z := by
        simp [blend,recover,z,g]
      have out : BL j (insert (blend d (sign a) (sign b) (can a) (can b)) (T.erase z)) := by
        rw [id,Finset.insert_erase need.1]; exact h
      have fresh : blend d (sign a) (sign b) (can a) (can b) ∉ insert (can a) (insert (can b) (T.erase z)) := by
        rw [id]
        intro zz
        apply need.2
        simp only [Finset.mem_insert] at zz ⊢
        simp only [w,Finset.mem_insert]
        exact zz.imp_right (fun e => e.imp_right (fun h => hu h))
      refine ⟨j+1,_,by omega,BL.step (canProper ha) (canProper hb) (can2 ha.1) (can2 hb.1) nz fresh out,?_⟩
      exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ hu)
    · refine ⟨j,T,by omega,h,?_⟩
      intro c hc
      rcases Finset.mem_insert.mp (hs hc) with rfl | hU
      · exact Classical.byContradiction (fun hn => need ⟨hc,hn⟩)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma BL.forms {k S} (l : BL k S) : ∀ a ∈ S, proper a ∧ can a = a := by
  induction l with
  | stop => simpa using And.intro (canProper target_proper) (can2 valid_target)
  | step ha hb ca cb _ _ _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨⟨ha,ca⟩,⟨hb,cb⟩,fun a h => ih _ (Finset.mem_insert_of_mem h)⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma neg_ne {a} (hv : Valid a) : neg a ≠ a := by
  intro h
  have eq := sign_neg hv
  rw [h] at eq
  cases e : sign a <;> simp [e] at eq

def Present (n : Nat) (S : Finset Sig) := ∃ t, Live (n+t) t S

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma insertFlip {n a U} (s : Bool) (ha : proper a)
    (hf : s = true → neg a ∉ insert a U) (h : Present n (insert (flip s a) U)) :
    Present n (insert a U) := by
  cases s
  · exact h
  · obtain ⟨t,hl⟩ := h
    exact ⟨t+1,by simpa [Nat.add_assoc] using Live.unary ha (hf rfl) hl⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma BL.expand {j S} (l : BL j S) : Present j S := by
  induction l with
  | stop =>
    have eq : can target = neg target := by decide +kernel
    rw [eq]
    have hf : neg (neg target) ∉ insert (neg target) (∅ : Finset Sig) := by
      rw [neg2]; simp [Ne.symm (neg_ne valid_target)]
    have t : Live 0 0 (insert (neg (neg target)) ∅) := by rw [neg2]; exact Live.stop
    exact ⟨1,Live.unary (flipProper true target_proper) hf t⟩
  | @step k U a b d s t ha hb ca cb ne fresh tail ih =>
    let x := flip s a
    let y := flip t b
    let g := bin d x y
    let z := can g
    change z ∉ insert a (insert b U) at fresh
    change Present k (insert z U) at ih
    have cx : can x = a := (can_flip s ha.1).trans ca
    have cy : can y = b := (can_flip t hb.1).trans cb
    have vg : Valid g := valid_bin (vf _ ha.1) (vf _ hb.1)
    have zu : z ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have canonU (c) (hc : c ∈ U) : can c = c := (tail.forms c (Finset.mem_insert_of_mem hc)).2
    have gz : proper z := (tail.forms _ (Finset.mem_insert_self ..)).1
    have hg : proper g := recover g ▸ flipProper (sign g) gz
    have go := insertFlip (sign g) hg (by
      intro act h
      rcases Finset.mem_insert.mp h with gg | inu
      · exact neg_ne vg gg
      · have zz : z = neg g := by change flip (sign g) g = _; rw [act]; rfl
        exact zu (zz ▸ inu)) ih
    have xy : x ≠ y := fun eq => ne (cx.symm.trans ((congrArg can eq).trans cy))
    have gfresh : g ∉ insert x (insert y U) := by
      intro h
      rcases Finset.mem_insert.mp h with hh | h
      · have za : z = a := (congrArg can hh).trans cx
        exact fresh (Finset.mem_insert.mpr (Or.inl za))
      rcases Finset.mem_insert.mp h with hh | inu
      · have zb : z = b := (congrArg can hh).trans cy
        exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl zb)))
      · apply zu
        change can g ∈ U
        rwa [canonU g inu]
    obtain ⟨negCount,live⟩ := go
    have go2 : Present (k+1) (insert x (insert y U)) := by
      refine ⟨negCount,?_⟩
      convert Live.binary (flipProper s ha) (flipProper t hb) xy gfresh live using 1 <;> omega
    have nap : neg a ∉ U := by
      intro hh
      have eq := canonU (neg a) hh
      rw [can_neg ha.1,ca] at eq
      exact neg_ne ha.1 eq.symm
    have nbp : neg b ∉ U := by
      intro hh
      have eq := canonU (neg b) hh
      rw [can_neg hb.1,cb] at eq
      exact neg_ne hb.1 eq.symm
    have xa := insertFlip s ha (U := insert y U) (fun _ hh => by
      rcases Finset.mem_insert.mp hh with eq | hh
      · exact neg_ne ha.1 eq
      rcases Finset.mem_insert.mp hh with eq | hh
      · exact ne (ca.symm.trans ((can_neg ha.1).symm.trans ((congrArg can eq).trans cy)))
      · exact nap hh) go2
    rw [Finset.insert_comm] at xa
    rw [Finset.insert_comm]
    apply insertFlip t hb _ xa
    intro act hh
    rcases Finset.mem_insert.mp hh with eq | hh
    · exact neg_ne hb.1 eq
    rcases Finset.mem_insert.mp hh with eq | hh
    · exact ne ((cb.symm.trans ((can_neg hb.1).symm.trans ((congrArg can eq).trans ca))).symm)
    · exact nbp hh
end Free1868
namespace FreeSearch1868
open Basis1868
open Conflict1868 Free1868

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma negFlip (u : Bool) (a : Sig) : neg (flip u a) = flip (!u) a := by
  cases u <;> simp [From11165For123641.Free1868.flip,neg2]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma deM {a b} (ha : Valid a) (hb : Valid b) :
    neg (bin true a b) = bin false (neg a) (neg b) := by
  apply Prod.ext <;> apply Nat.eq_of_testBit_eq <;> intro i
  · change (bnot (a.1 ||| b.1)).testBit i = ((bnot a.1) &&& (bnot b.1)).testBit i
    simp only [testBit_bnot (valid1_or ha.1 hb.1),Nat.testBit_or,Nat.testBit_and,testBit_bnot ha.1,testBit_bnot hb.1]
    by_cases e : i < 32 <;> simp [e]
  · change (bnot (a.2 ||| b.2)).testBit i = ((bnot a.2) &&& (bnot b.2)).testBit i
    simp only [testBit_bnot (valid1_or ha.2 hb.2),Nat.testBit_or,Nat.testBit_and,testBit_bnot ha.2,testBit_bnot hb.2]
    by_cases e : i < 32 <;> simp [e]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma flipBlend {a b} (ha : Valid a) (hb : Valid b) (d s t : Bool) :
    ∃ u v, blend false u v a b = blend d s t a b := by
  cases d
  · exact ⟨s,t,rfl⟩
  · refine ⟨!s,!t,?_⟩
    unfold blend
    rw [← negFlip,← negFlip,← deM (vf s ha) (vf t hb),can_neg (valid_bin (vf s ha) (vf t hb))]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma blend_symm (d s t a b) : blend d s t a b = blend d t s b a := by unfold blend; rw [bin_comm]

def keep (a b : Sig) (u v : Bool) (c : Sig) := (c != a || u) && (c != b || v)
def next (v : List Sig) (a b z : Sig) (l r : Bool) := z :: v.filter (keep a b l r)
def oneB (v : List Sig) (go : List Sig → Bool) (a b : Sig) (s t : Bool) :=
  let z := blend false s t a b
  z != zero && !(v.contains z) &&
  ([false,true].any fun l => [false,true].any fun r => go (next v a b z l r))
def pairB (v : List Sig) (go : List Sig → Bool) (a b : Sig) :=
  [false,true].any fun s => [false,true].any fun t => oneB v go a b s t

def baseTest (v : List Sig) := v == [can target]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma tailState {a b z : Sig} {U : Finset Sig} {v : List Sig} (nd : v.Nodup)
    (rep : v.toFinset = insert a (insert b U)) (fresh : z ∉ insert a (insert b U)) :
    let w := next v a b z (decide (a ∈ U)) (decide (b ∈ U))
    w.Nodup ∧ w.toFinset = insert z U := by
  classical
  dsimp only
  have ff : (v.filter (keep a b (decide (a ∈ U)) (decide (b ∈ U)))).toFinset = U := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,keep,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne]
    have mem : c ∈ v ↔ c = a ∨ c = b ∨ c ∈ U := by rw [← List.mem_toFinset,rep]; simp
    rw [mem]
    by_cases ea : c = a <;> by_cases eb : c = b <;> simp_all
  constructor
  · apply List.nodup_cons.mpr
    exact ⟨fun h => fresh (rep ▸ List.mem_toFinset.mpr (List.mem_of_mem_filter h)),nd.filter _⟩
  · simpa only [next,List.toFinset_cons,ff]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma anyBool {f : Bool → Bool} (a) (h : f a = true) : [false,true].any f = true :=
  List.any_eq_true.mpr ⟨a,by cases a <;> simp,h⟩

end FreeSearch1868
namespace Cuts1868
open Basis1868
open Conflict1868 Free1868 FreeSearch1868
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma oneStep {k S} (l : BL k S) (m : Nat) (hm : k ≤ m+1) (v : List Sig) (nd : v.Nodup)
    (rep : v.toFinset = S) (go : List Sig → Bool)
    (hyp : ∀ w, w.Nodup → ∀ j ≤ m, BL j w.toFinset → go w = true) :
    (baseTest v || scanPairs (pairB v go) v) = true := by
  cases l with
  | stop =>
    have hv : v = [can target] := List.perm_singleton.mp
      (List.perm_of_nodup_nodup_toFinset_eq nd (by simp) (by simpa using rep))
    subst v; simp [baseTest]
  | @step j U a b d s t ha hb ca cb hab fresh tail =>
    let z := blend d s t a b
    apply Bool.or_eq_true_iff.mpr; right
    have va : a ∈ v := List.mem_toFinset.mp (rep ▸ Finset.mem_insert_self ..)
    have vb : b ∈ v := List.mem_toFinset.mp (rep ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have yes (x y : Sig) (u w : Bool) (id : blend false u w x y = z)
        (eqS : v.toFinset = insert x (insert y U)) : pairB v go x y = true := by
      apply anyBool u
      apply anyBool w
      have nz : z ≠ zero := (tail.forms _ (Finset.mem_insert_self ..)).1.2.1
      have nv : z ∉ v := fun h => fresh (rep ▸ List.mem_toFinset.mpr h)
      have nn : !(v.contains z) = true := by simpa using nv
      simp only [oneB,id,Bool.and_eq_true,bne_iff_ne]
      refine ⟨⟨nz,nn⟩,?_⟩
      apply anyBool (decide (x∈U))
      apply anyBool (decide (y∈U))
      have fr : z ∉ insert x (insert y U) := fun hh => nv (List.mem_toFinset.mp (eqS ▸ hh))
      obtain ⟨nw,pw⟩ := tailState nd eqS fr
      exact hyp _ nw j (by omega) (pw ▸ tail)
    obtain ⟨u,w,id⟩ := flipBlend ha.1 hb.1 d s t
    apply scanPairs_complete _ va vb hab
    · exact yes a b u w id rep
    · exact yes b a w u ((blend_symm false w u b a).trans id) (by rwa [Finset.insert_comm b a])

def excluded (k : Nat) (v : List Sig) := ∀ n ≤ k, ¬ BL n v.toFinset
end Cuts1868
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Basis1868 Free1868
namespace Check2516
def costly (g : Gate) : Bool := match g.op with | .not => false | _ => true
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma gateTag {w : List Sig} (hw : ∀ a∈w, Valid a) (g : Gate)
    (legal : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length≤2) :
    represented w (gv w g) ∨ (∃ a∈w, proper a ∧ gv w g=neg a) ∨
      ((if costly g then 1 else 0)=1 ∧ ∃ d a b,a∈w ∧ b∈w ∧ proper a ∧ proper b ∧ a≠b ∧ gv w g=bin d a b) := by
  by_cases h : costly g=true
  · rcases gate_rep hw g legal with a|a|a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr ⟨by simp [h],a⟩)
  · obtain ⟨o,l⟩ := g
    cases o <;> try simp [costly] at h
    have nt (a : Sig) (v : Valid a) (r : represented w a) :
        represented w (neg a) ∨ ∃ a'∈w, proper a' ∧ neg a=neg a' := by
      rcases operand_cases v r with rfl|rfl|⟨mem,hp⟩
      · exact Or.inl (Or.inr (fun hp => hp.2.2 neg_laws.1))
      · exact Or.inl (Or.inr (fun hp => hp.2.1 neg_laws.2))
      · exact Or.inr ⟨a,mem,hp,rfl⟩
    cases l with
    | nil => exact (nt zero valid_zero (Or.inr (fun h => h.2.1 rfl))).imp_right Or.inl
    | cons i l => exact (nt (w.getD i zero) (valid_getD hw i) (get_rep w i)).imp_right Or.inl
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma pullTag (c : Nat) {w : List Sig} {z : Sig} {k t S} (h : Live k t S)
    (hz : represented w z ∨ (∃ a ∈ w, proper a ∧ z=neg a) ∨ (c=1 ∧ ∃ d a b, a∈w ∧ b∈w ∧ proper a ∧ proper b ∧ a≠b ∧ z=bin d a b)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' t' S', k' + t ≤ k+t'+c ∧ Live k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, t, S, by omega, h, ?_⟩
      intro a ha
      rcases (by simpa using sub a ha : a ∈ w ∨ a = z) with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | (⟨a, ha, hp', eq⟩ | ⟨hc,d, a, b, ha, hb, pa, pb, hab, eq⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (neg a)
        have ht : Live k t (insert (neg a) U) := by simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv; obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv; simpa [hne] using sub v hm
        have hf : neg a ∉ insert a U := by
          intro hh; rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨k+1, t+1, _, by omega, Live.unary hp' hf ht, by simpa using And.intro ha hu⟩
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live k t (insert (bin d a b) U) := by simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv; obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv; simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh; rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨k+1, t, _, by omega, Live.binary pa pb hab hf ht,
          by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k, t, S, by omega, h, ?_⟩
    intro a ha; have hn : a ≠ z := fun hh => hm (hh ▸ ha); simpa [hn] using sub a ha
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
lemma tagExtract (gs : List Gate) (w : List Sig) (hw : ∀ a ∈ w, Valid a)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hout : target ∈ execute gs w) :
    ∃ k t S, k ≤ gs.countP costly + t ∧ Live k t S ∧ ∀ a ∈ S, a ∈ w := by
  induction gs generalizing w with
  | nil => exact ⟨0, 0, {target}, by simp, Live.stop, by simpa [execute] using hout⟩
  | cons g gs ih =>
    have hw' : ∀ a ∈ w ++ [gv w g], Valid a := by
      intro a ha; rcases List.mem_append.mp ha with ha | ha
      · exact hw a ha
      · simp only [List.mem_singleton] at ha; exact ha ▸ gv_valid hw g
    obtain ⟨k, t, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) hw' (fun a ha => legal a (by simp [ha])) hout
    obtain ⟨l, u, T, hl, hu, hT⟩ := pullTag (if costly g then 1 else 0) ht (gateTag hw g (legal g (by simp))) hs
    exact ⟨l,u,T,by cases he : costly g <;> simp [he] at hl ⊢ <;> omega,hu,hT⟩
end Check2516
end From11165For123641

namespace Value641
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
def A (u v : Fin 5) := (9706529 : ℕ).testBit (5*u.val+v.val)
def C8 : Circuit := ⟨[
  ⟨.not,[3]⟩, ⟨.and,[5,10]⟩,
  ⟨.or,[6,7]⟩, ⟨.and,[2,12]⟩,
  ⟨.or,[3,4]⟩, ⟨.and,[8,14]⟩,
  ⟨.or,[11,13]⟩, ⟨.or,[16,15]⟩],17⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem upper : ∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 10 C ∧ C.size ≤ 8 ∧ Represents A C := by
  refine ⟨C8, ?_, ?_, by decide, by decide +kernel⟩
  · intro g h
    simp [C8] at h
    rcases h with h|h|h|h|h|h|h|h <;> subst g <;> simp
  · intro j hj
    change j < 8 at hj
    interval_cases j <;> decide
end Value641
namespace Value641
open From11165For123641
open Basis1868 Free1868 FreeSearch1868 Cuts1868 Conflict1868 Check2516
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
def markAt (p : Nat) (a : Sig) := if a.1.testBit p then bnot a.2 else a.2
def markAll (p : Nat) (v : List Sig) := v.foldr (fun a m => markAt p a ||| m) 0
theorem markBit (p n : Fin 32) {a : Sig} (hv : Valid a) (hd : D p n a) :
    (markAt p a).testBit n = true := by
  change a.1.testBit p.val ≠ a.2.testBit n.val at hd
  unfold markAt
  cases h : a.1.testBit p.val <;> simp [h, testBit_bnot hv.2 n.val,n.isLt] at *
  all_goals assumption
theorem markMem (p i : Nat) {a : Sig} {v : List Sig} (h : a ∈ v)
    (m : (markAt p a).testBit i = true) : (markAll p v).testBit i = true := by
  induction v with
  | nil => simp at h
  | cons b v ih =>
    simp only [List.mem_cons] at h
    simp only [markAll,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
    rcases h with rfl|h
    · exact Or.inl m
    · exact Or.inr (ih h)
def guardS (v : List Sig) : Bool := (List.range 8).all fun p => (markAll p v &&& top) == top
theorem mustGuard {k v} (h : BL k (List.toFinset v)) : guardS v = true := by
  obtain ⟨t,hl⟩ := h.expand
  apply List.all_eq_true.mpr
  intro p hp
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq; intro n
  rw [Nat.testBit_and,testBit_top]
  by_cases hn : n < 32
  · have hp' : p < 32 := by have := List.mem_range.mp hp; omega
    obtain ⟨a,ha,hd⟩ := pair_sep hl ⟨p,hp'⟩ ⟨n,hn⟩
    have hv := (live_proper hl a ha).1
    have hm := markMem p n (List.mem_toFinset.mp ha) (markBit ⟨p,hp'⟩ ⟨n,hn⟩ hv hd)
    simp [hn,hm]
  · simp [hn]
def raw : List Sig := [(16843009,1966095),(33686018,31457520),(471604252,100664064),(538976288,2013281280),(3233857728,2147598336),(1195853639,134218752),(134744072,2418165777),(269488144,541364258),(2694881440,42467652),(0,1158750856)]
def which (s : Bool) (i : Fin 32) : Fin 5 × Fin 5 := (if s then #[(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (3, 3), (4, 0), (4, 3)] else #[(0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 4), (4, 1), (4, 2), (4, 4)]).getD (i.val % (if s then 8 else 17)) (0,0)
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem vals : ∀a∈raw,Valid a := by
  have h : raw.all (fun a => decide (a.1 ≤ top ∧ a.2 ≤ top)) = true := by decide +kernel
  intro a ha
  have e := of_decide_eq_true (List.all_eq_true.mp h a ha)
  exact ⟨valid1_of_le_top e.1,valid1_of_le_top e.2⟩
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem good : ∀(s : Bool) (i : Fin 32), A (which s i).1 (which s i).2 = s ∧
    oneEach (which s i).1 (which s i).2 = raw.map (bit s i) := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem output {C : Circuit} (fan : FanInTwo C) (spec : Represents A C) : target ∈ execute C.gates raw := by
  let w:=execute C.gates raw
  have hwv:=execute_valid C.gates raw vals
  have hp (s : Bool) (i : Fin 32) : bit s i (w.getD C.output zero)=s := by
    rw [←b_read]
    change ((execute C.gates raw).map _).getD C.output false=s
    rw [execute_bits _ _ _ _ vals (fun g hg=>(fan g hg).1)]
    have h:=spec (which s i).1 (which s i).2
    rw [(good s i).1,(good s i).2] at h
    exact h
  have hvout:=valid_getD hwv C.output
  have et : w.getD C.output zero=target := by
    apply Prod.ext
    · apply Nat.eq_of_testBit_eq;intro j
      rw [target,testBit_top]
      by_cases hi : j<32
      · simpa [bit,hi] using hp true ⟨j,hi⟩
      · rw [hvout.1 j (by omega)];simp [hi]
    · apply Nat.eq_of_testBit_eq;intro j
      by_cases hi : j<32
      · simpa [bit,target] using hp false ⟨j,hi⟩
      · rw [hvout.2 j (by omega)];exact (Nat.zero_testBit j).symm
  have rep:=get_rep w C.output
  rw [et] at rep
  exact rep.resolve_right (fun h=>h target_proper)

def initial := raw.map can
theorem initialND : initial.Nodup := by decide +kernel

def needed (k : Nat) (v : List Sig) := decide (v.length ≤ k+1) && guardS v
theorem needed_yes {k j v} (nd : List.Nodup v) (h : BL j v.toFinset) (hj : j ≤ k) : needed k v = true := by
  obtain ⟨t,run⟩ := h.expand
  have size := (live_size run).2
  rw [List.toFinset_card_of_nodup nd] at size
  simp [needed, mustGuard h, show v.length ≤ k+1 by omega]
def escapes (k : Nat) (nexts : List (List Sig)) (v : List Sig) :=
  baseTest v || scanPairs (pairB v (fun w => needed k w && !nexts.contains w)) v
theorem tierStep {k} {prev cur : List (List Sig)}
    (old : ∀ w ∈ prev, w.Nodup → excluded k w)
    (check : cur.all (fun v => !(escapes k prev v)) = true) :
    ∀ v ∈ cur, v.Nodup → excluded (k+1) v := by
  intro v hv nd j hj run
  have h := oneStep run k hj v nd rfl (fun w => needed k w && !prev.contains w) (by
    intro w nw n hn h
    have non : w ∉ prev := fun hw => old w hw nw n hn h
    simp [needed_yes nw h hn,non])
  have bad := List.all_eq_true.mp check v hv
  change !(baseTest v || scanPairs (pairB v (fun w => needed k w && !prev.contains w)) v) = true at bad
  rw [h] at bad
  contradiction
def z0 : Sig := (33686018,31457520)
def z1 : Sig := (404232216,0)
def z2 : Sig := (471604252,0)
def z3 : Sig := (404232216,33554688)
def z4 : Sig := (471604252,33554688)
def z5 : Sig := (0,67109376)
def z6 : Sig := (471604252,67109376)
def z7 : Sig := (404232216,100664064)
def z8 : Sig := (471604252,100664064)
def z9 : Sig := (538976288,42467652)
def z10 : Sig := (1010580540,42467652)
def z11 : Sig := (1010580540,109577028)
def z12 : Sig := (943208504,854464887)
def z13 : Sig := (538976288,939531264)
def z14 : Sig := (1010580540,973085952)
def z15 : Sig := (0,1158685320)
def z16 : Sig := (538976288,1201152972)
def z17 : Sig := (538976288,1476406272)
def z18 : Sig := (538976288,1744843776)
def z19 : Sig := (538976288,1912486143)
def z20 : Sig := (538976288,1979595519)
def z21 : Sig := (943208504,2013150207)
def z22 : Sig := (538976288,2013281280)
def z23 : Sig := (1010580540,2046835968)
def z24 : Sig := (538976288,2080390656)
def z25 : Sig := (538976288,2098216584)
def z26 : Sig := (1010580540,2113945344)
def z27 : Sig := (134744072,2418165777)
def z28 : Sig := (673720360,4163009553)
def z29 : Sig := (269488144,541364258)
def z30 : Sig := (808464432,2017770530)
def z31 : Sig := (0,2959530035)
def z32 : Sig := (404232216,2959530035)
def z33 : Sig := (538976288,4167498803)
def z34 : Sig := (943208504,4167498803)
def z35 : Sig := (2155905152,0)
def z36 : Sig := (2694881440,33554688)
def z37 : Sig := (2694881440,34078980)
def z38 : Sig := (2694881440,41943360)
def z39 : Sig := (2694881440,42467652)
def z40 : Sig := (2728567458,65536500)
def z41 : Sig := (3166485692,42467652)
def z42 : Sig := (2694881440,109577028)
def z43 : Sig := (3166485692,109577028)
def z44 : Sig := (2694881440,2013281280)
def z45 : Sig := (2155905152,2163130487)
def z46 : Sig := (2560137368,2196685175)
def z47 : Sig := (2694881440,2968442999)
def z48 : Sig := (3099113656,3001997687)
def z49 : Sig := (3233857728,2147532800)
def z50 : Sig := (3705461980,2181087488)
def z51 : Sig := (4244438268,3120618752)
def z52 : Sig := (4278124286,3135298928)
def z53 : Sig := (0,85000840)
def z54 : Sig := (0,1141973512)
def z55 : Sig := (0,1157702272)
def z56 : Sig := (0,1158750856)
def z57 : Sig := (33686018,1173431032)
def z58 : Sig := (471604252,1192305544)
def z59 : Sig := (538976288,1201218508)
def z60 : Sig := (538976288,1561407112)
def z61 : Sig := (538976288,1829844616)
def z62 : Sig := (538976288,1979661055)
def z63 : Sig := (538976288,2081504776)
def z64 : Sig := (538976288,2097233536)
def z65 : Sig := (538976288,2098282120)
def z66 : Sig := (1010580540,2131836808)
def z67 : Sig := (0,4051171515)
def z68 : Sig := (0,4118280891)
def z69 : Sig := (404232216,4118280891)
def z70 : Sig := (943208504,4160748543)
def z71 : Sig := (538976288,4185390267)
def z72 : Sig := (538976288,4252499643)
def z73 : Sig := (943208504,4252499643)
def z74 : Sig := (1549556828,4227988992)
def z75 : Sig := (1583242846,4251057840)
def z76 : Sig := (2155905152,1158750856)
def z77 : Sig := (2694881440,1201218508)
def z78 : Sig := (2694881440,2098282120)
def z79 : Sig := (3233857728,2147565568)
def z80 : Sig := (3233857728,3306250888)
def z81 : Sig := (3233857728,98304)
def z82 : Sig := (3233857728,1158783624)
def z83 : Sig := (2155905152,2147598336)
def z84 : Sig := (2155905152,2181021951)
def z85 : Sig := (2155905152,2248131327)
def z86 : Sig := (2560137368,2281686015)
def z87 : Sig := (2155905152,3306283656)
def z88 : Sig := (2155905152,3321881343)
def z89 : Sig := (2155905152,4051171515)
def z90 : Sig := (2155905152,4118280891)
def z91 : Sig := (2560137368,4118280891)
def z92 : Sig := (2694881440,4060084479)
def z93 : Sig := (2694881440,4093639167)
def z94 : Sig := (2694881440,4127193855)
def z95 : Sig := (2694881440,4160748543)
def z96 : Sig := (3099113656,4160748543)
def z97 : Sig := (3166485692,4160748543)
def z98 : Sig := (2694881440,4160879616)
def z99 : Sig := (2694881440,4185390267)
def z100 : Sig := (2694881440,4194303231)
def z101 : Sig := (2694881440,4245814920)
def z102 : Sig := (2694881440,4252499643)
def z103 : Sig := (2694881440,4261412607)
def z104 : Sig := (3099113656,4252499643)
def z105 : Sig := (3099113656,4294967295)
def z106 : Sig := (3233857728,2147598336)
def z107 : Sig := (3705461980,2181153024)
def z108 : Sig := (3233857728,2214707712)
def z109 : Sig := (3233857728,2232533640)
def z110 : Sig := (3705461980,2248262400)
def z111 : Sig := (3368601800,2418264081)
def z112 : Sig := (3503345872,2688929826)
def z113 : Sig := (3638089944,2959595571)
def z114 : Sig := (3233857728,3289506312)
def z115 : Sig := (3233857728,3305235072)
def z116 : Sig := (3233857728,3306283656)
def z117 : Sig := (3705461980,3339838344)
def z118 : Sig := (3772834016,4160879616)
def z119 : Sig := (3772834016,4245814920)
def z120 : Sig := (4244438268,4261543680)
def z121 : Sig := (4278124286,4293001200)
def tier0 : List (List Sig) := []
theorem done0 : ∀ v ∈ tier0, v.Nodup → excluded 0 v := by simp [tier0]
def b1_0 : List (List Sig) := [[z9,z72],[z36,z103],[z72,z9],[z102,z39],[z103,z36]]
def tier1 : List (List Sig) := b1_0
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b1_0 : b1_0.all (fun v => !(escapes 0 tier0 v)) = true := by decide +kernel
theorem done1 : ∀ v ∈ tier1, v.Nodup → excluded 1 v := by
  apply tierStep done0
  simp only [tier1,List.all_append,chk_b1_0,Bool.and_self]
def b2_0 : List (List Sig) := [[z4,z9,z73],[z4,z36,z105],[z4,z73,z9],[z4,z104,z39],[z4,z105,z36],[z9,z4,z73],[z9,z31,z65],[z9,z33,z56],[z9,z65,z31],[z9,z65,z67]]
def b2_1 : List (List Sig) := [[z9,z67,z65],[z9,z68,z22],[z9,z71,z56],[z9,z73,z4],[z16,z67,z22],[z31,z9,z65],[z31,z65,z9],[z33,z9,z56],[z36,z4,z105],[z36,z65,z92]]
def b2_2 : List (List Sig) := [[z36,z92,z65],[z36,z94,z22],[z36,z100,z56],[z36,z105,z4],[z37,z103,z121],[z38,z103,z0],[z44,z94,z39],[z59,z67,z22],[z65,z9,z31],[z65,z9,z67]]
def b2_3 : List (List Sig) := [[z65,z31,z9],[z65,z36,z92],[z65,z67,z9],[z65,z89,z39],[z65,z92,z36],[z67,z9,z65],[z67,z16,z22],[z67,z59,z22],[z67,z65,z9],[z68,z9,z22]]
def b2_4 : List (List Sig) := [[z71,z9,z56],[z72,z106,z39],[z73,z4,z9],[z73,z9,z4],[z78,z92,z39],[z89,z65,z39],[z90,z22,z39],[z92,z36,z65],[z92,z65,z36],[z92,z78,z39]]
def b2_5 : List (List Sig) := [[z92,z101,z39],[z94,z36,z22],[z94,z44,z39],[z94,z98,z39],[z98,z94,z39],[z99,z39,z56],[z100,z36,z56],[z101,z92,z39],[z103,z37,z121],[z103,z38,z0]]
def b2_6 : List (List Sig) := [[z103,z118,z39],[z103,z119,z39],[z103,z120,z39],[z104,z4,z39],[z105,z4,z36],[z105,z36,z4],[z118,z103,z39],[z119,z103,z39],[z120,z103,z39]]
def tier2 : List (List Sig) := b2_0 ++ b2_1 ++ b2_2 ++ b2_3 ++ b2_4 ++ b2_5 ++ b2_6
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b2_0 : b2_0.all (fun v => !(escapes 1 tier1 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b2_1 : b2_1.all (fun v => !(escapes 1 tier1 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b2_2 : b2_2.all (fun v => !(escapes 1 tier1 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b2_3 : b2_3.all (fun v => !(escapes 1 tier1 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b2_4 : b2_4.all (fun v => !(escapes 1 tier1 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b2_5 : b2_5.all (fun v => !(escapes 1 tier1 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b2_6 : b2_6.all (fun v => !(escapes 1 tier1 v)) = true := by decide +kernel
theorem done2 : ∀ v ∈ tier2, v.Nodup → excluded 2 v := by
  apply tierStep done1
  simp only [tier2,List.all_append,chk_b2_0,chk_b2_1,chk_b2_2,chk_b2_3,chk_b2_4,chk_b2_5,chk_b2_6,Bool.and_self]
def b3_0 : List (List Sig) := [[z4,z9,z69,z22],[z4,z21,z69,z22],[z4,z36,z22,z96],[z4,z37,z105,z121],[z4,z38,z105,z0],[z4,z44,z96,z39],[z4,z69,z9,z22],[z4,z69,z21,z22],[z4,z70,z22,z39],[z4,z73,z106,z39]]
def b3_1 : List (List Sig) := [[z4,z91,z22,z39],[z4,z98,z96,z39],[z4,z105,z37,z121],[z4,z105,z38,z0],[z4,z105,z118,z39],[z4,z105,z120,z39],[z4,z118,z105,z39],[z4,z120,z105,z39],[z9,z4,z69,z22],[z9,z31,z22,z56]]
def b3_2 : List (List Sig) := [[z9,z32,z65,z8],[z9,z34,z8,z56],[z9,z41,z22,z96],[z9,z43,z65,z96],[z9,z65,z32,z8],[z9,z65,z43,z96],[z9,z65,z69,z8],[z9,z65,z92,z39],[z9,z67,z22,z56],[z9,z69,z4,z22]]
def b3_3 : List (List Sig) := [[z9,z69,z65,z8],[z9,z73,z8,z56],[z9,z92,z65,z39],[z9,z94,z22,z39],[z10,z22,z96,z39],[z11,z65,z96,z39],[z12,z69,z8,z22],[z13,z94,z106,z39],[z14,z110,z96,z39],[z14,z118,z96,z39]]
def b3_4 : List (List Sig) := [[z16,z43,z22,z96],[z16,z69,z8,z22],[z16,z92,z22,z39],[z17,z94,z106,z39],[z18,z94,z106,z39],[z19,z65,z92,z39],[z19,z92,z65,z39],[z19,z94,z22,z39],[z20,z92,z22,z39],[z20,z94,z22,z39]]
def b3_5 : List (List Sig) := [[z21,z4,z69,z22],[z21,z65,z69,z8],[z21,z65,z92,z39],[z21,z69,z4,z22],[z21,z69,z65,z8],[z21,z92,z65,z39],[z21,z94,z22,z39],[z23,z107,z96,z39],[z23,z110,z96,z39],[z23,z118,z96,z39]]
def b3_6 : List (List Sig) := [[z24,z92,z106,z39],[z25,z92,z106,z39],[z26,z50,z96,z39],[z26,z107,z96,z39],[z26,z119,z96,z39],[z28,z43,z112,z96],[z28,z112,z43,z96],[z30,z43,z111,z96],[z30,z111,z43,z96],[z31,z9,z22,z56]]
def b3_7 : List (List Sig) := [[z31,z65,z106,z39],[z32,z9,z65,z8],[z32,z65,z9,z8],[z33,z106,z39,z56],[z34,z9,z8,z56],[z34,z43,z106,z96],[z35,z65,z92,z39],[z35,z92,z65,z39],[z35,z94,z22,z39],[z36,z4,z22,z96]]
def b3_8 : List (List Sig) := [[z36,z65,z8,z96],[z36,z92,z22,z56],[z36,z105,z8,z56],[z37,z4,z105,z121],[z37,z52,z105,z8],[z37,z65,z92,z106],[z37,z65,z92,z121],[z37,z92,z65,z106],[z37,z92,z65,z121],[z37,z94,z22,z106]]
def b3_9 : List (List Sig) := [[z37,z94,z121,z22],[z37,z100,z121,z56],[z37,z105,z4,z121],[z37,z105,z52,z8],[z38,z4,z105,z0],[z38,z57,z105,z8],[z38,z65,z92,z0],[z38,z65,z92,z106],[z38,z92,z65,z0],[z38,z92,z65,z106]]
def b3_10 : List (List Sig) := [[z38,z94,z0,z22],[z38,z94,z22,z106],[z38,z100,z0,z56],[z38,z105,z4,z0],[z38,z105,z57,z8],[z41,z9,z22,z96],[z42,z92,z22,z106],[z43,z9,z65,z96],[z43,z16,z22,z96],[z43,z28,z112,z96]]
def b3_11 : List (List Sig) := [[z43,z30,z111,z96],[z43,z34,z106,z96],[z43,z59,z22,z96],[z43,z65,z9,z96],[z43,z111,z30,z96],[z43,z112,z28,z96],[z43,z113,z22,z96],[z44,z4,z96,z39],[z44,z92,z39,z56],[z45,z65,z106,z39]]
def b3_12 : List (List Sig) := [[z47,z65,z106,z39],[z47,z77,z22,z106],[z49,z65,z92,z39],[z49,z92,z65,z39],[z49,z94,z22,z39],[z50,z26,z96,z39],[z50,z118,z96,z39],[z51,z105,z8,z39],[z52,z37,z105,z8],[z52,z105,z37,z8]]
def b3_13 : List (List Sig) := [[z57,z38,z105,z8],[z57,z105,z38,z8],[z59,z43,z22,z96],[z59,z69,z8,z22],[z59,z92,z22,z39],[z60,z92,z106,z39],[z61,z92,z106,z39],[z62,z92,z22,z39],[z63,z92,z106,z39],[z64,z92,z106,z39]]
def b3_14 : List (List Sig) := [[z65,z9,z32,z8],[z65,z9,z43,z96],[z65,z9,z69,z8],[z65,z9,z92,z39],[z65,z11,z96,z39],[z65,z19,z92,z39],[z65,z21,z69,z8],[z65,z21,z92,z39],[z65,z31,z106,z39],[z65,z32,z9,z8]]
def b3_15 : List (List Sig) := [[z65,z35,z92,z39],[z65,z36,z8,z96],[z65,z37,z92,z106],[z65,z37,z92,z121],[z65,z38,z92,z0],[z65,z38,z92,z106],[z65,z43,z9,z96],[z65,z47,z106,z39],[z65,z49,z92,z39],[z65,z67,z106,z39]]
def b3_16 : List (List Sig) := [[z65,z69,z9,z8],[z65,z69,z21,z8],[z65,z70,z8,z39],[z65,z79,z92,z39],[z65,z81,z92,z39],[z65,z83,z92,z39],[z65,z84,z106,z39],[z65,z91,z8,z39],[z65,z92,z9,z39],[z65,z92,z21,z39]]
def b3_17 : List (List Sig) := [[z65,z92,z35,z39],[z65,z92,z37,z106],[z65,z92,z37,z121],[z65,z92,z38,z0],[z65,z92,z38,z106],[z65,z92,z49,z39],[z65,z92,z79,z39],[z65,z92,z81,z39],[z65,z92,z83,z39],[z65,z92,z106,z39]]
def b3_18 : List (List Sig) := [[z65,z92,z110,z39],[z65,z92,z111,z39],[z65,z92,z112,z39],[z65,z92,z116,z39],[z65,z92,z118,z39],[z65,z92,z120,z39],[z65,z93,z106,z39],[z65,z94,z106,z39],[z65,z100,z106,z39],[z65,z110,z92,z39]]
def b3_19 : List (List Sig) := [[z65,z111,z92,z39],[z65,z112,z92,z39],[z65,z116,z92,z39],[z65,z118,z92,z39],[z65,z120,z92,z39],[z66,z119,z96,z39],[z67,z9,z22,z56],[z67,z65,z106,z39],[z67,z77,z22,z106],[z68,z22,z106,z39]]
def b3_20 : List (List Sig) := [[z69,z4,z9,z22],[z69,z4,z21,z22],[z69,z9,z4,z22],[z69,z9,z65,z8],[z69,z12,z8,z22],[z69,z16,z8,z22],[z69,z21,z4,z22],[z69,z21,z65,z8],[z69,z59,z8,z22],[z69,z65,z9,z8]]
def b3_21 : List (List Sig) := [[z69,z65,z21,z8],[z70,z4,z22,z39],[z70,z65,z8,z39],[z71,z106,z39,z56],[z73,z4,z106,z39],[z73,z9,z8,z56],[z73,z116,z8,z39],[z76,z92,z22,z39],[z77,z47,z22,z106],[z77,z67,z22,z106]]
def b3_22 : List (List Sig) := [[z78,z8,z96,z39],[z79,z65,z92,z39],[z79,z92,z65,z39],[z79,z94,z22,z39],[z81,z65,z92,z39],[z81,z92,z65,z39],[z81,z94,z22,z39],[z83,z65,z92,z39],[z83,z92,z65,z39],[z83,z94,z22,z39]]
def b3_23 : List (List Sig) := [[z84,z65,z106,z39],[z85,z22,z106,z39],[z87,z92,z22,z39],[z88,z22,z106,z39],[z89,z22,z39,z56],[z91,z4,z22,z39],[z91,z65,z8,z39],[z92,z9,z65,z39],[z92,z16,z22,z39],[z92,z21,z65,z39]]
def b3_24 : List (List Sig) := [[z92,z24,z106,z39],[z92,z25,z106,z39],[z92,z35,z65,z39],[z92,z36,z22,z56],[z92,z37,z65,z106],[z92,z37,z65,z121],[z92,z38,z65,z0],[z92,z38,z65,z106],[z92,z42,z22,z106],[z92,z44,z39,z56]]
def b3_25 : List (List Sig) := [[z92,z49,z65,z39],[z92,z59,z22,z39],[z92,z60,z106,z39],[z92,z61,z106,z39],[z92,z63,z106,z39],[z92,z64,z106,z39],[z92,z65,z9,z39],[z92,z65,z21,z39],[z92,z65,z35,z39],[z92,z65,z37,z106]]
def b3_26 : List (List Sig) := [[z92,z65,z37,z121],[z92,z65,z38,z0],[z92,z65,z38,z106],[z92,z65,z49,z39],[z92,z65,z79,z39],[z92,z65,z81,z39],[z92,z65,z83,z39],[z92,z65,z106,z39],[z92,z65,z110,z39],[z92,z65,z111,z39]]
def b3_27 : List (List Sig) := [[z92,z65,z112,z39],[z92,z65,z116,z39],[z92,z65,z118,z39],[z92,z65,z120,z39],[z92,z76,z22,z39],[z92,z79,z65,z39],[z92,z81,z65,z39],[z92,z83,z65,z39],[z92,z87,z22,z39],[z92,z98,z39,z56]]
def b3_28 : List (List Sig) := [[z92,z110,z65,z39],[z92,z111,z65,z39],[z92,z112,z65,z39],[z92,z116,z65,z39],[z92,z116,z118,z39],[z92,z118,z65,z39],[z92,z118,z116,z39],[z92,z119,z65,z39],[z92,z119,z106,z39],[z92,z120,z65,z39]]
def b3_29 : List (List Sig) := [[z93,z65,z106,z39],[z94,z9,z22,z39],[z94,z13,z106,z39],[z94,z17,z106,z39],[z94,z18,z106,z39],[z94,z19,z22,z39],[z94,z21,z22,z39],[z94,z22,z106,z39],[z94,z35,z22,z39],[z94,z37,z22,z106]]
def b3_30 : List (List Sig) := [[z94,z37,z121,z22],[z94,z38,z0,z22],[z94,z38,z22,z106],[z94,z49,z22,z39],[z94,z65,z106,z39],[z94,z79,z22,z39],[z94,z81,z22,z39],[z94,z83,z22,z39],[z94,z107,z22,z39],[z94,z110,z22,z39]]
def b3_31 : List (List Sig) := [[z94,z111,z22,z39],[z94,z112,z22,z39],[z94,z116,z22,z39],[z94,z118,z22,z39],[z94,z118,z106,z39],[z94,z120,z22,z39],[z95,z22,z106,z39],[z98,z4,z96,z39],[z98,z92,z39,z56],[z100,z37,z121,z56]]
def b3_32 : List (List Sig) := [[z100,z38,z0,z56],[z100,z65,z106,z39],[z100,z118,z39,z56],[z100,z120,z39,z56],[z101,z8,z96,z39],[z103,z22,z106,z39],[z103,z65,z106,z39],[z103,z121,z0,z39],[z104,z8,z39,z56],[z105,z4,z37,z121]]
def b3_33 : List (List Sig) := [[z105,z4,z38,z0],[z105,z4,z118,z39],[z105,z4,z120,z39],[z105,z36,z8,z56],[z105,z37,z4,z121],[z105,z37,z52,z8],[z105,z38,z4,z0],[z105,z38,z57,z8],[z105,z51,z8,z39],[z105,z52,z37,z8]]
def b3_34 : List (List Sig) := [[z105,z57,z38,z8],[z105,z118,z4,z39],[z105,z119,z8,z39],[z105,z120,z4,z39],[z107,z23,z96,z39],[z107,z26,z96,z39],[z107,z94,z22,z39],[z107,z118,z96,z39],[z110,z14,z96,z39],[z110,z23,z96,z39]]
def b3_35 : List (List Sig) := [[z110,z65,z92,z39],[z110,z92,z65,z39],[z110,z94,z22,z39],[z110,z119,z96,z39],[z111,z30,z43,z96],[z111,z43,z30,z96],[z111,z65,z92,z39],[z111,z92,z65,z39],[z111,z94,z22,z39],[z112,z28,z43,z96]]
def b3_36 : List (List Sig) := [[z112,z43,z28,z96],[z112,z65,z92,z39],[z112,z92,z65,z39],[z112,z94,z22,z39],[z113,z43,z22,z96],[z116,z65,z92,z39],[z116,z73,z8,z39],[z116,z92,z65,z39],[z116,z92,z118,z39],[z116,z94,z22,z39]]
def b3_37 : List (List Sig) := [[z116,z118,z92,z39],[z117,z119,z96,z39],[z118,z4,z105,z39],[z118,z14,z96,z39],[z118,z23,z96,z39],[z118,z50,z96,z39],[z118,z65,z92,z39],[z118,z92,z65,z39],[z118,z92,z116,z39],[z118,z94,z22,z39]]
def b3_38 : List (List Sig) := [[z118,z94,z106,z39],[z118,z100,z39,z56],[z118,z105,z4,z39],[z118,z107,z96,z39],[z118,z116,z92,z39],[z119,z26,z96,z39],[z119,z65,z92,z39],[z119,z66,z96,z39],[z119,z92,z65,z39],[z119,z92,z106,z39]]
def b3_39 : List (List Sig) := [[z119,z105,z8,z39],[z119,z110,z96,z39],[z119,z117,z96,z39],[z120,z4,z105,z39],[z120,z65,z92,z39],[z120,z92,z65,z39],[z120,z94,z22,z39],[z120,z100,z39,z56],[z120,z105,z4,z39]]
def tier3 : List (List Sig) := b3_0 ++ b3_1 ++ b3_2 ++ b3_3 ++ b3_4 ++ b3_5 ++ b3_6 ++ b3_7 ++ b3_8 ++ b3_9 ++ b3_10 ++ b3_11 ++ b3_12 ++ b3_13 ++ b3_14 ++ b3_15 ++ b3_16 ++ b3_17 ++ b3_18 ++ b3_19 ++ b3_20 ++ b3_21 ++ b3_22 ++ b3_23 ++ b3_24 ++ b3_25 ++ b3_26 ++ b3_27 ++ b3_28 ++ b3_29 ++ b3_30 ++ b3_31 ++ b3_32 ++ b3_33 ++ b3_34 ++ b3_35 ++ b3_36 ++ b3_37 ++ b3_38 ++ b3_39
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_0 : b3_0.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_1 : b3_1.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_2 : b3_2.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_3 : b3_3.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_4 : b3_4.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_5 : b3_5.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_6 : b3_6.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_7 : b3_7.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_8 : b3_8.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_9 : b3_9.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_10 : b3_10.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_11 : b3_11.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_12 : b3_12.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_13 : b3_13.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_14 : b3_14.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_15 : b3_15.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_16 : b3_16.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_17 : b3_17.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_18 : b3_18.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_19 : b3_19.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_20 : b3_20.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_21 : b3_21.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_22 : b3_22.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_23 : b3_23.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_24 : b3_24.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_25 : b3_25.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_26 : b3_26.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_27 : b3_27.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_28 : b3_28.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_29 : b3_29.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_30 : b3_30.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_31 : b3_31.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_32 : b3_32.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_33 : b3_33.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_34 : b3_34.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_35 : b3_35.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_36 : b3_36.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_37 : b3_37.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_38 : b3_38.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b3_39 : b3_39.all (fun v => !(escapes 2 tier2 v)) = true := by decide +kernel
theorem done3 : ∀ v ∈ tier3, v.Nodup → excluded 3 v := by
  apply tierStep done2
  simp only [tier3,List.all_append,chk_b3_0,chk_b3_1,chk_b3_2,chk_b3_3,chk_b3_4,chk_b3_5,chk_b3_6,chk_b3_7,chk_b3_8,chk_b3_9,chk_b3_10,chk_b3_11,chk_b3_12,chk_b3_13,chk_b3_14,chk_b3_15,chk_b3_16,chk_b3_17,chk_b3_18,chk_b3_19,chk_b3_20,chk_b3_21,chk_b3_22,chk_b3_23,chk_b3_24,chk_b3_25,chk_b3_26,chk_b3_27,chk_b3_28,chk_b3_29,chk_b3_30,chk_b3_31,chk_b3_32,chk_b3_33,chk_b3_34,chk_b3_35,chk_b3_36,chk_b3_37,chk_b3_38,chk_b3_39,Bool.and_self]
def b4_0 : List (List Sig) := [[z1,z22,z106,z96,z39],[z2,z22,z106,z96,z39],[z3,z22,z106,z96,z39],[z4,z9,z22,z96,z39],[z4,z13,z106,z96,z39],[z4,z17,z106,z96,z39],[z4,z18,z106,z96,z39],[z4,z21,z22,z96,z39],[z4,z22,z106,z96,z39],[z4,z26,z106,z96,z39]]
def b4_1 : List (List Sig) := [[z4,z28,z106,z96,z39],[z4,z30,z106,z96,z39],[z4,z35,z22,z96,z39],[z4,z37,z22,z106,z96],[z4,z37,z121,z22,z96],[z4,z38,z0,z22,z96],[z4,z38,z22,z106,z96],[z4,z40,z22,z106,z96],[z4,z49,z22,z96,z39],[z4,z65,z106,z96,z39]]
def b4_2 : List (List Sig) := [[z4,z69,z22,z106,z39],[z4,z69,z22,z106,z96],[z4,z75,z22,z106,z96],[z4,z79,z22,z96,z39],[z4,z81,z22,z96,z39],[z4,z83,z22,z96,z39],[z4,z86,z22,z106,z39],[z4,z97,z22,z106,z39],[z4,z105,z22,z106,z39],[z4,z105,z121,z0,z39]]
def b4_3 : List (List Sig) := [[z4,z110,z22,z96,z39],[z4,z111,z22,z96,z39],[z4,z112,z22,z96,z39],[z4,z116,z22,z96,z39],[z4,z118,z22,z96,z39],[z4,z118,z106,z96,z39],[z4,z120,z22,z96,z39],[z4,z120,z106,z96,z39],[z5,z92,z22,z106,z39],[z6,z65,z106,z96,z39]]
def b4_4 : List (List Sig) := [[z6,z116,z22,z96,z39],[z7,z65,z106,z96,z39],[z7,z116,z22,z96,z39],[z9,z4,z22,z96,z39],[z9,z28,z8,z29,z56],[z9,z30,z8,z27,z56],[z9,z32,z8,z22,z56],[z9,z43,z22,z96,z56],[z9,z65,z8,z27,z29],[z9,z65,z8,z96,z39]]
def b4_5 : List (List Sig) := [[z9,z69,z8,z22,z56],[z9,z92,z22,z39,z56],[z11,z22,z96,z39,z56],[z12,z8,z22,z96,z39],[z13,z4,z106,z96,z39],[z13,z92,z106,z39,z56],[z13,z116,z8,z96,z39],[z14,z8,z106,z96,z39],[z14,z22,z106,z96,z39],[z15,z92,z22,z106,z39]]
def b4_6 : List (List Sig) := [[z16,z8,z22,z96,z39],[z17,z4,z106,z96,z39],[z17,z92,z106,z39,z56],[z17,z116,z8,z96,z39],[z18,z4,z106,z96,z39],[z18,z92,z106,z39,z56],[z18,z116,z8,z96,z39],[z19,z92,z22,z39,z56],[z21,z4,z22,z96,z39],[z21,z32,z8,z22,z56]]
def b4_7 : List (List Sig) := [[z21,z65,z8,z96,z39],[z21,z69,z8,z22,z56],[z21,z92,z22,z39,z56],[z23,z4,z106,z96,z39],[z23,z8,z106,z96,z39],[z23,z22,z106,z96,z39],[z24,z8,z106,z96,z39],[z25,z8,z106,z96,z39],[z26,z4,z106,z96,z39],[z26,z65,z106,z96,z39]]
def b4_8 : List (List Sig) := [[z26,z110,z96,z39,z56],[z26,z116,z8,z96,z39],[z26,z116,z22,z96,z39],[z26,z118,z96,z39,z56],[z28,z4,z106,z96,z39],[z28,z9,z8,z29,z56],[z28,z43,z106,z96,z29],[z28,z112,z8,z96,z39],[z28,z116,z8,z96,z39],[z30,z4,z106,z96,z39]]
def b4_9 : List (List Sig) := [[z30,z9,z8,z27,z56],[z30,z43,z106,z96,z27],[z30,z111,z8,z96,z39],[z30,z116,z8,z96,z39],[z31,z22,z106,z39,z56],[z32,z9,z8,z22,z56],[z32,z21,z8,z22,z56],[z32,z43,z22,z106,z96],[z32,z58,z22,z106,z96],[z32,z65,z8,z106,z39]]
def b4_10 : List (List Sig) := [[z34,z8,z106,z39,z56],[z34,z8,z106,z96,z39],[z35,z4,z22,z96,z39],[z35,z65,z8,z96,z39],[z35,z92,z22,z39,z56],[z36,z8,z22,z96,z56],[z37,z4,z22,z106,z96],[z37,z4,z121,z22,z96],[z37,z52,z8,z22,z96],[z37,z65,z8,z106,z96]]
def b4_11 : List (List Sig) := [[z37,z65,z121,z8,z96],[z37,z92,z22,z106,z56],[z37,z92,z121,z22,z56],[z37,z105,z121,z8,z56],[z37,z116,z8,z22,z96],[z38,z4,z0,z22,z96],[z38,z4,z22,z106,z96],[z38,z57,z8,z22,z96],[z38,z65,z0,z8,z96],[z38,z65,z8,z106,z96]]
def b4_12 : List (List Sig) := [[z38,z92,z0,z22,z56],[z38,z92,z22,z106,z56],[z38,z105,z0,z8,z56],[z38,z116,z8,z22,z96],[z40,z4,z22,z106,z96],[z40,z52,z22,z106,z96],[z41,z22,z106,z96,z39],[z42,z8,z22,z106,z96],[z43,z9,z22,z96,z56],[z43,z28,z106,z96,z29]]
def b4_13 : List (List Sig) := [[z43,z30,z106,z96,z27],[z43,z32,z22,z106,z96],[z43,z65,z106,z96,z39],[z43,z77,z22,z106,z96],[z43,z111,z22,z96,z29],[z43,z112,z22,z96,z27],[z43,z116,z22,z96,z39],[z44,z8,z96,z39,z56],[z46,z65,z8,z106,z39],[z47,z22,z106,z39,z56]]
def b4_14 : List (List Sig) := [[z48,z65,z8,z106,z39],[z48,z69,z8,z22,z106],[z48,z77,z8,z22,z106],[z49,z4,z22,z96,z39],[z49,z65,z8,z96,z39],[z49,z92,z22,z39,z56],[z50,z8,z22,z96,z39],[z50,z22,z106,z96,z39],[z51,z8,z22,z96,z39],[z51,z8,z106,z96,z39]]
def b4_15 : List (List Sig) := [[z51,z22,z106,z96,z39],[z52,z37,z8,z22,z96],[z52,z40,z22,z106,z96],[z52,z105,z0,z8,z39],[z53,z92,z22,z106,z39],[z54,z92,z22,z106,z39],[z55,z92,z22,z106,z39],[z57,z38,z8,z22,z96],[z57,z75,z22,z106,z96],[z57,z105,z121,z8,z39]]
def b4_16 : List (List Sig) := [[z58,z32,z22,z106,z96],[z58,z65,z106,z96,z39],[z58,z77,z22,z106,z96],[z58,z116,z22,z96,z39],[z59,z8,z22,z96,z39],[z60,z8,z106,z96,z39],[z61,z8,z106,z96,z39],[z63,z8,z106,z96,z39],[z64,z8,z106,z96,z39],[z65,z4,z106,z96,z39]]
def b4_17 : List (List Sig) := [[z65,z6,z106,z96,z39],[z65,z7,z106,z96,z39],[z65,z8,z106,z96,z39],[z65,z9,z8,z27,z29],[z65,z9,z8,z96,z39],[z65,z21,z8,z96,z39],[z65,z26,z106,z96,z39],[z65,z32,z8,z106,z39],[z65,z35,z8,z96,z39],[z65,z37,z8,z106,z96]]
def b4_18 : List (List Sig) := [[z65,z37,z121,z8,z96],[z65,z38,z0,z8,z96],[z65,z38,z8,z106,z96],[z65,z43,z106,z96,z39],[z65,z48,z8,z106,z39],[z65,z49,z8,z96,z39],[z65,z58,z106,z96,z39],[z65,z69,z8,z106,z39],[z65,z69,z8,z106,z96],[z65,z79,z8,z96,z39]]
def b4_19 : List (List Sig) := [[z65,z81,z8,z96,z39],[z65,z83,z8,z96,z39],[z65,z86,z8,z106,z39],[z65,z92,z0,z106,z39],[z65,z92,z8,z106,z39],[z65,z92,z22,z106,z39],[z65,z92,z106,z27,z39],[z65,z92,z106,z29,z39],[z65,z92,z106,z39],[z65,z92,z106,z39,z56]]
def b4_20 : List (List Sig) := [[z65,z92,z106,z96,z39],[z65,z92,z121,z0,z39],[z65,z92,z121,z106,z39],[z65,z97,z8,z106,z39],[z65,z105,z8,z106,z39],[z65,z110,z8,z96,z39],[z65,z110,z106,z96,z39],[z65,z111,z8,z96,z39],[z65,z112,z8,z96,z39],[z65,z116,z8,z96,z39]]
def b4_21 : List (List Sig) := [[z65,z118,z8,z96,z39],[z65,z120,z8,z96,z39],[z65,z120,z106,z96,z39],[z66,z65,z106,z96,z39],[z67,z22,z106,z39,z56],[z69,z4,z22,z106,z39],[z69,z4,z22,z106,z96],[z69,z9,z8,z22,z56],[z69,z21,z8,z22,z56],[z69,z48,z8,z22,z106]]
def b4_22 : List (List Sig) := [[z69,z65,z8,z106,z39],[z69,z65,z8,z106,z96],[z69,z77,z8,z22,z106],[z69,z116,z8,z22,z39],[z69,z116,z8,z22,z96],[z70,z8,z22,z39,z56],[z73,z8,z106,z39,z56],[z74,z22,z106,z96,z56],[z75,z4,z22,z106,z96],[z75,z57,z22,z106,z96]]
def b4_23 : List (List Sig) := [[z76,z8,z22,z96,z39],[z77,z43,z22,z106,z96],[z77,z48,z8,z22,z106],[z77,z58,z22,z106,z96],[z77,z69,z8,z22,z106],[z77,z92,z22,z106,z39],[z77,z92,z22,z106,z56],[z79,z4,z22,z96,z39],[z79,z65,z8,z96,z39],[z79,z92,z22,z39,z56]]
def b4_24 : List (List Sig) := [[z80,z8,z22,z96,z39],[z81,z4,z22,z96,z39],[z81,z65,z8,z96,z39],[z81,z92,z22,z39,z56],[z82,z8,z22,z96,z39],[z83,z4,z22,z96,z39],[z83,z65,z8,z96,z39],[z83,z92,z22,z39,z56],[z84,z22,z106,z39,z56],[z86,z4,z22,z106,z39]]
def b4_25 : List (List Sig) := [[z86,z65,z8,z106,z39],[z86,z116,z8,z22,z39],[z87,z8,z22,z96,z39],[z91,z8,z22,z39,z56],[z92,z5,z22,z106,z39],[z92,z9,z22,z39,z56],[z92,z13,z106,z39,z56],[z92,z15,z22,z106,z39],[z92,z17,z106,z39,z56],[z92,z18,z106,z39,z56]]
def b4_26 : List (List Sig) := [[z92,z21,z22,z39,z56],[z92,z22,z106,z39,z56],[z92,z35,z22,z39,z56],[z92,z37,z22,z106,z56],[z92,z37,z121,z22,z56],[z92,z38,z0,z22,z56],[z92,z38,z22,z106,z56],[z92,z49,z22,z39,z56],[z92,z53,z22,z106,z39],[z92,z54,z22,z106,z39]]
def b4_27 : List (List Sig) := [[z92,z55,z22,z106,z39],[z92,z65,z0,z106,z39],[z92,z65,z8,z106,z39],[z92,z65,z22,z106,z39],[z92,z65,z106,z27,z39],[z92,z65,z106,z29,z39],[z92,z65,z106,z39],[z92,z65,z106,z39,z56],[z92,z65,z106,z96,z39],[z92,z65,z121,z0,z39]]
def b4_28 : List (List Sig) := [[z92,z65,z121,z106,z39],[z92,z77,z22,z106,z39],[z92,z77,z22,z106,z56],[z92,z79,z22,z39,z56],[z92,z81,z22,z39,z56],[z92,z83,z22,z39,z56],[z92,z110,z22,z39,z56],[z92,z111,z22,z39,z56],[z92,z112,z22,z39,z56],[z92,z116,z8,z22,z39]]
def b4_29 : List (List Sig) := [[z92,z116,z22,z39,z56],[z92,z116,z22,z96,z39],[z92,z116,z22,z106,z39],[z92,z118,z22,z39,z56],[z92,z118,z106,z39,z56],[z92,z120,z22,z39,z56],[z93,z22,z106,z39,z56],[z94,z0,z22,z106,z39],[z94,z4,z22,z106,z39],[z94,z8,z22,z106,z39]]
def b4_30 : List (List Sig) := [[z94,z22,z106,z27,z39],[z94,z22,z106,z29,z39],[z94,z22,z106,z39],[z94,z22,z106,z39,z56],[z94,z22,z106,z96,z39],[z94,z92,z22,z106,z39],[z94,z121,z0,z22,z39],[z94,z121,z22,z106,z39],[z97,z4,z22,z106,z39],[z97,z65,z8,z106,z39]]
def b4_31 : List (List Sig) := [[z97,z116,z8,z22,z39],[z98,z8,z96,z39,z56],[z100,z22,z106,z39,z56],[z100,z121,z0,z39,z56],[z105,z4,z22,z106,z39],[z105,z4,z121,z0,z39],[z105,z37,z121,z8,z56],[z105,z38,z0,z8,z56],[z105,z52,z0,z8,z39],[z105,z57,z121,z8,z39]]
def b4_32 : List (List Sig) := [[z105,z65,z8,z106,z39],[z105,z116,z8,z22,z39],[z105,z118,z8,z39,z56],[z105,z120,z8,z39,z56],[z107,z4,z22,z96,z39],[z107,z8,z22,z96,z39],[z107,z22,z106,z96,z39],[z108,z8,z22,z96,z39],[z109,z8,z22,z96,z39],[z110,z4,z22,z96,z39]]
def b4_33 : List (List Sig) := [[z110,z26,z96,z39,z56],[z110,z65,z8,z96,z39],[z110,z65,z106,z96,z39],[z110,z92,z22,z39,z56],[z110,z116,z22,z96,z39],[z110,z118,z96,z39,z56],[z111,z4,z22,z96,z39],[z111,z30,z8,z96,z39],[z111,z43,z22,z96,z29],[z111,z65,z8,z96,z39]]
def b4_34 : List (List Sig) := [[z111,z92,z22,z39,z56],[z112,z4,z22,z96,z39],[z112,z28,z8,z96,z39],[z112,z43,z22,z96,z27],[z112,z65,z8,z96,z39],[z112,z92,z22,z39,z56],[z113,z8,z22,z96,z39],[z114,z8,z22,z96,z39],[z115,z8,z22,z96,z39],[z116,z4,z22,z96,z39]]
def b4_35 : List (List Sig) := [[z116,z6,z22,z96,z39],[z116,z7,z22,z96,z39],[z116,z8,z22,z96,z39],[z116,z13,z8,z96,z39],[z116,z17,z8,z96,z39],[z116,z18,z8,z96,z39],[z116,z26,z8,z96,z39],[z116,z26,z22,z96,z39],[z116,z28,z8,z96,z39],[z116,z30,z8,z96,z39]]
def b4_36 : List (List Sig) := [[z116,z37,z8,z22,z96],[z116,z38,z8,z22,z96],[z116,z43,z22,z96,z39],[z116,z58,z22,z96,z39],[z116,z65,z8,z96,z39],[z116,z69,z8,z22,z39],[z116,z69,z8,z22,z96],[z116,z86,z8,z22,z39],[z116,z92,z8,z22,z39],[z116,z92,z22,z39,z56]]
def b4_37 : List (List Sig) := [[z116,z92,z22,z96,z39],[z116,z92,z22,z106,z39],[z116,z97,z8,z22,z39],[z116,z105,z8,z22,z39],[z116,z110,z22,z96,z39],[z116,z118,z8,z96,z39],[z116,z120,z8,z96,z39],[z116,z120,z22,z96,z39],[z117,z116,z22,z96,z39],[z118,z4,z22,z96,z39]]
def b4_38 : List (List Sig) := [[z118,z4,z106,z96,z39],[z118,z26,z96,z39,z56],[z118,z65,z8,z96,z39],[z118,z92,z22,z39,z56],[z118,z92,z106,z39,z56],[z118,z105,z8,z39,z56],[z118,z110,z96,z39,z56],[z118,z116,z8,z96,z39],[z119,z8,z22,z96,z39],[z119,z8,z106,z96,z39]]
def b4_39 : List (List Sig) := [[z119,z65,z8,z96,z39],[z119,z116,z8,z96,z39],[z120,z4,z22,z96,z39],[z120,z4,z106,z96,z39],[z120,z65,z8,z96,z39],[z120,z65,z106,z96,z39],[z120,z92,z22,z39,z56],[z120,z105,z8,z39,z56],[z120,z116,z8,z96,z39],[z120,z116,z22,z96,z39]]
def tier4 : List (List Sig) := b4_0 ++ b4_1 ++ b4_2 ++ b4_3 ++ b4_4 ++ b4_5 ++ b4_6 ++ b4_7 ++ b4_8 ++ b4_9 ++ b4_10 ++ b4_11 ++ b4_12 ++ b4_13 ++ b4_14 ++ b4_15 ++ b4_16 ++ b4_17 ++ b4_18 ++ b4_19 ++ b4_20 ++ b4_21 ++ b4_22 ++ b4_23 ++ b4_24 ++ b4_25 ++ b4_26 ++ b4_27 ++ b4_28 ++ b4_29 ++ b4_30 ++ b4_31 ++ b4_32 ++ b4_33 ++ b4_34 ++ b4_35 ++ b4_36 ++ b4_37 ++ b4_38 ++ b4_39
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_0 : b4_0.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_1 : b4_1.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_2 : b4_2.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_3 : b4_3.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_4 : b4_4.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_5 : b4_5.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_6 : b4_6.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_7 : b4_7.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_8 : b4_8.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_9 : b4_9.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_10 : b4_10.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_11 : b4_11.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_12 : b4_12.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_13 : b4_13.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_14 : b4_14.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_15 : b4_15.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_16 : b4_16.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_17 : b4_17.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_18 : b4_18.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_19 : b4_19.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_20 : b4_20.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_21 : b4_21.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_22 : b4_22.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_23 : b4_23.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_24 : b4_24.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_25 : b4_25.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_26 : b4_26.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_27 : b4_27.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_28 : b4_28.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_29 : b4_29.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_30 : b4_30.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_31 : b4_31.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_32 : b4_32.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_33 : b4_33.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_34 : b4_34.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_35 : b4_35.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_36 : b4_36.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_37 : b4_37.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_38 : b4_38.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b4_39 : b4_39.all (fun v => !(escapes 3 tier3 v)) = true := by decide +kernel
theorem done4 : ∀ v ∈ tier4, v.Nodup → excluded 4 v := by
  apply tierStep done3
  simp only [tier4,List.all_append,chk_b4_0,chk_b4_1,chk_b4_2,chk_b4_3,chk_b4_4,chk_b4_5,chk_b4_6,chk_b4_7,chk_b4_8,chk_b4_9,chk_b4_10,chk_b4_11,chk_b4_12,chk_b4_13,chk_b4_14,chk_b4_15,chk_b4_16,chk_b4_17,chk_b4_18,chk_b4_19,chk_b4_20,chk_b4_21,chk_b4_22,chk_b4_23,chk_b4_24,chk_b4_25,chk_b4_26,chk_b4_27,chk_b4_28,chk_b4_29,chk_b4_30,chk_b4_31,chk_b4_32,chk_b4_33,chk_b4_34,chk_b4_35,chk_b4_36,chk_b4_37,chk_b4_38,chk_b4_39,Bool.and_self]
def b5_0 : List (List Sig) := [[z4,z0,z22,z106,z96,z39],[z4,z8,z22,z106,z96,z39],[z4,z22,z106,z96,z27,z39],[z4,z22,z106,z96,z29,z39],[z4,z22,z106,z96,z39],[z4,z22,z106,z96,z39,z56],[z4,z121,z0,z22,z96,z39],[z4,z121,z0,z106,z96,z39],[z4,z121,z22,z106,z96,z39],[z5,z8,z22,z106,z96,z39]]
def b5_1 : List (List Sig) := [[z6,z22,z106,z96,z39,z56],[z7,z22,z106,z96,z39,z56],[z9,z8,z22,z27,z29,z56],[z9,z8,z22,z96,z39,z56],[z13,z8,z106,z96,z39,z56],[z15,z8,z22,z106,z96,z39],[z17,z8,z106,z96,z39,z56],[z18,z8,z106,z96,z39,z56],[z21,z8,z22,z27,z29,z56],[z21,z8,z22,z96,z39,z56]]
def b5_2 : List (List Sig) := [[z26,z8,z106,z96,z39,z56],[z26,z22,z106,z96,z39,z56],[z28,z8,z106,z29,z39,z56],[z28,z8,z106,z96,z29,z39],[z28,z8,z106,z96,z39,z56],[z30,z8,z106,z27,z39,z56],[z30,z8,z106,z96,z27,z39],[z30,z8,z106,z96,z39,z56],[z32,z8,z22,z106,z39,z56],[z32,z8,z22,z106,z96,z39]]
def b5_3 : List (List Sig) := [[z32,z8,z22,z106,z96,z56],[z35,z8,z22,z96,z39,z56],[z37,z8,z22,z106,z96,z56],[z37,z121,z8,z22,z96,z56],[z38,z0,z8,z22,z96,z56],[z38,z8,z22,z106,z96,z56],[z40,z8,z22,z106,z96,z56],[z40,z121,z22,z106,z96,z56],[z43,z22,z106,z96,z27,z29],[z43,z22,z106,z96,z39,z56]]
def b5_4 : List (List Sig) := [[z48,z8,z22,z106,z39,z56],[z48,z8,z22,z106,z96,z39],[z49,z8,z22,z96,z39,z56],[z52,z0,z8,z22,z96,z39],[z52,z0,z8,z106,z96,z39],[z52,z0,z22,z106,z96,z39],[z52,z8,z22,z106,z96,z39],[z53,z8,z22,z106,z96,z39],[z54,z8,z22,z106,z96,z39],[z55,z8,z22,z106,z96,z39]]
def b5_5 : List (List Sig) := [[z57,z8,z22,z106,z96,z39],[z57,z121,z8,z22,z96,z39],[z57,z121,z8,z106,z96,z39],[z57,z121,z22,z106,z96,z39],[z58,z22,z106,z96,z27,z29],[z58,z22,z106,z96,z39,z56],[z65,z0,z8,z106,z96,z39],[z65,z8,z22,z106,z96,z39],[z65,z8,z106,z27,z29,z39],[z65,z8,z106,z96,z27,z39]]
def b5_6 : List (List Sig) := [[z65,z8,z106,z96,z29,z39],[z65,z8,z106,z96,z39],[z65,z8,z106,z96,z39,z56],[z65,z121,z0,z8,z96,z39],[z65,z121,z0,z106,z96,z39],[z65,z121,z8,z106,z96,z39],[z69,z8,z22,z106,z39,z56],[z69,z8,z22,z106,z96,z56],[z75,z0,z22,z106,z96,z56],[z75,z8,z22,z106,z96,z56]]
def b5_7 : List (List Sig) := [[z77,z8,z22,z106,z96,z39],[z77,z8,z22,z106,z96,z56],[z79,z8,z22,z96,z39,z56],[z81,z8,z22,z96,z39,z56],[z83,z8,z22,z96,z39,z56],[z86,z8,z22,z106,z39,z56],[z92,z0,z22,z106,z39,z56],[z92,z8,z22,z106,z39,z56],[z92,z22,z106,z27,z39,z56],[z92,z22,z106,z29,z39,z56]]
def b5_8 : List (List Sig) := [[z92,z22,z106,z39,z56],[z92,z22,z106,z96,z39,z56],[z92,z121,z0,z22,z39,z56],[z92,z121,z22,z106,z39,z56],[z97,z8,z22,z106,z39,z56],[z105,z8,z22,z106,z39,z56],[z105,z121,z0,z8,z39,z56],[z110,z8,z22,z96,z39,z56],[z110,z22,z106,z96,z39,z56],[z111,z8,z22,z96,z29,z39]]
def b5_9 : List (List Sig) := [[z111,z8,z22,z96,z39,z56],[z112,z8,z22,z96,z27,z39],[z112,z8,z22,z96,z39,z56],[z116,z0,z8,z22,z96,z39],[z116,z8,z22,z96,z27,z39],[z116,z8,z22,z96,z29,z39],[z116,z8,z22,z96,z39],[z116,z8,z22,z96,z39,z56],[z116,z8,z22,z106,z96,z39],[z116,z121,z0,z8,z96,z39]]
def b5_10 : List (List Sig) := [[z116,z121,z0,z22,z96,z39],[z116,z121,z8,z22,z96,z39],[z118,z8,z22,z96,z39,z56],[z118,z8,z106,z96,z39,z56],[z120,z8,z22,z96,z39,z56],[z120,z8,z106,z96,z39,z56],[z120,z22,z106,z96,z39,z56]]
def tier5 : List (List Sig) := b5_0 ++ b5_1 ++ b5_2 ++ b5_3 ++ b5_4 ++ b5_5 ++ b5_6 ++ b5_7 ++ b5_8 ++ b5_9 ++ b5_10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b5_0 : b5_0.all (fun v => !(escapes 4 tier4 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b5_1 : b5_1.all (fun v => !(escapes 4 tier4 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b5_2 : b5_2.all (fun v => !(escapes 4 tier4 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b5_3 : b5_3.all (fun v => !(escapes 4 tier4 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b5_4 : b5_4.all (fun v => !(escapes 4 tier4 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b5_5 : b5_5.all (fun v => !(escapes 4 tier4 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b5_6 : b5_6.all (fun v => !(escapes 4 tier4 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b5_7 : b5_7.all (fun v => !(escapes 4 tier4 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b5_8 : b5_8.all (fun v => !(escapes 4 tier4 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b5_9 : b5_9.all (fun v => !(escapes 4 tier4 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b5_10 : b5_10.all (fun v => !(escapes 4 tier4 v)) = true := by decide +kernel
theorem done5 : ∀ v ∈ tier5, v.Nodup → excluded 5 v := by
  apply tierStep done4
  simp only [tier5,List.all_append,chk_b5_0,chk_b5_1,chk_b5_2,chk_b5_3,chk_b5_4,chk_b5_5,chk_b5_6,chk_b5_7,chk_b5_8,chk_b5_9,chk_b5_10,Bool.and_self]
def b6_0 : List (List Sig) := [[z0,z8,z22,z106,z96,z39,z56],[z8,z22,z106,z27,z29,z39,z56],[z8,z22,z106,z96,z27,z29,z39],[z8,z22,z106,z96,z27,z29,z56],[z8,z22,z106,z96,z27,z39,z56],[z8,z22,z106,z96,z29,z39,z56],[z8,z22,z106,z96,z39,z56],[z121,z0,z8,z22,z96,z39,z56],[z121,z0,z8,z106,z96,z39,z56],[z121,z0,z22,z106,z96,z39,z56]]
def b6_1 : List (List Sig) := [[z121,z8,z22,z106,z96,z39,z56]]
def tier6 : List (List Sig) := b6_0 ++ b6_1
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b6_0 : b6_0.all (fun v => !(escapes 5 tier5 v)) = true := by decide +kernel
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem chk_b6_1 : b6_1.all (fun v => !(escapes 5 tier5 v)) = true := by decide +kernel
theorem done6 : ∀ v ∈ tier6, v.Nodup → excluded 6 v := by
  apply tierStep done5
  simp only [tier6,List.all_append,chk_b6_0,chk_b6_1,Bool.and_self]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem cover : initial.sublists.all (fun v => !needed 6 v || tier6.contains v) = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem sevenNonNot {C : Circuit} (fan : FanInTwo C) (spec : Represents A C) :
    7 ≤ C.gates.countP costly := by
  obtain ⟨k,t,S,cap,run,sub⟩ := tagExtract C.gates raw vals fan (output fan spec)
  obtain ⟨j,T,hj,r,st⟩ := compress run
  by_contra! few
  have inc : ∀ a ∈ T, a ∈ initial := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp (st ha)
    exact List.mem_map.mpr ⟨b,sub b hb,rfl⟩
  let v := initial.filter fun a => decide (a ∈ T)
  have eq : v.toFinset = T := by ext a; simp [v]; exact fun h => inc a h
  have hv : v.Nodup := initialND.filter _
  have mem : v ∈ initial.sublists := List.mem_sublists.mpr (List.filter_sublist ..)
  have runV : BL j v.toFinset := eq.symm ▸ r
  have jb : j ≤ 6 := by omega
  have result := List.all_eq_true.mp cover v mem
  have hv6 : v ∈ tier6 := by simpa [needed_yes hv runV jb] using result
  exact done6 v hv6 hv j jb runV
set_option maxRecDepth 80000 in
set_option maxHeartbeats 0 in
theorem lower (C : Circuit) (fan : FanInTwo C) (spec : Represents A C) : 8 ≤ C.size := by
  by_cases hn : ∃ g ∈ C.gates, g.op = .not
  · have L := sevenNonNot fan spec
    have strict : C.gates.countP costly < C.gates.length := by
      by_contra! opp
      have all := List.countP_eq_length.mp (Nat.le_antisymm (List.countP_le_length ..) opp)
      obtain ⟨g,hg,ho⟩ := hn
      simpa [costly,ho] using all g hg
    change 8 ≤ C.gates.length
    omega
  · have mono : Monotone2 C := by
      intro g hg
      obtain ⟨op,arity⟩ := fan g hg
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at op ⊢
      exact ⟨op.elim Or.inl (fun h => Or.inr (h.resolve_right (fun e => hn ⟨g,hg,e⟩))),arity⟩
    have b := Value641RepReads.reads_le A (s:=C.size) ⟨C,mono,le_rfl,spec⟩
    have cnt : (Value641RepReads.forcedL A).card + (Value641RepReads.forcedR A).card = 9 := by decide +kernel
    omega
end Value641
end PEqualNP.Outside.V_meta_123641__k8

theorem PEqualNP.Outside.V_meta_123641__k8 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706529 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706529 (5 * i.val + j.val)) C →
  8 ≤ C.size)) := by
  exact ⟨PEqualNP.Outside.V_meta_123641__k8.Value641.upper, fun C hf _ hr => PEqualNP.Outside.V_meta_123641__k8.Value641.lower C hf hr⟩

