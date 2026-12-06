import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72472_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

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

def sh (n i : ℕ) : ℕ := if i < n then i else i + 1
def rel (n : ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (sh n)⟩

theorem getD_ge (l : List Bool) (k : ℕ) (h : l.length ≤ k) : l.getD k false = false := by
  rw [List.getD_eq_default _ _ h]

theorem rel_ev (n : ℕ) : ∀ (gs : List Gate) (u u' : List Bool), n ≤ u.length →
    u'.length = u.length + 1 → (∀ i, u'.getD (sh n i) false = u.getD i false) →
    (ev u' (gs.map (rel n))).length = (ev u gs).length + 1 ∧
      ∀ i, (ev u' (gs.map (rel n))).getD (sh n i) false = (ev u gs).getD i false
  | [], u, u', _, hl, h => ⟨by simpa [ev] using hl, by simpa [ev] using h⟩
  | g :: gs, u, u', hn, hl, h => by
      have hv : (rel n g).op.eval ((rel n g).inputs.map fun i => u'.getD i false) =
          g.op.eval (g.inputs.map fun i => u.getD i false) := by
        simp only [rel, List.map_map]
        congr 1
        apply List.map_congr_left
        intro i _
        exact h i
      rw [List.map_cons, ev_cons, ev_cons, hv]
      apply rel_ev n gs
      · simp; omega
      · simp; omega
      · intro i
        set v := g.op.eval (g.inputs.map fun i => u.getD i false)
        rcases Nat.lt_trichotomy i u.length with hi | hi | hi
        · have : sh n i < u'.length := by unfold sh; split_ifs <;> omega
          rw [List.getD_append _ _ _ _ this, List.getD_append _ _ _ _ hi, h i]
        · have : sh n i = u'.length := by unfold sh; split_ifs <;> omega
          rw [this, hi]
          simp
        · have hs : sh n i = i + 1 := by unfold sh; split_ifs <;> omega
          rw [hs, getD_ge _ _ (by simp; omega), getD_ge _ _ (by simp; omega)]

def chain (op : GateOp) : ℕ → ℕ → List ℕ → List Gate
  | _, _, [] => []
  | acc, b, l :: rest => ⟨op, [acc, l]⟩ :: chain op b (b + 1) rest

def last : ℕ → ℕ → List ℕ → ℕ
  | acc, _, [] => acc
  | _, b, _ :: rest => last b (b + 1) rest

theorem chain_len (op : GateOp) : ∀ (acc b : ℕ) (L : List ℕ), (chain op acc b L).length = L.length
  | _, _, [] => rfl
  | acc, b, l :: rest => by simp [chain, chain_len op b (b + 1) rest]

theorem chain_gates (op : GateOp) : ∀ (acc b : ℕ) (L : List ℕ), ∀ g ∈ chain op acc b L,
    g.op = op ∧ g.inputs.length ≤ 2
  | _, _, [] => by simp [chain]
  | acc, b, l :: rest => by
      intro g hg
      simp only [chain, List.mem_cons] at hg
      rcases hg with hg | hg
      · subst hg; simp
      · exact chain_gates op b (b + 1) rest g hg

theorem last_lt : ∀ (acc b : ℕ) (L : List ℕ), acc < b → last acc b L < b + L.length
  | _, _, [], h => by simp [last]; omega
  | acc, b, l :: rest, h => by
      have := last_lt b (b + 1) rest (by omega)
      simp [last]; omega

theorem chain_eval (op : GateOp) (hop : op = .and ∨ op = .or) : ∀ (L : List ℕ) (acc b : ℕ)
    (w : List Bool), w.length = b → acc < b → (∀ l ∈ L, l < b) →
    (ev w (chain op acc b L)).getD (last acc b L) false =
      op.eval ((acc :: L).map (fun i => w.getD i false))
  | [], acc, b, w, hw, ha, hL => by
      simp [chain, last, ev]
      rcases hop with h | h <;> subst h <;> simp [GateOp.eval]
  | l :: rest, acc, b, w, hw, ha, hL => by
      simp only [chain, last, ev_cons]
      have hl : l < b := hL l (List.mem_cons_self)
      rw [chain_eval op hop rest b (b + 1) _ (by simp; omega) (by omega)
        (fun l' hl' => by have := hL l' (List.mem_cons_of_mem _ hl'); omega)]
      simp only [List.map_cons, List.map_nil]
      have hb : (w ++ [op.eval [w.getD acc false, w.getD l false]]).getD b false =
          op.eval [w.getD acc false, w.getD l false] := by simp [hw]
      have hr : ∀ l' ∈ rest, (w ++ [op.eval [w.getD acc false, w.getD l false]]).getD l' false =
          w.getD l' false := by
        intro l' hl'
        have := hL l' (List.mem_cons_of_mem _ hl')
        rw [List.getD_append _ _ _ _ (by omega)]
      rw [hb, List.map_congr_left hr]
      rcases hop with h | h <;> subst h <;> simp [GateOp.eval, Bool.and_assoc, Bool.or_assoc]

def outIdx (n : ℕ) (C : Circuit) (k : ℕ) : ℕ :=
  if C.output < n + C.size then sh n C.output else n + 1 + C.size + k

def build (opO opI : GateOp) (n : ℕ) (C : Circuit) : List ℕ → Circuit
  | [] => ⟨C.gates.map (rel n) ++ [⟨opI, []⟩], n + 1 + C.size⟩
  | l0 :: rest => ⟨C.gates.map (rel n) ++ chain opI l0 (n + 1 + C.size) rest ++
      [⟨opO, [outIdx n C (rest.length + 1), last l0 (n + 1 + C.size) rest]⟩],
      n + 1 + C.size + rest.length⟩

theorem build_size (opO opI : GateOp) (n : ℕ) (C : Circuit) (L : List ℕ) :
    (build opO opI n C L).size = C.size + max 1 L.length := by
  cases L with
  | nil => simp [build, Circuit.size]
  | cons l rest => simp [build, Circuit.size, chain_len]

theorem build_mono (opO opI : GateOp) (hO : opO = .and ∨ opO = .or) (hI : opI = .and ∨ opI = .or)
    (n : ℕ) (C : Circuit) (hC : Monotone2 C) (L : List ℕ) : Monotone2 (build opO opI n C L) := by
  have hrel : ∀ g ∈ C.gates.map (rel n), g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧
      g.inputs.length ≤ 2 := by
    intro g hg
    simp only [List.mem_map] at hg
    obtain ⟨g0, hg0, rfl⟩ := hg
    have := hC g0 hg0
    simpa [rel] using this
  have hI' : opI ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by rcases hI with h | h <;> simp [h]
  have hO' : opO ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by rcases hO with h | h <;> simp [h]
  cases L with
  | nil =>
      intro g hg
      simp only [build, List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | hg
      · exact hrel g hg
      · subst hg; exact ⟨hI', by simp⟩
  | cons l rest =>
      intro g hg
      simp only [build, List.mem_append, List.mem_singleton] at hg
      rcases hg with (hg | hg) | hg
      · exact hrel g hg
      · obtain ⟨h1, h2⟩ := chain_gates opI _ _ _ g hg
        exact ⟨h1 ▸ hI', h2⟩
      · subst hg; exact ⟨hO', by simp⟩

theorem eval_ev (C : Circuit) (x : List Bool) : C.eval x = (ev x C.gates).getD C.output false := rfl

theorem build_eval (opO opI : GateOp)
    (hop : (opO = .and ∧ opI = .or) ∨ (opO = .or ∧ opI = .and))
    (n : ℕ) (C : Circuit) (L : List ℕ) (hL : ∀ l ∈ L, l < n + 1) (x : List Bool) (hx : x.length = n)
    (h : Bool) :
    (build opO opI n C L).eval (x ++ [h]) =
      opO.eval [C.eval x, opI.eval (L.map fun l => (x ++ [h]).getD l false)] := by
  have hsh : ∀ i, (x ++ [h]).getD (sh n i) false = x.getD i false := by
    intro i
    unfold sh
    split_ifs with hi
    · rw [List.getD_append _ _ _ _ (by omega)]
    · rw [getD_ge _ _ (by simp; omega), getD_ge _ _ (by omega)]
  obtain ⟨hlen, hval⟩ := rel_ev n C.gates x (x ++ [h]) (by omega) (by simp) hsh
  set w := ev (x ++ [h]) (C.gates.map (rel n)) with hw
  have hlenC : (ev x C.gates).length = n + C.size := by rw [ev_length, hx]; rfl
  have hwl : w.length = n + 1 + C.size := by rw [hw, ev_length]; simp [Circuit.size]; omega
  cases L with
  | nil =>
      simp only [build, Circuit.eval, Circuit.wires]
      show (ev (x ++ [h]) _).getD _ false = _
      rw [ev_append, ← hw, ev_single, List.getD_append_right _ _ _ _ (by omega)]
      rcases hop with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 <;> subst h2 <;> simp [hwl, GateOp.eval]
  | cons l0 rest =>
      have hce := chain_eval opI (by rcases hop with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [h2]) rest l0
        (n + 1 + C.size) w hwl (by have := hL l0 List.mem_cons_self; omega)
        (fun l hl => by have := hL l (List.mem_cons_of_mem _ hl); omega)
      have hlast := last_lt l0 (n + 1 + C.size) rest (by have := hL l0 List.mem_cons_self; omega)
      set w2 := ev w (chain opI l0 (n + 1 + C.size) rest) with hw2
      have hw2l : w2.length = n + 1 + C.size + rest.length := by
        rw [hw2, ev_length, hwl, chain_len]
      have hc : w2.getD (outIdx n C (rest.length + 1)) false = C.eval x := by
        rw [eval_ev]
        unfold outIdx
        split_ifs with ho
        · rw [hw2, ev_getD_lt _ _ _ (by rw [hwl]; unfold sh; split_ifs <;> omega), hw, hval]
        · rw [getD_ge _ _ (by omega), getD_ge _ _ (by rw [hlenC]; simp [Circuit.size] at ho ⊢; omega)]
      have hmap : ∀ l ∈ l0 :: rest, w.getD l false = (x ++ [h]).getD l false := by
        intro l hl
        have := hL l hl
        rw [hw, ev_getD_lt _ _ _ (by simp; omega)]
      have hfin : (build opO opI n C (l0 :: rest)).eval (x ++ [h]) =
          opO.eval [w2.getD (outIdx n C (rest.length + 1)) false,
            w2.getD (last l0 (n + 1 + C.size) rest) false] := by
        simp only [build, Circuit.eval, Circuit.wires]
        show (ev (x ++ [h]) _).getD _ false = _
        rw [ev_append, ev_append, ← hw, ← hw2, ev_single, List.getD_append_right _ _ _ _ (by omega)]
        simp [hw2l]
      rw [hfin, hc, hce, List.map_congr_left hmap]

theorem ofFn_getD {n : ℕ} (r : Fin n → Bool) (b : Bool) (k : ℕ) :
    (List.ofFn r ++ [b]).getD k false = if h : k < n then r ⟨k, h⟩ else if k = n then b else false := by
  split_ifs with h1 h2
  · rw [List.getD_append _ _ _ _ (by simpa using h1)]
    all_goals simp [List.getD_eq_getElem?_getD, h1]
  · subst h2
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp
  · rw [getD_ge _ _ (by simp; omega)]

theorem ofFn_getD_fin {n : ℕ} (r : Fin n → Bool) (b : Bool) (i : Fin n) :
    (List.ofFn r ++ [b]).getD i.val false = r i := by
  rw [ofFn_getD]; simp

theorem ofFn_getD_n {n : ℕ} (r : Fin n → Bool) (b : Bool) :
    (List.ofFn r ++ [b]).getD n false = b := by
  rw [ofFn_getD]; simp

theorem ofFn_LeL {n : ℕ} (r r' : Fin n → Bool) (b b' : Bool) (hr : ∀ i, r i = true → r' i = true)
    (hb : b = true → b' = true) : LeL (List.ofFn r ++ [b]) (List.ofFn r' ++ [b']) := by
  refine ⟨by simp, fun k hk => ?_⟩
  rw [ofFn_getD] at hk ⊢
  split_ifs at hk ⊢ with h1 h2
  all_goals first | exact hr _ hk | exact hb hk | simp at hk

theorem mono_eval (D : Circuit) (hD : Monotone2 D) (u v : List Bool) (h : LeL u v)
    (hu : D.eval u = true) : D.eval v = true := by
  have hops : ∀ g ∈ D.gates, g.op = .and ∨ g.op = .or := by
    intro g hg
    have := (hD g hg).1
    simpa using this
  have := ev_mono D.gates hops u v h
  exact this.2 _ hu

section Comb
variable {n : ℕ}

theorem exists_min (p : Finset (Fin n) → Prop) : ∀ (k : ℕ) (x : Finset (Fin n)), x.card = k → p x →
    ∃ y, p y ∧ y ⊆ x ∧ ∀ z, p z → z ⊆ y → z = y := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x hk hx
    by_cases hm : ∀ z, p z → z ⊆ x → z = x
    · exact ⟨x, hx, subset_rfl, hm⟩
    · push Not at hm
      obtain ⟨z, hz, hzx, hne⟩ := hm
      have hlt : z.card < k := hk ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hzx, hne⟩)
      obtain ⟨y, hy, hyz, hmin⟩ := ih z.card hlt z rfl hz
      exact ⟨y, hy, hyz.trans hzx, hmin⟩

theorem exists_max (p : Finset (Fin n) → Prop) (x : Finset (Fin n)) (hx : p x) :
    ∃ y, p y ∧ x ⊆ y ∧ ∀ z, p z → y ⊆ z → y = z := by
  obtain ⟨y, hy, hyx, hmin⟩ := exists_min (fun w => p wᶜ) _ xᶜ rfl (by simpa using hx)
  refine ⟨yᶜ, hy, Finset.subset_compl_comm.1 hyx, fun z hz hyz => ?_⟩
  have := hmin zᶜ (by simpa using hz) (compl_le_iff_compl_le.mp hyz)
  rw [← this, compl_compl]

def lab (E : Finset (Finset (Fin n))) (X : Finset (Fin n)) : Prop := ∃ e ∈ E, e ⊆ X
def minT (H : Finset (Fin n) → Bool) (m : Finset (Fin n)) : Prop :=
  H m = true ∧ ∀ Y, H Y = true → Y ⊆ m → Y = m
def maxF (H : Finset (Fin n) → Bool) (z : Finset (Fin n)) : Prop :=
  H z = false ∧ ∀ Y, H Y = false → z ⊆ Y → z = Y
def maxI (E : Finset (Finset (Fin n))) (i : Finset (Fin n)) : Prop :=
  ¬ lab E i ∧ ∀ Y, ¬ lab E Y → i ⊆ Y → i = Y
def famP (E : Finset (Finset (Fin n))) (H : Finset (Fin n) → Bool) (X : Finset (Fin n)) : Prop :=
  ∃ e ∈ E, ∃ m, minT H m ∧ e ∪ m = X
def famN (E : Finset (Finset (Fin n))) (H : Finset (Fin n) → Bool) (X : Finset (Fin n)) : Prop :=
  ∃ i, maxI E i ∧ ∃ z, maxF H z ∧ i ∩ z = X
def inP (E : Finset (Finset (Fin n))) (H : Finset (Fin n) → Bool) (X : Finset (Fin n)) : Prop :=
  (X ∈ E ∧ H X = false) ∨ (famP E H X ∧ ∀ Y, famP E H Y → Y ⊆ X → Y = X)
def inN (E : Finset (Finset (Fin n))) (H : Finset (Fin n) → Bool) (X : Finset (Fin n)) : Prop :=
  (maxI E X ∧ H X = true) ∨ (famN E H X ∧ ∀ Y, famN E H Y → X ⊆ Y → X = Y)

variable (E : Finset (Finset (Fin n))) (H : Finset (Fin n) → Bool)
  (hE : ∀ e ∈ E, e.card = 2) (hH : ∀ X Y : Finset (Fin n), X ⊆ Y → H X = true → H Y = true)
include hH

theorem lab_mono {X Y : Finset (Fin n)} (h : X ⊆ Y) (hx : lab E X) : lab E Y := by
  obtain ⟨e, he, hex⟩ := hx; exact ⟨e, he, hex.trans h⟩

theorem hF {X Y : Finset (Fin n)} (h : X ⊆ Y) (hy : H Y = false) : H X = false := by
  cases hx : H X
  · rfl
  · rw [hH X Y h hx] at hy; exact hy

theorem ex_minT {X : Finset (Fin n)} (hx : H X = true) : ∃ m, minT H m ∧ m ⊆ X := by
  obtain ⟨y, hy, hyx, hmin⟩ := exists_min (fun w => H w = true) _ X rfl hx
  exact ⟨y, ⟨hy, hmin⟩, hyx⟩

theorem ex_maxF {X : Finset (Fin n)} (hx : H X = false) : ∃ z, maxF H z ∧ X ⊆ z := by
  obtain ⟨y, hy, hyx, hmax⟩ := exists_max (fun w => H w = false) X hx
  exact ⟨y, ⟨hy, hmax⟩, hyx⟩

theorem ex_maxI {X : Finset (Fin n)} (hx : ¬ lab E X) : ∃ i, maxI E i ∧ X ⊆ i := by
  obtain ⟨y, hy, hyx, hmax⟩ := exists_max (fun w => ¬ lab E w) X hx
  exact ⟨y, ⟨hy, hmax⟩, hyx⟩

theorem famP_H {X : Finset (Fin n)} (h : famP E H X) : H X = true := by
  obtain ⟨e, _, m, hm, rfl⟩ := h
  exact hH m _ Finset.subset_union_right hm.1

theorem famN_H {X : Finset (Fin n)} (h : famN E H X) : H X = false := by
  obtain ⟨i, _, z, hz, rfl⟩ := h
  exact hF H hH Finset.inter_subset_right hz.1

theorem famN_lab {X : Finset (Fin n)} (h : famN E H X) : ¬ lab E X := by
  obtain ⟨i, hi, z, _, rfl⟩ := h
  exact fun hl => hi.1 (lab_mono E H hH Finset.inter_subset_left hl)

theorem part1 (f : Finset (Fin n) → Bool → Bool)
    (hf : ∀ Y Y' b b', Y ⊆ Y' → (b = true → b' = true) → f Y b = true → f Y' b' = true)
    (hq : ∀ X, inP E H X ∨ inN E H X → (f X (!H X) = true ↔ lab E X)) :
    ∀ X, (f X (!H X) = true ↔ lab E X) := by
  intro X
  by_cases hl : lab E X
  · refine ⟨fun _ => hl, fun _ => ?_⟩
    obtain ⟨e, he, hex⟩ := hl
    cases hX : H X
    · have hHe : H e = false := hF H hH hex hX
      have h1 := (hq e (Or.inl (Or.inl ⟨he, hHe⟩))).2 ⟨e, he, subset_rfl⟩
      rw [hHe] at h1
      exact hf e X _ _ hex (fun h => by simpa using h) h1
    · obtain ⟨m, hm, hmX⟩ := ex_minT H hH hX
      have hfam : famP E H (e ∪ m) := ⟨e, he, m, hm, rfl⟩
      obtain ⟨p, hp, hpem, hpmin⟩ := exists_min (famP E H) _ (e ∪ m) rfl hfam
      have hHp := famP_H E H hH hp
      have hlp : lab E p := by
        obtain ⟨e', he', m', _, rfl⟩ := hp
        exact ⟨e', he', Finset.subset_union_left⟩
      have h1 := (hq p (Or.inl (Or.inr ⟨hp, hpmin⟩))).2 hlp
      rw [hHp] at h1
      exact hf p X _ _ (hpem.trans (Finset.union_subset hex hmX)) (fun h => h) h1
  · refine ⟨fun h => ?_, fun h => absurd h hl⟩
    exfalso
    obtain ⟨i, hi, hXi⟩ := ex_maxI E H hH hl
    cases hX : H X
    · obtain ⟨z, hz, hXz⟩ := ex_maxF H hH hX
      have hfam : famN E H (i ∩ z) := ⟨i, hi, z, hz, rfl⟩
      obtain ⟨q, hq', hiq, hqmax⟩ := exists_max (famN E H) (i ∩ z) hfam
      have hHq := famN_H E H hH hq'
      have h1 := hq q (Or.inr (Or.inr ⟨hq', hqmax⟩))
      rw [hHq] at h1
      rw [hX] at h
      exact famN_lab E H hH hq' (h1.1 (hf X q _ _ ((Finset.subset_inter hXi hXz).trans hiq)
        (fun h => h) h))
    · have hHi : H i = true := hH X i hXi hX
      have h1 := hq i (Or.inr (Or.inl ⟨hi, hHi⟩))
      rw [hHi] at h1
      rw [hX] at h
      exact hi.1 (h1.1 (hf X i _ _ hXi (fun h => h) h))

include hE

theorem P_char {X : Finset (Fin n)} (hX : inP E H X) : lab E X ∧ ∀ Y, Y ≠ X → lab E Y →
    (∃ i ∈ Y, i ∉ X) ∨ (H X = true ∧ H Y = false) := by
  refine ⟨?_, fun Y hne hlY => ?_⟩
  · rcases hX with ⟨hXE, _⟩ | ⟨⟨e, he, m, _, rfl⟩, _⟩
    · exact ⟨X, hXE, subset_rfl⟩
    · exact ⟨e, he, Finset.subset_union_left⟩
  · by_contra hc
    push Not at hc
    obtain ⟨hsub, hH2⟩ := hc
    have hYX : Y ⊆ X := fun i hi => hsub i hi
    obtain ⟨e', he', he'Y⟩ := hlY
    rcases hX with ⟨hXE, hHX⟩ | ⟨hfam, hmin⟩
    · have : e' = X := Finset.eq_of_subset_of_card_le (he'Y.trans hYX) (by rw [hE _ he', hE _ hXE])
      exact hne (Finset.Subset.antisymm hYX (this ▸ he'Y))
    · have hHX := famP_H E H hH hfam
      have hHY : H Y = true := by
        cases h : H Y
        · exact absurd h (hH2 hHX)
        · rfl
      obtain ⟨m, hm, hmY⟩ := ex_minT H hH hHY
      have := hmin (e' ∪ m) ⟨e', he', m, hm, rfl⟩ ((Finset.union_subset he'Y hmY).trans hYX)
      exact hne (Finset.Subset.antisymm hYX (this ▸ Finset.union_subset he'Y hmY))

omit hE in
theorem N_char {X : Finset (Fin n)} (hX : inN E H X) : ¬ lab E X ∧ ∀ Y, Y ≠ X → ¬ lab E Y →
    (∃ i ∈ X, i ∉ Y) ∨ (H X = false ∧ H Y = true) := by
  refine ⟨?_, fun Y hne hlY => ?_⟩
  · rcases hX with ⟨hi, _⟩ | ⟨hfam, _⟩
    · exact hi.1
    · exact famN_lab E H hH hfam
  · by_contra hc
    push Not at hc
    obtain ⟨hsub, hH2⟩ := hc
    have hXY : X ⊆ Y := fun i hi => hsub i hi
    rcases hX with ⟨hi, _⟩ | ⟨hfam, hmax⟩
    · exact hne (hi.2 Y hlY hXY).symm
    · have hHX := famN_H E H hH hfam
      have hHY : H Y = false := by
        cases h : H Y
        · rfl
        · exact absurd h (hH2 hHX)
      obtain ⟨i, hi, hYi⟩ := ex_maxI E H hH hlY
      obtain ⟨z, hz, hYz⟩ := ex_maxF H hH hHY
      have := hmax (i ∩ z) ⟨i, hi, z, hz, rfl⟩ (hXY.trans (Finset.subset_inter hYi hYz))
      exact hne (Finset.Subset.antisymm (this ▸ Finset.subset_inter hYi hYz) hXY)

end Comb
end PEqualNP.Outside.L_meta_72472_aux

theorem PEqualNP.Outside.L_meta_72472 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat,
  let W := Finset (Fin n)
  let all := (Finset.univ : Finset W)
  let minF := fun (F : Finset W) =>
    F.filter (fun X => ∀ Y ∈ F, Y ⊆ X → Y = X)
  let maxF := fun (F : Finset W) =>
    F.filter (fun X => ∀ Y ∈ F, X ⊆ Y → X = Y)
  ∀ (E : Finset W) (H : W → Bool),
    (∀ e ∈ E, e.card = 2) →
    (∀ X Y : W, X ⊆ Y → H X = true → H Y = true) →
    let raw := fun X : W => List.ofFn (fun i : Fin n => decide (i ∈ X))
    let label := fun X : W => decide (∃ e ∈ E, e ⊆ X)
    let M := minF (all.filter (fun X => H X = true))
    let Z := maxF (all.filter (fun X => H X = false))
    let I := maxF (all.filter (fun X => label X = false))
    let P := (E.filter (fun e => H e = false)) ∪
      minF (E.biUnion (fun e => M.image (fun m => e ∪ m)))
    let N := (I.filter (fun x => H x = true)) ∪
      maxF (I.biUnion (fun x => Z.image (fun z => x ∩ z)))
    let read := fun (D : PEqualNP.CircuitLowerBounds.Circuit) (X : W) =>
      D.eval (raw X ++ [!(H X)])
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C → (∀ X : W, C.eval (raw X) = label X) →
      ∀ Q : Finset W,
        (P ∪ N ⊆ Q → ∀ D : PEqualNP.CircuitLowerBounds.Circuit,
          PEqualNP.MetaComplexity.Monotone2 D → (∀ X ∈ Q, read D X = label X) →
          ∀ X : W, read D X = label X) ∧
        ∀ X ∈ P ∪ N, ∃ D : PEqualNP.CircuitLowerBounds.Circuit,
          PEqualNP.MetaComplexity.Monotone2 D ∧
          D.size ≤ C.size + max 1 (if label X then
            n - X.card + (if H X then 1 else 0) else
            X.card + (if H X then 0 else 1)) ∧
          ∀ Y : W, read D Y = if Y = X then !(label Y) else label Y := by
  intro n W
  dsimp (config := {zeta := false}) only [W]
  intro all minF maxF E H hE hH raw label M Z I P N read C hC hCl Q
  have hlab : ∀ X, label X = true ↔ L_meta_72472_aux.lab E X := by
    intro X; simp only [label, L_meta_72472_aux.lab, decide_eq_true_iff]; try rfl
  have hPm : ∀ X, X ∈ P ↔ L_meta_72472_aux.inP E H X := by
    intro X
    simp only [P, M, minF, all, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_univ, true_and, L_meta_72472_aux.inP, L_meta_72472_aux.famP,
      L_meta_72472_aux.minT]
    convert Iff.rfl
  have hNm : ∀ X, X ∈ N ↔ L_meta_72472_aux.inN E H X := by
    intro X
    simp only [N, I, Z, maxF, all, label, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_univ, true_and, decide_eq_false_iff_not, L_meta_72472_aux.inN,
      L_meta_72472_aux.famN, L_meta_72472_aux.maxI, L_meta_72472_aux.maxF, L_meta_72472_aux.lab]
    convert Iff.rfl
  have hmono : ∀ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D →
      ∀ (Y Y' : Finset (Fin n)) (b b' : Bool), Y ⊆ Y' → (b = true → b' = true) →
      D.eval (raw Y ++ [b]) = true → D.eval (raw Y' ++ [b']) = true := by
    intro D hD Y Y' b b' hY hb h
    exact L_meta_72472_aux.mono_eval D hD _ _ (L_meta_72472_aux.ofFn_LeL _ _ b b'
      (fun i hi => by simp only [decide_eq_true_iff] at hi ⊢; exact hY hi) hb) h
  have hrawlen : ∀ Y : Finset (Fin n), (raw Y).length = n := fun Y => by simp [raw]
  refine ⟨fun hPQ D hD hDQ X => ?_, fun X hX => ?_⟩
  · have key := L_meta_72472_aux.part1 E H hH (fun Y b => D.eval (raw Y ++ [b]))
      (fun Y Y' b b' => hmono D hD Y Y' b b') (fun X hX' => by
        have hXQ : X ∈ Q := hPQ (by simp only [Finset.mem_union]; exact hX'.imp (hPm X).2 (hNm X).2)
        have := hDQ X hXQ
        show D.eval (raw X ++ [!H X]) = true ↔ _
        rw [← hlab X]
        exact Iff.of_eq (congrArg (· = true) this))
    exact Bool.eq_iff_iff.2 ((key X).trans (hlab X).symm)
  · simp only [Finset.mem_union] at hX
    rcases hX with hXP | hXN
    · have hip := (hPm X).1 hXP
      obtain ⟨hlX, hY⟩ := L_meta_72472_aux.P_char E H hE hH hip
      have hlX' : label X = true := (hlab X).2 hlX
      let L : List ℕ := (Xᶜ.toList.map Fin.val) ++ (if H X = true then [n] else [])
      have hLlt : ∀ l ∈ L, l < n + 1 := by
        intro l hl
        simp only [L, List.mem_append, List.mem_map] at hl
        rcases hl with ⟨i, _, rfl⟩ | hl
        · omega
        · split_ifs at hl <;> simp at hl; omega
      refine ⟨L_meta_72472_aux.build .and .or n C L,
        L_meta_72472_aux.build_mono _ _ (Or.inl rfl) (Or.inr rfl) n C hC L, ?_, ?_⟩
      · rw [L_meta_72472_aux.build_size, if_pos hlX']
        cases hh : H X <;> simp [L, hh, Finset.card_compl]
      · intro Y
        have hev := L_meta_72472_aux.build_eval .and .or (Or.inl ⟨rfl, rfl⟩) n C L hLlt (raw Y)
          (hrawlen Y) (!H Y)
        show (L_meta_72472_aux.build .and .or n C L).eval (raw Y ++ [!H Y]) = _
        rw [hev, hCl Y]
        have hany : PEqualNP.CircuitLowerBounds.GateOp.or.eval
            (L.map fun l => (raw Y ++ [!H Y]).getD l false) = true ↔
            (∃ i ∉ X, i ∈ Y) ∨ (H X = true ∧ H Y = false) := by
          cases hh : H X <;>
            simp [L, hh, PEqualNP.CircuitLowerBounds.GateOp.eval, List.any_eq_true, raw,
              L_meta_72472_aux.ofFn_getD_n]
        by_cases hYX : Y = X
        · subst hYX
          rw [if_pos rfl, hlX']
          have : PEqualNP.CircuitLowerBounds.GateOp.or.eval
              (L.map fun l => (raw Y ++ [!H Y]).getD l false) = false := by
            cases h : PEqualNP.CircuitLowerBounds.GateOp.or.eval
              (L.map fun l => (raw Y ++ [!H Y]).getD l false)
            · rfl
            · rcases hany.1 h with ⟨i, hi', hi⟩ | ⟨h1, h2⟩
              · exact absurd hi hi'
              · rw [h1] at h2; exact absurd h2 (by simp)
          rw [this]; rfl
        · rw [if_neg hYX]
          cases hlY : label Y
          · simp [PEqualNP.CircuitLowerBounds.GateOp.eval]
          · have := hany.2 (by
              rcases hY Y hYX ((hlab Y).1 hlY) with ⟨i, hi, hi'⟩ | h
              · exact Or.inl ⟨i, hi', hi⟩
              · exact Or.inr h)
            rw [this]; rfl
    · have hin := (hNm X).1 hXN
      obtain ⟨hlX, hY⟩ := L_meta_72472_aux.N_char E H hH hin
      have hlX' : label X = false := by
        cases h : label X
        · rfl
        · exact absurd ((hlab X).1 h) hlX
      let L : List ℕ := (X.toList.map Fin.val) ++ (if H X = true then [] else [n])
      have hLlt : ∀ l ∈ L, l < n + 1 := by
        intro l hl
        simp only [L, List.mem_append, List.mem_map] at hl
        rcases hl with ⟨i, _, rfl⟩ | hl
        · omega
        · split_ifs at hl <;> simp at hl; omega
      refine ⟨L_meta_72472_aux.build .or .and n C L,
        L_meta_72472_aux.build_mono _ _ (Or.inr rfl) (Or.inl rfl) n C hC L, ?_, ?_⟩
      · rw [L_meta_72472_aux.build_size, if_neg (by rw [hlX']; simp)]
        cases hh : H X <;> simp [L, hh]
      · intro Y
        have hev := L_meta_72472_aux.build_eval .or .and (Or.inr ⟨rfl, rfl⟩) n C L hLlt (raw Y)
          (hrawlen Y) (!H Y)
        show (L_meta_72472_aux.build .or .and n C L).eval (raw Y ++ [!H Y]) = _
        rw [hev, hCl Y]
        have hall : PEqualNP.CircuitLowerBounds.GateOp.and.eval
            (L.map fun l => (raw Y ++ [!H Y]).getD l false) = true ↔
            (∀ i ∈ X, i ∈ Y) ∧ (H X = false → H Y = false) := by
          cases hh : H X <;>
            simp [L, hh, PEqualNP.CircuitLowerBounds.GateOp.eval, List.all_eq_true, raw,
              L_meta_72472_aux.ofFn_getD_fin, L_meta_72472_aux.ofFn_getD_n]
        by_cases hYX : Y = X
        · subst hYX
          rw [if_pos rfl, hlX']
          have := hall.2 ⟨fun i hi => hi, fun h => h⟩
          rw [this]; rfl
        · rw [if_neg hYX]
          cases hlY : label Y
          · have : PEqualNP.CircuitLowerBounds.GateOp.and.eval
                (L.map fun l => (raw Y ++ [!H Y]).getD l false) = false := by
              cases h : PEqualNP.CircuitLowerBounds.GateOp.and.eval
                (L.map fun l => (raw Y ++ [!H Y]).getD l false)
              · rfl
              · obtain ⟨h1, h2⟩ := hall.1 h
                have hnl : ¬ L_meta_72472_aux.lab E Y := fun hl => by
                  rw [(hlab Y).2 hl] at hlY; exact absurd hlY (by simp)
                rcases hY Y hYX hnl with ⟨i, hi, hi'⟩ | ⟨h3, h4⟩
                · exact absurd (h1 i hi) hi'
                · rw [h2 h3] at h4; exact absurd h4 (by simp)
            rw [this]; rfl
          · simp [PEqualNP.CircuitLowerBounds.GateOp.eval]
