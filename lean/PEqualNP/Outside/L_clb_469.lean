import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_469_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def run (gs : List Gate) (w : List Bool) : List Bool := gs.foldl stepW w

lemma wires_eq (C : Circuit) (x : List Bool) : C.wires x = run C.gates x := rfl

lemma run_nil (w : List Bool) : run [] w = w := rfl

lemma run_append (gs1 gs2 : List Gate) (w : List Bool) :
    run (gs1 ++ gs2) w = run gs2 (run gs1 w) := by
  simp [run, List.foldl_append]

lemma run_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    run (gs ++ [g]) w = run gs w ++ [g.op.eval (g.inputs.map fun i => (run gs w).getD i false)] := by
  rw [run_append]; rfl

lemma length_run (gs : List Gate) (w : List Bool) : (run gs w).length = w.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton gs g ih => rw [run_snoc]; simp [ih]; omega

lemma getD_snoc_lt (l : List Bool) (a : Bool) (i : ℕ) (h : i < l.length) :
    (l ++ [a]).getD i false = l.getD i false := List.getD_append _ _ _ _ h

lemma getD_snoc_eq (l : List Bool) (a : Bool) : (l ++ [a]).getD l.length false = a := by
  rw [List.getD_append_right _ _ _ _ le_rfl]; simp

lemma getD_snoc_gt (l : List Bool) (a : Bool) (i : ℕ) (h : l.length < i) :
    (l ++ [a]).getD i false = false := List.getD_eq_default _ _ (by simp; omega)

lemma run_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (run gs w).getD i false = w.getD i false := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [run_snoc, getD_snoc_lt _ _ _ (by rw [length_run]; omega), ih]

lemma run_getD_ge (gs : List Gate) (w : List Bool) (i : ℕ) (h : w.length + gs.length ≤ i) :
    (run gs w).getD i false = false := List.getD_eq_default _ _ (by rw [length_run]; omega)

lemma all_mono (l : List ℕ) (f f' : ℕ → Bool) (h : ∀ i, f i ≤ f' i) :
    (l.map f).all id ≤ (l.map f').all id := by
  cases h1 : (l.map f).all id
  · exact Bool.false_le _
  · have h2 : (l.map f').all id = true := by
      rw [List.all_eq_true] at h1 ⊢
      intro b hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      exact Bool.le_iff_imp.mp (h a) (h1 _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
    rw [h2]

lemma any_mono (l : List ℕ) (f f' : ℕ → Bool) (h : ∀ i, f i ≤ f' i) :
    (l.map f).any id ≤ (l.map f').any id := by
  cases h1 : (l.map f).any id
  · exact Bool.false_le _
  · have h2 : (l.map f').any id = true := by
      rw [List.any_eq_true] at h1 ⊢
      obtain ⟨b, hb, hbt⟩ := h1
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      exact ⟨f' a, List.mem_map.mpr ⟨a, ha, rfl⟩, Bool.le_iff_imp.mp (h a) hbt⟩
    rw [h2]


/-! gates -/

def isNot (g : Gate) : Bool := match g.op with | GateOp.not => true | _ => false

lemma isNot_iff (g : Gate) : isNot g = true ↔ g.op = GateOp.not := by
  obtain ⟨op, inp⟩ := g
  cases op <;> simp [isNot]

def constG (b : Bool) : Gate := ⟨if b then GateOp.and else GateOp.or, []⟩

def inpV (g : Gate) (w : List Bool) : Bool := (g.inputs.map fun i => w.getD i false).headD false

lemma stepW_const (w : List Bool) (b : Bool) : stepW w (constG b) = w ++ [b] := by
  cases b <;> rfl

lemma stepW_not (w : List Bool) (g : Gate) (h : isNot g = true) : stepW w g = w ++ [!(inpV g w)] := by
  have hop := (isNot_iff g).mp h
  simp only [stepW, inpV, hop, GateOp.eval]

lemma inpV_mono (g : Gate) (a b : List Bool) (h : ∀ i, a.getD i false ≤ b.getD i false) :
    inpV g a ≤ inpV g b := by
  unfold inpV
  cases g.inputs with
  | nil => simp
  | cons i t => simpa using h i

lemma eval_mono (g : Gate) (h : g.op = GateOp.and ∨ g.op = GateOp.or) (f f' : ℕ → Bool) (hf : ∀ i, f i ≤ f' i) :
    g.op.eval (g.inputs.map f) ≤ g.op.eval (g.inputs.map f') := by
  rcases h with h | h <;> rw [h] <;> simp only [GateOp.eval]
  · exact all_mono _ _ _ hf
  · exact any_mono _ _ _ hf

lemma LeW_snoc (a b : List Bool) (hl : a.length = b.length) (h : ∀ i, a.getD i false ≤ b.getD i false)
    (u v : Bool) (huv : u ≤ v) : ∀ i, (a ++ [u]).getD i false ≤ (b ++ [v]).getD i false := by
  intro i
  rcases lt_trichotomy i a.length with h1 | h1 | h1
  · rw [getD_snoc_lt _ _ _ h1, getD_snoc_lt _ _ _ (by omega)]; exact h i
  · subst h1; rw [getD_snoc_eq, hl, getD_snoc_eq]; exact huv
  · rw [getD_snoc_gt _ _ _ h1]; exact Bool.false_le _

/-! the true run with its NOT outputs -/

def s1 (st : List Bool × List Bool) (g : Gate) : List Bool × List Bool :=
  (stepW st.1 g, if isNot g then st.2 ++ [!(inpV g st.1)] else st.2)

def F1 (gs : List Gate) (x : List Bool) : List Bool × List Bool := gs.foldl s1 (x, [])

lemma F1_snoc (gs : List Gate) (g : Gate) (x : List Bool) : F1 (gs ++ [g]) x = s1 (F1 gs x) g := by
  simp [F1, List.foldl_append]

lemma F1_fst (gs : List Gate) (x : List Bool) : (F1 gs x).1 = run gs x := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [F1_snoc, run_append]
    show stepW (F1 gs x).1 g = _
    rw [ih]; rfl

lemma F1_len (gs : List Gate) (x : List Bool) : (F1 gs x).2.length = (gs.filter isNot).length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [F1_snoc, List.filter_append]
    cases h : isNot g <;> simp [s1, h, ih]

/-! big-endian value of a bit list -/

def bv (l : List Bool) : ℕ := l.foldl (fun a b => 2 * a + (if b then 1 else 0)) 0

lemma bv_snoc (l : List Bool) (b : Bool) : bv (l ++ [b]) = 2 * bv l + (if b then 1 else 0) := by
  simp [bv, List.foldl_append]

lemma bv_lt (l : List Bool) : bv l < 2 ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [bv]
  | append_singleton l b ih =>
    rw [bv_snoc, List.length_append, List.length_singleton, pow_succ]
    split <;> omega

lemma bv_step (x y : List Bool) (h : bv x < bv y) (a c : Bool) : bv (x ++ [a]) < bv (y ++ [c]) := by
  rw [bv_snoc, bv_snoc]; split <;> split <;> omega

lemma bv_exists (t J : ℕ) (h : J < 2 ^ t) : ∃ L : List Bool, L.length = t ∧ bv L = J := by
  induction t generalizing J with
  | zero => exact ⟨[], rfl, by simp at h; simp [bv, h]⟩
  | succ t ih =>
    obtain ⟨L, hL, hb⟩ := ih (J / 2) (by rw [pow_succ] at h; omega)
    refine ⟨L ++ [decide (J % 2 = 1)], by simp [hL], ?_⟩
    rw [bv_snoc, hb]
    by_cases hj : J % 2 = 1 <;> simp [hj] <;> omega

/-! the rank is monotone -/

lemma mono_inv (gs : List Gate)
    (hg : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)
    (x y : List Bool) (hl : x.length = y.length) (hxy : ∀ i, x.getD i false ≤ y.getD i false) :
    ((F1 gs x).2 = (F1 gs y).2 ∧ ∀ i, (F1 gs x).1.getD i false ≤ (F1 gs y).1.getD i false) ∨
      bv (F1 gs y).2 < bv (F1 gs x).2 := by
  induction gs using List.reverseRecOn with
  | nil => left; exact ⟨rfl, hxy⟩
  | append_singleton gs g ih =>
    have hg' : ∀ g' ∈ gs, g'.op = GateOp.and ∨ g'.op = GateOp.or ∨ g'.op = GateOp.not :=
      fun g' h => hg g' (by simp [h])
    have hgg := hg g (by simp)
    rw [F1_snoc, F1_snoc]
    have hlen : (F1 gs x).1.length = (F1 gs y).1.length := by
      rw [F1_fst, F1_fst, length_run, length_run, hl]
    rcases ih hg' with ⟨heq, hle⟩ | hlt
    · by_cases hn : isNot g = true
      · have hu : inpV g (F1 gs x).1 ≤ inpV g (F1 gs y).1 := inpV_mono g _ _ hle
        simp only [s1, hn, if_true]
        rw [stepW_not _ _ hn, stepW_not _ _ hn]
        cases hux : inpV g (F1 gs x).1 <;> cases huy : inpV g (F1 gs y).1
        · left; exact ⟨by rw [heq], LeW_snoc _ _ hlen hle _ _ le_rfl⟩
        · right; rw [heq, bv_snoc, bv_snoc]; simp
        · rw [hux, huy] at hu; exact absurd hu (by decide)
        · left; exact ⟨by rw [heq], LeW_snoc _ _ hlen hle _ _ le_rfl⟩
      · have hn' : isNot g = false := by simpa using hn
        have hop : g.op = GateOp.and ∨ g.op = GateOp.or := by
          rcases hgg with h | h | h
          · left; exact h
          · right; exact h
          · exact absurd ((isNot_iff g).mpr h) hn
        simp only [s1, hn', Bool.false_eq_true, if_false]
        left; refine ⟨heq, ?_⟩
        unfold stepW
        exact LeW_snoc _ _ hlen hle _ _ (eval_mono g hop _ _ hle)
    · right; simp only [s1]
      split_ifs
      · exact bv_step _ _ hlt _ _
      · exact hlt

/-! simulation with the NOT gates frozen to a pattern -/

structure S2 where
  W : List Bool
  V : List Bool
  b : List Bool
  c : List Bool
  G : Bool
  F : Bool

def s2 (β : ℕ → Bool) (s : S2) (g : Gate) : S2 :=
  if isNot g then
    ⟨stepW s.W g, s.V ++ [β s.c.length], s.b ++ [!(inpV g s.W)], s.c ++ [β s.c.length],
      if β s.c.length then s.G else (s.G && inpV g s.V),
      if β s.c.length then (s.F || (s.G && inpV g s.V)) else s.F⟩
  else ⟨stepW s.W g, stepW s.V g, s.b, s.c, s.G, s.F⟩

def F2 (β : ℕ → Bool) (gs : List Gate) (x : List Bool) : S2 := gs.foldl (s2 β) ⟨x, x, [], [], true, false⟩

lemma F2_snoc (β : ℕ → Bool) (gs : List Gate) (g : Gate) (x : List Bool) :
    F2 β (gs ++ [g]) x = s2 β (F2 β gs x) g := by
  simp [F2, List.foldl_append]

lemma F2_W (β : ℕ → Bool) (gs : List Gate) (x : List Bool) : (F2 β gs x).W = run gs x := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [F2_snoc, run_append]
    have : (s2 β (F2 β gs x) g).W = stepW (F2 β gs x).W g := by unfold s2; split_ifs <;> rfl
    rw [this, ih]; rfl

lemma F2_b (β : ℕ → Bool) (gs : List Gate) (x : List Bool) : (F2 β gs x).b = (F1 gs x).2 := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [F2_snoc, F1_snoc]
    have hW : (F2 β gs x).W = (F1 gs x).1 := by rw [F2_W, F1_fst]
    unfold s2 s1; split_ifs <;> simp [ih, hW]

lemma F2_Vlen (β : ℕ → Bool) (gs : List Gate) (x : List Bool) : (F2 β gs x).V.length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [F2_snoc]; unfold s2; split_ifs <;> simp [stepW, ih] <;> omega

lemma F2_V_snoc (β : ℕ → Bool) (gs : List Gate) (g : Gate) (x : List Bool) :
    ∃ a, (F2 β (gs ++ [g]) x).V = (F2 β gs x).V ++ [a] := by
  rw [F2_snoc]; unfold s2; split_ifs <;> simp [stepW]

lemma F2_c (β : ℕ → Bool) (gs : List Gate) (x : List Bool) :
    (F2 β gs x).c = (List.range (gs.filter isNot).length).map β := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [F2_snoc, List.filter_append]
    have hl : (F2 β gs x).c.length = (gs.filter isNot).length := by rw [ih]; simp
    unfold s2
    cases h : isNot g
    · simp [ih, List.filter_cons, h]
    · simp [ih, List.filter_cons, h, List.range_succ]

def InvB (s : S2) : Prop :=
  (s.b = s.c ∧ s.V = s.W ∧ s.G = true ∧ s.F = false) ∨
  (bv s.b < bv s.c ∧ s.F = true) ∨
  (bv s.c < bv s.b ∧ s.G = false ∧ s.F = false)

lemma invB (β : ℕ → Bool) (gs : List Gate) (x : List Bool) : InvB (F2 β gs x) := by
  induction gs using List.reverseRecOn with
  | nil => left; exact ⟨rfl, rfl, rfl, rfl⟩
  | append_singleton gs g ih =>
    rw [F2_snoc]
    unfold s2
    by_cases hn : isNot g = true
    · rw [if_pos hn]
      rcases ih with ⟨hb, hV, hG, hF⟩ | ⟨hlt, hF⟩ | ⟨hgt, hG, hF⟩
      · rw [stepW_not _ _ hn]
        rw [hV]
        cases hc : β (F2 β gs x).c.length <;> cases hu : inpV g (F2 β gs x).W
        · -- β=0, u=0: true bit 1 > 0
          right; right
          refine ⟨?_, ?_, ?_⟩
          · simp only; rw [hb, bv_snoc, bv_snoc]; simp
          · simp [hG]
          · simp [hF]
        · left; refine ⟨by simp [hb], by simp, by simp [hG], by simp [hF]⟩
        · left; refine ⟨by simp [hb], by simp, by simp [hG], by simp [hF]⟩
        · right; left
          refine ⟨?_, ?_⟩
          · simp only; rw [hb, bv_snoc, bv_snoc]; simp
          · simp [hG]
      · right; left
        refine ⟨bv_step _ _ hlt _ _, ?_⟩
        simp only; split <;> simp [hF]
      · right; right
        refine ⟨bv_step _ _ hgt _ _, ?_, ?_⟩
        · simp only; split <;> simp [hG]
        · simp only; split <;> simp [hG, hF]
    · rw [if_neg hn]
      rcases ih with ⟨hb, hV, hG, hF⟩ | ⟨hlt, hF⟩ | ⟨hgt, hG, hF⟩
      · left; exact ⟨hb, by simp only; rw [hV], hG, hF⟩
      · right; left; exact ⟨hlt, hF⟩
      · right; right; exact ⟨hgt, hG, hF⟩

/-! the frozen gate list -/

def sD (β : ℕ → Bool) (acc : List Gate × ℕ) (g : Gate) : List Gate × ℕ :=
  if isNot g then (acc.1 ++ [constG (β acc.2)], acc.2 + 1) else (acc.1 ++ [g], acc.2)

def Dg (β : ℕ → Bool) (gs : List Gate) : List Gate × ℕ := gs.foldl (sD β) ([], 0)

lemma Dg_snoc (β : ℕ → Bool) (gs : List Gate) (g : Gate) : Dg β (gs ++ [g]) = sD β (Dg β gs) g := by
  simp [Dg, List.foldl_append]

lemma Dg_spec (β : ℕ → Bool) (gs : List Gate) (x : List Bool) :
    (Dg β gs).2 = (F2 β gs x).c.length ∧ run (Dg β gs).1 x = (F2 β gs x).V ∧ (Dg β gs).1.length = gs.length := by
  induction gs using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | append_singleton gs g ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [Dg_snoc, F2_snoc]
    unfold sD s2
    by_cases hn : isNot g = true
    · rw [if_pos hn, if_pos hn]
      refine ⟨by simp [h1], ?_, by simp [h3]⟩
      rw [run_append, h2, h1]; exact stepW_const _ _
    · rw [if_neg hn, if_neg hn]
      refine ⟨h1, ?_, by simp [h3]⟩
      rw [run_append, h2]; rfl

lemma Dg_mono (β : ℕ → Bool) (gs : List Gate)
    (hg : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ (Dg β gs).1, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  induction gs using List.reverseRecOn with
  | nil => intro g hg; simp [Dg] at hg
  | append_singleton gs g ih =>
    have ih' := ih (fun g' h => hg g' (by simp [h]))
    rw [Dg_snoc]
    unfold sD
    intro g' hg'
    by_cases hn : isNot g = true
    · rw [if_pos hn] at hg'
      simp only [List.mem_append, List.mem_singleton] at hg'
      rcases hg' with h | h
      · exact ih' g' h
      · subst h; unfold constG; split <;> simp
    · rw [if_neg hn] at hg'
      simp only [List.mem_append, List.mem_singleton] at hg'
      rcases hg' with h | h
      · exact ih' g' h
      · subst h
        obtain ⟨hop, hl⟩ := hg g' (by simp)
        refine ⟨?_, hl⟩
        rcases hop with h | h | h
        · left; exact h
        · right; exact h
        · exact absurd ((isNot_iff g').mpr h) hn

/-! the chain of G / F wires -/

def andO (base : ℕ) (ch : List Gate) (o : Option ℕ) (u : ℕ) : List Gate × ℕ :=
  match o with
  | none => (ch, u)
  | some w => (ch ++ [⟨GateOp.and, [w, u]⟩], base + ch.length)

def orO (base : ℕ) (ch : List Gate) (o : Option ℕ) (u : ℕ) : List Gate × ℕ :=
  match o with
  | none => (ch, u)
  | some w => (ch ++ [⟨GateOp.or, [w, u]⟩], base + ch.length)

def uidx (n BIG p : ℕ) (g : Gate) : ℕ :=
  match g.inputs with
  | [] => BIG
  | i :: _ => if i < n + p then i else BIG

structure S3 where
  ch : List Gate
  k : ℕ
  p : ℕ
  go : Option ℕ
  fo : Option ℕ

def s3 (n base BIG : ℕ) (β : ℕ → Bool) (s : S3) (g : Gate) : S3 :=
  if isNot g then
    if β s.k then
      ⟨(orO base (andO base s.ch s.go (uidx n BIG s.p g)).1 s.fo (andO base s.ch s.go (uidx n BIG s.p g)).2).1,
        s.k + 1, s.p + 1, s.go,
        some (orO base (andO base s.ch s.go (uidx n BIG s.p g)).1 s.fo (andO base s.ch s.go (uidx n BIG s.p g)).2).2⟩
    else
      ⟨(andO base s.ch s.go (uidx n BIG s.p g)).1, s.k + 1, s.p + 1,
        some (andO base s.ch s.go (uidx n BIG s.p g)).2, s.fo⟩
  else ⟨s.ch, s.k, s.p + 1, s.go, s.fo⟩

def F3 (n base BIG : ℕ) (β : ℕ → Bool) (gs : List Gate) : S3 := gs.foldl (s3 n base BIG β) ⟨[], 0, 0, none, none⟩

lemma F3_snoc (n base BIG : ℕ) (β : ℕ → Bool) (gs : List Gate) (g : Gate) :
    F3 n base BIG β (gs ++ [g]) = s3 n base BIG β (F3 n base BIG β gs) g := by
  simp [F3, List.foldl_append]

def valO (Z : List Bool) (o : Option ℕ) (d : Bool) : Bool :=
  match o with
  | none => d
  | some w => Z.getD w false

def okI (base BIG len : ℕ) (o : Option ℕ) : Prop := ∀ w, o = some w → w < base + len ∨ BIG ≤ w

def MonoL (gs : List Gate) : Prop := ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2

lemma andO_shape (base : ℕ) (ch : List Gate) (o : Option ℕ) (u : ℕ) :
    ∃ e, (andO base ch o u).1 = ch ++ e ∧ e.length ≤ 1 ∧ MonoL e := by
  cases o with
  | none => exact ⟨[], by simp [andO], by simp, by simp [MonoL]⟩
  | some w => exact ⟨[⟨GateOp.and, [w, u]⟩], rfl, by simp, by simp [MonoL]⟩

lemma orO_shape (base : ℕ) (ch : List Gate) (o : Option ℕ) (u : ℕ) :
    ∃ e, (orO base ch o u).1 = ch ++ e ∧ e.length ≤ 1 ∧ MonoL e := by
  cases o with
  | none => exact ⟨[], by simp [orO], by simp, by simp [MonoL]⟩
  | some w => exact ⟨[⟨GateOp.or, [w, u]⟩], rfl, by simp, by simp [MonoL]⟩

lemma readStable (Vb : List Bool) (base BIG : ℕ) (hVb : Vb.length = base) (ch e : List Gate)
    (hlen : base + (ch ++ e).length ≤ BIG) (w : ℕ) (hw : w < base + ch.length ∨ BIG ≤ w) :
    (run (ch ++ e) Vb).getD w false = (run ch Vb).getD w false := by
  rcases hw with hw | hw
  · rw [run_append]; exact run_getD_lt _ _ _ (by rw [length_run]; omega)
  · rw [run_getD_ge _ _ _ (by rw [hVb]; omega), run_getD_ge _ _ _ (by simp at hlen; omega)]

lemma valO_stable (Vb : List Bool) (base BIG : ℕ) (hVb : Vb.length = base) (ch e : List Gate)
    (hlen : base + (ch ++ e).length ≤ BIG) (o : Option ℕ) (hok : okI base BIG ch.length o) (d : Bool) :
    valO (run (ch ++ e) Vb) o d = valO (run ch Vb) o d := by
  cases o with
  | none => rfl
  | some w => exact readStable Vb base BIG hVb ch e hlen w (hok w rfl)

lemma okI_mono (base BIG l l' : ℕ) (h : l ≤ l') (o : Option ℕ) (hok : okI base BIG l o) : okI base BIG l' o := by
  intro w hw; rcases hok w hw with h1 | h1
  · left; omega
  · right; exact h1

lemma andO_val (Vb : List Bool) (base BIG : ℕ) (hVb : Vb.length = base) (ch : List Gate) (o : Option ℕ) (u : ℕ)
    (hok : okI base BIG ch.length o) (hu : u < base + ch.length ∨ BIG ≤ u) :
    (run (andO base ch o u).1 Vb).getD (andO base ch o u).2 false = (valO (run ch Vb) o true && (run ch Vb).getD u false) ∧
    ((andO base ch o u).2 < base + (andO base ch o u).1.length ∨ BIG ≤ (andO base ch o u).2) := by
  cases o with
  | none => exact ⟨by simp [andO, valO], hu⟩
  | some w =>
    simp only [andO, valO]
    have hl : (run ch Vb).length = base + ch.length := by rw [length_run, hVb]
    refine ⟨?_, by left; simp⟩
    rw [run_snoc, ← hl, getD_snoc_eq]
    simp [GateOp.eval]

lemma orO_val (Vb : List Bool) (base BIG : ℕ) (hVb : Vb.length = base) (ch : List Gate) (o : Option ℕ) (u : ℕ)
    (hok : okI base BIG ch.length o) (hu : u < base + ch.length ∨ BIG ≤ u) :
    (run (orO base ch o u).1 Vb).getD (orO base ch o u).2 false = (valO (run ch Vb) o false || (run ch Vb).getD u false) ∧
    ((orO base ch o u).2 < base + (orO base ch o u).1.length ∨ BIG ≤ (orO base ch o u).2) := by
  cases o with
  | none => exact ⟨by simp [orO, valO], hu⟩
  | some w =>
    simp only [orO, valO]
    have hl : (run ch Vb).length = base + ch.length := by rw [length_run, hVb]
    refine ⟨?_, by left; simp⟩
    rw [run_snoc, ← hl, getD_snoc_eq]
    simp [GateOp.eval]

lemma uidx_spec (n BIG p : ℕ) (g : Gate) (Z Vp : List Bool) (hVp : Vp.length = n + p)
    (hZ : ∀ i < n + p, Z.getD i false = Vp.getD i false) (hBIG : Z.length ≤ BIG) :
    (uidx n BIG p g < n + p ∨ BIG ≤ uidx n BIG p g) ∧ Z.getD (uidx n BIG p g) false = inpV g Vp := by
  unfold uidx inpV
  cases g.inputs with
  | nil => exact ⟨by right; rfl, by simp; exact List.getD_eq_default _ _ hBIG⟩
  | cons i t =>
    simp only [List.map_cons, List.headD_cons]
    split_ifs with h
    · exact ⟨by left; exact h, hZ i h⟩
    · refine ⟨by right; rfl, ?_⟩
      rw [List.getD_eq_default _ _ hBIG, List.getD_eq_default _ _ (by omega)]

lemma F3_pk (n base BIG : ℕ) (β : ℕ → Bool) (gs : List Gate) :
    (F3 n base BIG β gs).p = gs.length ∧ (F3 n base BIG β gs).k = (gs.filter isNot).length := by
  induction gs using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl⟩
  | append_singleton gs g ih =>
    rw [F3_snoc, List.filter_append]; unfold s3
    cases h : isNot g
    · simp [ih, List.filter_cons, h]
    · simp only [if_true]; split <;> simp [ih, List.filter_cons, h]

lemma chain_inv (n base BIG m : ℕ) (β : ℕ → Bool) (x : List Bool) (hx : x.length = n) (Vb : List Bool)
    (hVb : Vb.length = base) (hbase : n + m ≤ base) (hBIG : base + 2 * m + 2 ≤ BIG) :
    ∀ gs : List Gate, gs.length ≤ m → (∀ i < n + gs.length, Vb.getD i false = (F2 β gs x).V.getD i false) →
      valO (run (F3 n base BIG β gs).ch Vb) (F3 n base BIG β gs).go true = (F2 β gs x).G ∧
      valO (run (F3 n base BIG β gs).ch Vb) (F3 n base BIG β gs).fo false = (F2 β gs x).F ∧
      okI base BIG (F3 n base BIG β gs).ch.length (F3 n base BIG β gs).go ∧
      okI base BIG (F3 n base BIG β gs).ch.length (F3 n base BIG β gs).fo ∧
      (F3 n base BIG β gs).ch.length ≤ 2 * (F3 n base BIG β gs).k ∧
      MonoL (F3 n base BIG β gs).ch := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ _
    refine ⟨rfl, rfl, ?_, ?_, by simp [F3], by simp [F3, MonoL]⟩ <;> intro w hw <;> simp [F3] at hw
  | append_singleton gs g ih =>
    intro hm hag
    have hm' : gs.length ≤ m := by simp at hm; omega
    obtain ⟨a, ha⟩ := F2_V_snoc β gs g x
    have hVl := F2_Vlen β gs x
    have hag' : ∀ i < n + gs.length, Vb.getD i false = (F2 β gs x).V.getD i false := by
      intro i hi
      rw [hag i (by simp; omega), ha, getD_snoc_lt _ _ _ (by omega)]
    obtain ⟨iG, iF, okG, okF, hlen, hmono⟩ := ih hm' hag'
    obtain ⟨hp, hk⟩ := F3_pk n base BIG β gs
    have hkle : (gs.filter isNot).length ≤ gs.length := List.length_filter_le _ _
    rw [F3_snoc, F2_snoc]
    set s := F3 n base BIG β gs with hs
    set S := F2 β gs x with hS
    have hZlen : (run s.ch Vb).length = base + s.ch.length := by rw [length_run, hVb]
    have hU := uidx_spec n BIG s.p g (run s.ch Vb) S.V (by rw [hVl, hp, hx])
      (fun i hi => by rw [run_getD_lt _ _ _ (by omega)]; exact hag' i (by rw [hp] at hi; exact hi))
      (by rw [hZlen]; omega)
    set u := uidx n BIG s.p g with hu
    have hu' : u < base + s.ch.length ∨ BIG ≤ u := by
      rcases hU.1 with h | h
      · left; rw [hp] at h; omega
      · right; exact h
    unfold s3 s2
    by_cases hn : isNot g = true
    · rw [if_pos hn, if_pos hn]
      have hck : S.c.length = s.k := by rw [F2_c, hk]; simp
      rw [hck]
      obtain ⟨e1, he1, hl1, hm1⟩ := andO_shape base s.ch s.go u
      obtain ⟨A1, A2⟩ := andO_val Vb base BIG hVb s.ch s.go u okG hu'
      cases hb : β s.k
      · -- G := G && u
        simp only [Bool.false_eq_true, if_false]
        have hl' : base + (andO base s.ch s.go u).1.length ≤ BIG := by rw [he1]; simp; omega
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [valO]; rw [A1, iG, hU.2]
        · rw [he1, valO_stable Vb base BIG hVb s.ch e1 (by rw [← he1]; exact hl') s.fo okF, iF]
        · intro w hw; simp at hw; subst hw; exact A2
        · rw [he1]; exact okI_mono _ _ _ _ (by simp) _ okF
        · rw [he1]; simp; omega
        · rw [he1]; intro g' hg'; simp at hg'; rcases hg' with h | h
          · exact hmono g' h
          · exact hm1 g' h
      · -- F := F || (G && u)
        simp only [if_true]
        set r1 := andO base s.ch s.go u with hr1
        obtain ⟨e2, he2, hl2, hm2⟩ := orO_shape base r1.1 s.fo r1.2
        have okF1 : okI base BIG r1.1.length s.fo := by rw [he1]; exact okI_mono _ _ _ _ (by simp) _ okF
        obtain ⟨B1, B2⟩ := orO_val Vb base BIG hVb r1.1 s.fo r1.2 okF1 A2
        have hl2' : base + (orO base r1.1 s.fo r1.2).1.length ≤ BIG := by rw [he2, he1]; simp; omega
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [he2, he1, List.append_assoc]
          rw [valO_stable Vb base BIG hVb s.ch (e1 ++ e2) (by rw [← List.append_assoc, ← he1, ← he2]; exact hl2') s.go okG, iG]
        · simp only [valO]; rw [B1, A1]
          rw [he1, valO_stable Vb base BIG hVb s.ch e1 (by rw [← he1]; rw [he2] at hl2'; simp at hl2'; omega) s.fo okF, iF, iG, hU.2]
        · rw [he2, he1]; exact okI_mono _ _ _ _ (by simp) _ okG
        · intro w hw; simp at hw; subst hw; exact B2
        · rw [he2, he1]; simp; omega
        · rw [he2, he1]; intro g' hg'; simp only [List.mem_append] at hg'; rcases hg' with (h | h) | h
          · exact hmono g' h
          · exact hm1 g' h
          · exact hm2 g' h
    · rw [if_neg hn, if_neg hn]
      exact ⟨iG, iF, okG, okF, hlen, hmono⟩

/-! the output gates and the assembly -/

def finish (base : ℕ) (s : S3) (out : ℕ) : List Gate × ℕ :=
  orO base (andO base s.ch s.go out).1 s.fo (andO base s.ch s.go out).2

lemma finish_spec (Vb : List Bool) (base BIG : ℕ) (hVb : Vb.length = base) (s : S3)
    (okG : okI base BIG s.ch.length s.go) (okF : okI base BIG s.ch.length s.fo) (hmono : MonoL s.ch)
    (out : ℕ) (hout : out < base ∨ BIG ≤ out) (hl : base + s.ch.length + 2 ≤ BIG) :
    (run (finish base s out).1 Vb).getD (finish base s out).2 false =
      ((valO (run s.ch Vb) s.go true && Vb.getD out false) || valO (run s.ch Vb) s.fo false) ∧
    (finish base s out).1.length ≤ s.ch.length + 2 ∧ MonoL (finish base s out).1 := by
  obtain ⟨e1, he1, hl1, hm1⟩ := andO_shape base s.ch s.go out
  have hu : out < base + s.ch.length ∨ BIG ≤ out := by
    rcases hout with h | h
    · left; omega
    · right; exact h
  obtain ⟨A1, A2⟩ := andO_val Vb base BIG hVb s.ch s.go out okG hu
  have okF1 : okI base BIG (andO base s.ch s.go out).1.length s.fo := by
    rw [he1]; exact okI_mono _ _ _ _ (by simp) _ okF
  obtain ⟨e2, he2, hl2, hm2⟩ := orO_shape base (andO base s.ch s.go out).1 s.fo (andO base s.ch s.go out).2
  obtain ⟨B1, B2⟩ := orO_val Vb base BIG hVb (andO base s.ch s.go out).1 s.fo (andO base s.ch s.go out).2 okF1 A2
  have hZout : (run s.ch Vb).getD out false = Vb.getD out false := by
    rcases hout with h | h
    · exact run_getD_lt _ _ _ (by omega)
    · rw [run_getD_ge _ _ _ (by rw [hVb]; omega), List.getD_eq_default _ _ (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · unfold finish
    rw [B1, A1, hZout, he1, valO_stable Vb base BIG hVb s.ch e1 (by simp; omega) s.fo okF, Bool.or_comm]
  · unfold finish; rw [he2, he1]; simp; omega
  · unfold finish; rw [he2, he1]; intro g hg
    simp only [List.mem_append] at hg
    rcases hg with (h | h) | h
    · exact hmono g h
    · exact hm1 g h
    · exact hm2 g h

lemma ofFn_le {n : ℕ} (x y : Fin n → Bool) (h : ∀ i, x i ≤ y i) :
    ∀ i, (List.ofFn x).getD i false ≤ (List.ofFn y).getD i false := by
  intro i
  by_cases hi : i < n
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi)]
    simpa using h ⟨i, hi⟩
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

lemma notcount (gs : List Gate) (hg : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) :
    (gs.filter isNot).length = (gs.filter (fun g => g.op.eval [true] = false)).length := by
  congr 1
  apply List.filter_congr
  intro g hg'
  rcases hg g hg' with h | h | h <;> simp [isNot, h, GateOp.eval]

lemma core (n T : ℕ) (C : Circuit) (hops : ∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2)
    (ht : (C.gates.filter isNot).length ≤ T) (j : ℕ) (hj : j < 2 ^ T) :
    ∃ M : Circuit, Monotone2 M ∧ M.size ≤ C.size + 2 * T + 2 ∧
      ∀ xs : List Bool, xs.length = n →
        (C.eval xs = true → j ≤ 2 ^ T - 1 - bv (F1 C.gates xs).2 → M.eval xs = true) ∧
        (C.eval xs = false → 2 ^ T - 1 - bv (F1 C.gates xs).2 ≤ j → M.eval xs = false) := by
  have hbvlt : ∀ xs, bv (F1 C.gates xs).2 < 2 ^ (C.gates.filter isNot).length := fun xs => by
    have := bv_lt (F1 C.gates xs).2; rwa [F1_len] at this
  have h2t : 2 ^ (C.gates.filter isNot).length ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) ht
  by_cases hJ : 2 ^ (C.gates.filter isNot).length ≤ 2 ^ T - 1 - j
  · refine ⟨⟨[constG true], n⟩, ?_, ?_, ?_⟩
    · intro g hg; simp at hg; subst hg; simp [constG]
    · simp [Circuit.size]
    · intro xs hxl
      refine ⟨fun _ _ => ?_, fun _ hr => ?_⟩
      · show (run [constG true] xs).getD n false = true
        rw [show run [constG true] xs = xs ++ [true] from stepW_const _ _, ← hxl, getD_snoc_eq]
      · exfalso
        have := hbvlt xs
        omega
  · push_neg at hJ
    obtain ⟨L, hL, hbL⟩ := bv_exists _ _ hJ
    set t := (C.gates.filter isNot).length with htdef
    set β : ℕ → Bool := fun k => L.getD k false with hβ
    set m := C.gates.length with hm
    set base := n + m with hbase
    set BIG := n + 3 * m + 3 with hBIG
    set D := (Dg β C.gates).1 with hD
    set s := F3 n base BIG β C.gates with hs
    set oi := if C.output < n + m then C.output else BIG with hoi
    have hDlen : D.length = m := (Dg_spec β C.gates []).2.2
    obtain ⟨hp, hk⟩ := F3_pk n base BIG β C.gates
    have hk' : s.k = t := hk
    have htm : t ≤ m := List.length_filter_le _ _
    have hoi' : oi < base ∨ BIG ≤ oi := by
      rw [hoi]; split_ifs with h
      · left; omega
      · right; rfl
    have CI : ∀ xs : List Bool, xs.length = n →
        valO (run s.ch (run D xs)) s.go true = (F2 β C.gates xs).G ∧
        valO (run s.ch (run D xs)) s.fo false = (F2 β C.gates xs).F ∧
        okI base BIG s.ch.length s.go ∧ okI base BIG s.ch.length s.fo ∧
        s.ch.length ≤ 2 * s.k ∧ MonoL s.ch := fun xs hxs =>
      chain_inv n base BIG m β xs hxs (run D xs) (by rw [length_run, hxs, hDlen]) le_rfl (by omega)
        C.gates le_rfl (fun i _ => by rw [(Dg_spec β C.gates xs).2.1])
    obtain ⟨_, _, okG0, okF0, hlen0, hmono0⟩ := CI (List.replicate n false) (by simp)
    have hl0 : base + s.ch.length + 2 ≤ BIG := by omega
    have FS := fun Vb (hVb : Vb.length = base) => finish_spec Vb base BIG hVb s okG0 okF0 hmono0 oi hoi' hl0
    obtain ⟨_, hfl, hfm⟩ := FS (List.replicate base false) (by simp)
    refine ⟨⟨D ++ (finish base s oi).1, (finish base s oi).2⟩, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_append] at hg
      have : (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
        rcases hg with h | h
        · exact Dg_mono β C.gates hops g h
        · exact hfm g h
      obtain ⟨h1, h2⟩ := this
      refine ⟨?_, h2⟩
      rcases h1 with h1 | h1 <;> simp [h1]
    · show (D ++ (finish base s oi).1).length ≤ C.gates.length + 2 * T + 2
      simp only [List.length_append, hDlen]
      omega
    · intro xs hxl
      obtain ⟨iG, iF, _, _, _, _⟩ := CI xs hxl
      have hVb : (run D xs).length = base := by rw [length_run, hxl, hDlen]
      obtain ⟨fv, _, _⟩ := FS (run D xs) hVb
      set S := F2 β C.gates xs with hS
      have hev : Circuit.eval ⟨D ++ (finish base s oi).1, (finish base s oi).2⟩ xs =
          ((S.G && (run D xs).getD oi false) || S.F) := by
        show (run (D ++ (finish base s oi).1) xs).getD (finish base s oi).2 false = _
        rw [run_append, fv, iG, iF]
      have hVS : run D xs = S.V := (Dg_spec β C.gates xs).2.1
      have hCe : C.eval xs = S.W.getD C.output false := by
        show (run C.gates xs).getD C.output false = _
        rw [F2_W]
      have hWl : S.W.length = n + m := by rw [F2_W, length_run, hxl]
      have hb : S.b = (F1 C.gates xs).2 := F2_b β C.gates xs
      have hc : S.c = L := by
        rw [hS, F2_c]
        apply List.ext_getElem
        · simp [hL, ← htdef]
        · intro i h1 h2
          simp [hβ, List.getD_eq_getElem _ _ h2, List.getElem?_eq_getElem h2]
      rw [hev, hCe]
      have hbx := hbvlt xs
      rw [← hb]
      rw [← hb] at hbx
      rcases invB β C.gates xs with ⟨hbc, hV, hG, hF⟩ | ⟨hlt, hF⟩ | ⟨hgt, hG, hF⟩
      · rw [← hS] at hbc hV hG hF
        rw [hG, hF, hVS, hV]
        have : S.W.getD oi false = S.W.getD C.output false := by
          rw [hoi]; split_ifs with h
          · rfl
          · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
        rw [this]; simp only [Bool.true_and, Bool.or_false]
        exact ⟨fun h _ => h, fun h _ => h⟩
      · rw [← hS] at hlt hF
        rw [hc, hbL] at hlt
        rw [hF]
        refine ⟨fun _ _ => by simp, fun _ hr => ?_⟩
        exfalso; omega
      · rw [← hS] at hgt hG hF
        rw [hc, hbL] at hgt
        rw [hG, hF]
        refine ⟨fun _ hr => ?_, fun _ _ => by simp⟩
        exfalso; omega

/-! embedding a circuit, with unused inputs sent to a wire that is never written -/

def embIdx (k m : ℕ) (ι : ℕ → ℕ) (j : ℕ) : ℕ := if j < k then ι j else m + (j - k)

def embGate (k m : ℕ) (ι : ℕ → ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (embIdx k m ι)⟩

def readIn (k : ℕ) (ι : ℕ → ℕ) (w : List Bool) : List Bool := (List.range k).map fun j => w.getD (ι j) false

lemma readIn_length (k : ℕ) (ι : ℕ → ℕ) (w : List Bool) : (readIn k ι w).length = k := by simp [readIn]

lemma readIn_getD (k : ℕ) (ι : ℕ → ℕ) (w : List Bool) (j : ℕ) (hj : j < k) :
    (readIn k ι w).getD j false = w.getD (ι j) false := by
  simp [readIn, List.getD_eq_getElem?_getD, hj]

lemma run_embB (k m BIG : ℕ) (ι : ℕ → ℕ) (w : List Bool) (hw : w.length = m)
    (hι : ∀ j < k, ι j < m ∨ BIG ≤ ι j) (gs : List Gate) (hB : m + gs.length ≤ BIG) :
    ∀ j, (run (gs.map (embGate k m ι)) w).getD (embIdx k m ι j) false = (run gs (readIn k ι w)).getD j false := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro j
    simp only [List.map_nil, run_nil, embIdx]
    split_ifs with hj
    · rw [readIn_getD _ _ _ _ hj]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by rw [readIn_length]; omega)]
  | append_singleton gs g ih =>
    have hB' : m + gs.length ≤ BIG := by simp at hB; omega
    have ih := ih hB'
    intro j
    rw [List.map_append, List.map_singleton, run_snoc, run_snoc]
    have L1 : (run (gs.map (embGate k m ι)) w).length = m + gs.length := by rw [length_run]; simp [hw]
    have L2 : (run gs (readIn k ι w)).length = k + gs.length := by rw [length_run, readIn_length]
    by_cases hj : j < k
    · have e : embIdx k m ι j = ι j := by simp [embIdx, hj]
      rcases hι j hj with hlt | hge
      · rw [e, getD_snoc_lt _ _ _ (by omega), getD_snoc_lt _ _ _ (by omega)]
        have := ih j; rw [e] at this; exact this
      · have hBl : m + (gs.length + 1) ≤ BIG := by simp at hB; omega
        rw [e, getD_snoc_gt _ _ _ (by omega), getD_snoc_lt _ _ _ (by omega)]
        have := ih j; rw [e, List.getD_eq_default _ _ (by omega)] at this; exact this
    · have e : embIdx k m ι j = m + (j - k) := by simp [embIdx, hj]
      rcases lt_trichotomy (j - k) gs.length with h | h | h
      · rw [e, getD_snoc_lt _ _ _ (by omega), getD_snoc_lt _ _ _ (by omega)]
        have := ih j; rw [e] at this; exact this
      · have e1 : m + (j - k) = (run (gs.map (embGate k m ι)) w).length := by rw [L1, h]
        have e2 : j = (run gs (readIn k ι w)).length := by rw [L2]; omega
        rw [e, e1, getD_snoc_eq]
        conv_rhs => rw [e2, getD_snoc_eq]
        simp only [embGate, List.map_map]
        congr 2
        funext i
        simp only [Function.comp]
        exact ih i
      · rw [e, getD_snoc_gt _ _ _ (by omega), getD_snoc_gt _ _ _ (by omega)]

lemma F1_emb (k m BIG : ℕ) (ι : ℕ → ℕ) (w : List Bool) (hw : w.length = m)
    (hι : ∀ j < k, ι j < m ∨ BIG ≤ ι j) (gs : List Gate) (hB : m + gs.length ≤ BIG) :
    (F1 (gs.map (embGate k m ι)) w).2 = (F1 gs (readIn k ι w)).2 := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    have hB' : m + gs.length ≤ BIG := by simp at hB; omega
    have ih := ih hB'
    rw [List.map_append, List.map_singleton, F1_snoc, F1_snoc]
    have hn : isNot (embGate k m ι g) = isNot g := rfl
    have hu : inpV (embGate k m ι g) (F1 (gs.map (embGate k m ι)) w).1 = inpV g (F1 gs (readIn k ι w)).1 := by
      rw [F1_fst, F1_fst]
      unfold inpV embGate
      simp only [List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      exact run_embB k m BIG ι w hw hι gs hB' i
    simp only [s1, hn, hu, ih]

/-! the substituted circuit -/

def Cp (nn k BIG : ℕ) (ι : ℕ → ℕ) (C : Circuit) : Circuit :=
  ⟨constG true :: C.gates.map (embGate nn (k + 1) ι), embIdx nn (k + 1) ι C.output⟩

lemma Cp_eval (nn k BIG : ℕ) (ι : ℕ → ℕ) (C : Circuit) (zs : List Bool) (hz : zs.length = k)
    (hι : ∀ j < nn, ι j < k + 1 ∨ BIG ≤ ι j) (hB : k + 1 + C.gates.length ≤ BIG) :
    (Cp nn k BIG ι C).eval zs = C.eval (readIn nn ι (zs ++ [true])) := by
  show (run (constG true :: C.gates.map (embGate nn (k + 1) ι)) zs).getD (embIdx nn (k + 1) ι C.output) false =
    (run C.gates (readIn nn ι (zs ++ [true]))).getD C.output false
  have : run (constG true :: C.gates.map (embGate nn (k + 1) ι)) zs = run (C.gates.map (embGate nn (k + 1) ι)) (zs ++ [true]) := by
    show (C.gates.map (embGate nn (k + 1) ι)).foldl stepW (stepW zs (constG true)) = _
    rw [stepW_const]; rfl
  rw [this]
  exact run_embB nn (k + 1) BIG ι (zs ++ [true]) (by simp [hz]) hι C.gates hB C.output

lemma Cp_F1 (nn k BIG : ℕ) (ι : ℕ → ℕ) (C : Circuit) (zs : List Bool) (hz : zs.length = k)
    (hι : ∀ j < nn, ι j < k + 1 ∨ BIG ≤ ι j) (hB : k + 1 + C.gates.length ≤ BIG) :
    (F1 (Cp nn k BIG ι C).gates zs).2 = (F1 C.gates (readIn nn ι (zs ++ [true]))).2 := by
  have : F1 (Cp nn k BIG ι C).gates zs = F1 (C.gates.map (embGate nn (k + 1) ι)) (zs ++ [true]) := by
    show (C.gates.map (embGate nn (k + 1) ι)).foldl s1 (s1 (zs, []) (constG true)) = _
    have : s1 (zs, []) (constG true) = (zs ++ [true], []) := by
      unfold s1; rw [stepW_const]; rfl
    rw [this]; rfl
  rw [this]
  exact F1_emb nn (k + 1) BIG ι (zs ++ [true]) (by simp [hz]) hι C.gates hB

lemma Cp_hops (nn k BIG : ℕ) (ι : ℕ → ℕ) (C : Circuit)
    (hops : ∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ (Cp nn k BIG ι C).gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [Cp, List.mem_cons, List.mem_map] at hg
  rcases hg with h | ⟨g0, hg0, rfl⟩
  · subst h; simp [constG]
  · obtain ⟨h1, h2⟩ := hops g0 hg0
    exact ⟨h1, by simp [embGate, h2]⟩

lemma Cp_nots (nn k BIG : ℕ) (ι : ℕ → ℕ) (C : Circuit) :
    ((Cp nn k BIG ι C).gates.filter isNot).length = (C.gates.filter isNot).length := by
  simp only [Cp]
  rw [List.filter_cons_of_neg (by simp [isNot, constG]), List.filter_map, List.length_map]
  rfl

/-! inputs built from one pattern per copy -/

def xf (k : ℕ) (B : ℕ → Fin k → Bool) (a : ℕ) : Bool :=
  if hk : 0 < k then B (a / k) ⟨a % k, Nat.mod_lt _ hk⟩ else false

def XL (m k : ℕ) (B : ℕ → Fin k → Bool) : List Bool := (List.range (m * k)).map (xf k B)

def upd {k : ℕ} (B : ℕ → Fin k → Bool) (i : ℕ) (z : Fin k → Bool) : ℕ → Fin k → Bool :=
  fun c => if c = i then z else B c

lemma XL_length (m k : ℕ) (B : ℕ → Fin k → Bool) : (XL m k B).length = m * k := by simp [XL]

lemma divmod (k c : ℕ) (j : Fin k) : (c * k + (j : ℕ)) / k = c ∧ (c * k + (j : ℕ)) % k = j := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt j.2, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]

lemma XL_getD (m k : ℕ) (B : ℕ → Fin k → Bool) (c : ℕ) (hc : c < m) (j : Fin k) :
    (XL m k B).getD (c * k + (j : ℕ)) false = B c j := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
  have hlt : c * k + (j : ℕ) < m * k := by
    have : (c + 1) * k ≤ m * k := Nat.mul_le_mul_right _ hc
    have := j.2
    nlinarith
  rw [List.getD_eq_getElem _ _ (by rw [XL_length]; exact hlt)]
  simp only [XL, List.getElem_map, List.getElem_range, xf, hk, dif_pos]
  obtain ⟨h1, h2⟩ := divmod k c j
  congr 1
  · exact Fin.ext h2

lemma ofFn_getD (L : List Bool) (N : ℕ) (h : L.length = N) :
    List.ofFn (fun a : Fin N => L.getD (a : ℕ) false) = L := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    simp [List.getElem?_eq_getElem h2]

lemma XL_mono (m k : ℕ) (B : ℕ → Fin k → Bool) (i : ℕ) (hB : B i = fun _ => false) (z : Fin k → Bool) :
    ∀ a, (XL m k B).getD a false ≤ (XL m k (upd B i z)).getD a false := by
  intro a
  by_cases ha : a < m * k
  · rw [List.getD_eq_getElem _ _ (by rw [XL_length]; exact ha), List.getD_eq_getElem _ _ (by rw [XL_length]; exact ha)]
    simp only [XL, List.getElem_map, List.getElem_range, xf, upd]
    split_ifs with h1 h2
    · rw [h2, hB]; exact Bool.false_le _
    · exact le_rfl
    · exact le_rfl
  · rw [List.getD_eq_default _ _ (by rw [XL_length]; omega)]; exact Bool.false_le _

def ιf (k i BIG : ℕ) (B : ℕ → Fin k → Bool) (a : ℕ) : ℕ :=
  if hk : 0 < k then (if a / k = i then a % k else if B (a / k) ⟨a % k, Nat.mod_lt _ hk⟩ then k else BIG) else BIG

lemma ιf_ok (k i BIG : ℕ) (B : ℕ → Fin k → Bool) : ∀ a, ιf k i BIG B a < k + 1 ∨ BIG ≤ ιf k i BIG B a := by
  intro a
  unfold ιf
  split_ifs with hk h1 h2
  · left; have := Nat.mod_lt a hk; omega
  · left; omega
  · right; rfl
  · right; rfl

lemma readIn_XL (m k i BIG : ℕ) (B : ℕ → Fin k → Bool) (z : Fin k → Bool) (hBIG : k + 1 ≤ BIG) :
    readIn (m * k) (ιf k i BIG B) (List.ofFn z ++ [true]) = XL m k (upd B i z) := by
  apply List.ext_getElem
  · simp [readIn, XL]
  · intro a h1 h2
    have ha : a < m * k := by simpa [readIn] using h1
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp at ha
      · exact h
    simp only [readIn, XL, List.getElem_map, List.getElem_range, xf, ιf, hk, dif_pos, upd]
    have hmk : a % k < k := Nat.mod_lt a hk
    by_cases h3 : a / k = i
    · simp only [h3, if_true]
      rw [List.getD_append _ _ _ _ (by simp; exact hmk), List.getD_eq_getElem _ _ (by simp; exact hmk)]
      simp
    · simp only [h3, if_false]
      by_cases h4 : B (a / k) ⟨a % k, hmk⟩ = true
      · simp only [h4, if_true]
        rw [List.getD_append_right _ _ _ _ (by simp)]
        simp
      · simp only [h4, Bool.false_eq_true, if_false]
        rw [List.getD_eq_default _ _ (by simp; omega)]
        all_goals simpa using h4

/-! ranks, greedy choice of backgrounds, assembly -/

def rk (C : Circuit) (T : ℕ) (L : List Bool) : ℕ := 2 ^ T - 1 - bv (F1 C.gates L).2

lemma rk_mono (C : Circuit) (T : ℕ)
    (hops' : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not)
    (L L' : List Bool) (hl : L.length = L'.length) (h : ∀ a, L.getD a false ≤ L'.getD a false) :
    rk C T L ≤ rk C T L' := by
  unfold rk
  rcases mono_inv C.gates hops' L L' hl h with ⟨he, _⟩ | hlt
  · rw [he]
  · omega

def Sw (C : Circuit) (T m k : ℕ) (w : (Fin k → Bool) → ℕ) (B : ℕ → Fin k → Bool) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun z : Fin k → Bool => rk C T (XL m k B) < rk C T (XL m k (upd B i z))).sum w

def Valid {k : ℕ} (g : (Fin k → Bool) → Bool) (i : ℕ) (B : ℕ → Fin k → Bool) : Prop :=
  (∀ c, i ≤ c → B c = fun _ => false) ∧ (∀ c, c < i → g (B c) = false)

lemma ceval (k m : ℕ) (g : (Fin k → Bool) → Bool) (C : Circuit)
    (hyp : ∀ x : Fin (m * k) → Bool,
      (C.eval (List.ofFn x) = true ↔
        ∃ i : Fin m, g (fun j : Fin k => (List.ofFn x).getD ((i : ℕ) * k + (j : ℕ)) false) = true))
    (B : ℕ → Fin k → Bool) :
    C.eval (XL m k B) = true ↔ ∃ c : Fin m, g (B c) = true := by
  have h := hyp (fun a => (XL m k B).getD (a : ℕ) false)
  rw [ofFn_getD _ _ (XL_length m k B)] at h
  rw [h]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have : (fun j : Fin k => (XL m k B).getD ((c : ℕ) * k + (j : ℕ)) false) = B c :=
      funext fun j => XL_getD m k B c c.2 j
    rwa [this] at hc
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have : (fun j : Fin k => (XL m k B).getD ((c : ℕ) * k + (j : ℕ)) false) = B c :=
      funext fun j => XL_getD m k B c c.2 j
    rwa [this]

lemma const_eval (k : ℕ) (z : Fin k → Bool) : Circuit.eval ⟨[constG true], k⟩ (List.ofFn z) = true := by
  show (run [constG true] (List.ofFn z)).getD k false = true
  rw [show run [constG true] (List.ofFn z) = List.ofFn z ++ [true] from stepW_const _ _]
  have := getD_snoc_eq (List.ofFn z) true
  simpa using this

theorem main : ∀ (k m T : ℕ) (g : (Fin k → Bool) → Bool) (w : (Fin k → Bool) → ℕ) (C : Circuit),
    1 ≤ m → g (fun _ => false) = false →
    (∀ z : Fin k → Bool, g z = true → w z = 0) →
    FanInTwo C →
    (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T →
    (∀ x : Fin (m * k) → Bool,
      (C.eval (List.ofFn x) = true ↔
        ∃ i : Fin m, g (fun j : Fin k => (List.ofFn x).getD ((i : ℕ) * k + (j : ℕ)) false) = true)) →
    ∃ M : Circuit,
      Monotone2 M ∧
      M.size ≤ C.size + 2 * T + 3 ∧
      (∀ z : Fin k → Bool, g z = true → M.eval (List.ofFn z) = true) ∧
      m * (Finset.univ.filter (fun z : Fin k → Bool => M.eval (List.ofFn z) = true)).sum w
        ≤ (2 ^ T - 1) * Finset.univ.sum w := by
  intro k m T g w C hm hg0 hgw hC hT hyp
  have hops : ∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 := by
    intro g hg; have := hC g hg; simpa using this
  have hops' : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not :=
    fun g hg => (hops g hg).1
  have ht : (C.gates.filter isNot).length ≤ T := by rw [notcount _ hops']; exact hT
  have h1T : 1 ≤ 2 ^ T := Nat.one_le_two_pow
  by_cases hmT : m ≤ 2 ^ T - 1
  · refine ⟨⟨[constG true], k⟩, ?_, ?_, fun z _ => const_eval k z, ?_⟩
    · intro g' hg'; simp at hg'; subst hg'; simp [constG]
    · simp [Circuit.size]
    · have hall : (Finset.univ.filter fun z : Fin k → Bool => Circuit.eval ⟨[constG true], k⟩ (List.ofFn z) = true)
          = Finset.univ := Finset.filter_true_of_mem (fun z _ => const_eval k z)
      rw [hall]
      exact Nat.mul_le_mul_right _ hmT
  · push_neg at hmT
    have hTm : 2 ^ T ≤ m := by omega
    have hrk : ∀ L, rk C T L ≤ 2 ^ T - 1 := fun L => Nat.sub_le _ _
    have greedy : ∀ i, i ≤ m →
        (∃ i' < i, ∃ B, Valid g i' B ∧ m * Sw C T m k w B i' ≤ (2 ^ T - 1) * Finset.univ.sum w) ∨
        (∃ B, Valid g i B ∧ i ≤ rk C T (XL m k B)) := by
      intro i
      induction i with
      | zero =>
        intro _
        right
        exact ⟨fun _ _ => false, ⟨fun _ _ => rfl, fun c hc => absurd hc (Nat.not_lt_zero _)⟩, Nat.zero_le _⟩
      | succ i ih =>
        intro hi
        rcases ih (by omega) with ⟨i', hi', B, hB, hS⟩ | ⟨B, hB, hr⟩
        · left; exact ⟨i', by omega, B, hB, hS⟩
        · by_cases hS : m * Sw C T m k w B i ≤ (2 ^ T - 1) * Finset.univ.sum w
          · left; exact ⟨i, by omega, B, hB, hS⟩
          · right
            push_neg at hS
            have hpos : Sw C T m k w B i ≠ 0 := by
              intro h0; rw [h0] at hS; simp at hS
            obtain ⟨z, hz, hwz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos
            rw [Finset.mem_filter] at hz
            have hgz : g z = false := by
              cases hh : g z
              · rfl
              · exact absurd (hgw z hh) hwz
            refine ⟨upd B i z, ⟨?_, ?_⟩, ?_⟩
            · intro c hc
              simp only [upd]
              rw [if_neg (by omega)]
              exact hB.1 c (by omega)
            · intro c hc
              simp only [upd]
              split_ifs with h
              · exact hgz
              · exact hB.2 c (by omega)
            · have := hz.2; omega
    rcases greedy (2 ^ T) hTm with ⟨i, hi, B, hB, hS⟩ | ⟨B, _, hr⟩
    swap
    · exfalso; have := hrk (XL m k B); omega
    have him : i < m := by omega
    set BIG := k + 1 + C.gates.length with hBIG
    set ι := ιf k i BIG B with hι
    set C' := Cp (m * k) k BIG ι C with hC'
    have hι' : ∀ j < m * k, ι j < k + 1 ∨ BIG ≤ ι j := fun j _ => ιf_ok k i BIG B j
    have hops'' := Cp_hops (m * k) k BIG ι C hops
    have ht' : (C'.gates.filter isNot).length ≤ T := by rw [hC', Cp_nots]; exact ht
    set j := rk C T (XL m k B) with hj
    obtain ⟨M, hM1, hM2, hM3⟩ := core k T C' hops'' ht' j (by have := hrk (XL m k B); omega)
    have key : ∀ z : Fin k → Bool, C'.eval (List.ofFn z) = g z ∧
        2 ^ T - 1 - bv (F1 C'.gates (List.ofFn z)).2 = rk C T (XL m k (upd B i z)) := by
      intro z
      have hz : (List.ofFn z).length = k := by simp
      have hR := readIn_XL m k i BIG B z (by omega)
      refine ⟨?_, ?_⟩
      · rw [hC', Cp_eval (m * k) k BIG ι C _ hz hι' le_rfl, hR]
        cases hgz : g z
        · cases hce : C.eval (XL m k (upd B i z))
          · rfl
          · exfalso
            obtain ⟨c, hc⟩ := (ceval k m g C hyp _).mp hce
            simp only [upd] at hc
            split_ifs at hc with h
            · rw [hgz] at hc; exact absurd hc (by decide)
            · rcases Nat.lt_or_gt_of_ne h with h' | h'
              · rw [hB.2 c h'] at hc; exact absurd hc (by decide)
              · rw [hB.1 c (by omega), hg0] at hc; exact absurd hc (by decide)
        · exact (ceval k m g C hyp _).mpr ⟨⟨i, him⟩, by simp [upd, hgz]⟩
      · unfold rk; rw [hC', Cp_F1 (m * k) k BIG ι C _ hz hι' le_rfl, hR]
    have hmono : ∀ z, j ≤ rk C T (XL m k (upd B i z)) := fun z =>
      rk_mono C T hops' _ _ (by simp [XL_length]) (XL_mono m k B i (hB.1 i le_rfl) z)
    have hsz : C'.size = C.size + 1 := by simp [hC', Cp, Circuit.size]
    refine ⟨M, hM1, by omega, ?_, ?_⟩
    · intro z hgz
      obtain ⟨k1, k2⟩ := key z
      exact (hM3 (List.ofFn z) (by simp)).1 (by rw [k1, hgz]) (by rw [k2]; exact hmono z)
    · calc m * (Finset.univ.filter (fun z : Fin k → Bool => M.eval (List.ofFn z) = true)).sum w
          ≤ m * Sw C T m k w B i := by
            apply Nat.mul_le_mul_left
            unfold Sw
            rw [Finset.sum_filter, Finset.sum_filter]
            apply Finset.sum_le_sum
            intro z _
            by_cases hMz : M.eval (List.ofFn z) = true
            · rw [if_pos hMz]
              obtain ⟨k1, k2⟩ := key z
              cases hgz : g z
              · have hnot : ¬ (rk C T (XL m k (upd B i z)) ≤ j) := by
                  intro hle
                  have := (hM3 (List.ofFn z) (by simp)).2 (by rw [k1, hgz]) (by rw [k2]; exact hle)
                  rw [hMz] at this; exact absurd this (by decide)
                rw [if_pos (by omega)]
              · rw [hgw z hgz]; exact Nat.zero_le _
            · rw [if_neg hMz]; exact Nat.zero_le _
        _ ≤ (2 ^ T - 1) * Finset.univ.sum w := hS

end PEqualNP.Outside.L_clb_469_aux

theorem PEqualNP.Outside.L_clb_469 :
    ∀ (k m T : ℕ) (g : (Fin k → Bool) → Bool) (w : (Fin k → Bool) → ℕ)
  (C : PEqualNP.CircuitLowerBounds.Circuit),
  1 ≤ m → g (fun _ => false) = false →
  (∀ z : Fin k → Bool, g z = true → w z = 0) →
  PEqualNP.MetaComplexity.FanInTwo C →
  (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ T →
  (∀ x : Fin (m * k) → Bool,
    (C.eval (List.ofFn x) = true ↔
      ∃ i : Fin m, g (fun j : Fin k => (List.ofFn x).getD ((i : ℕ) * k + (j : ℕ)) false) = true)) →
  ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 M ∧
    M.size ≤ C.size + 2 * T + 3 ∧
    (∀ z : Fin k → Bool, g z = true → M.eval (List.ofFn z) = true) ∧
    m * (Finset.univ.filter (fun z : Fin k → Bool => M.eval (List.ofFn z) = true)).sum w
      ≤ (2 ^ T - 1) * Finset.univ.sum w :=
  PEqualNP.Outside.L_clb_469_aux.main
