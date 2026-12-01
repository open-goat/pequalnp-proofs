import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_124105__k11

namespace PromisedTree

inductive Formula where
  | var (i : Nat)
  | both (a b : Formula)
  | either (a b : Formula)

def Formula.leaves : Formula → List Nat
  | .var i => [i]
  | .both a b | .either a b => a.leaves ++ b.leaves

def Formula.eval (t : Formula) (x : Nat → Bool) : Bool :=
  match t with
  | .var i => x i
  | .both a b => a.eval x && b.eval x
  | .either a b => a.eval x || b.eval x

theorem Formula.monotone (t : Formula) (x y : Nat → Bool)
    (h : ∀ i, x i = true → y i = true) (hx : t.eval x = true) : t.eval y = true := by
  induction t with
  | var i => exact h i hx
  | both a b ha hb =>
    simp only [Formula.eval, Bool.and_eq_true] at hx ⊢
    exact ⟨ha hx.1, hb hx.2⟩
  | either a b ha hb =>
    simp only [Formula.eval, Bool.or_eq_true] at hx ⊢
    exact hx.elim (fun h => Or.inl (ha h)) (fun h => Or.inr (hb h))

end PromisedTree

namespace PromisedSupport

open PEqualNP.CircuitLowerBounds

def AgreeOn (s : List Nat) (x y : List Bool) : Prop :=
  ∀ i ∈ s, x.getD i false = true → y.getD i false = true

def extend (x : List Bool) (g : Gate) : List Bool :=
  x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)]

private theorem getD_snoc (x : List Bool) (v : Bool) (i : Nat) :
    (x ++ [v]).getD i false = if i = x.length then v else x.getD i false := by
  induction x generalizing i with
  | nil => cases i <;> rfl
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i => simpa [List.getD, List.getElem?_cons_succ] using ih i

private theorem extend_length (x : List Bool) (g : Gate) :
    (extend x g).length = x.length + 1 := by simp [extend]

private theorem eval_mono (g : Gate) (hg : g.op = .and ∨ g.op = .or)
    (x y : List Bool) (h : AgreeOn g.inputs x y) :
    g.op.eval (g.inputs.map fun i => x.getD i false) = true →
    g.op.eval (g.inputs.map fun i => y.getD i false) = true := by
  rcases hg with hAnd | hOr
  · simp only [hAnd, GateOp.eval, List.all_eq_true, List.mem_map, id_eq]
    intro hx b hb
    obtain ⟨i, hi, rfl⟩ := hb
    exact h i hi (hx _ ⟨i, hi, rfl⟩)
  · simp only [hOr, GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
    rintro ⟨b, ⟨i, hi, rfl⟩, hb⟩
    exact ⟨_, ⟨i, hi, rfl⟩, h i hi hb⟩

def occurrences (n : Nat) : List Nat → Nat
  | [] => 0
  | i :: is => (if i = n then 1 else 0) + occurrences n is

private theorem drop_occurrences_length (n : Nat) (s : List Nat) :
    (s.filter (· != n)).length + occurrences n s = s.length := by
  induction s with
  | nil => rfl
  | cons i is ih =>
    by_cases h : i = n
    · subst i
      simp [List.filter, occurrences] <;> omega
    · have hb : (i != n) = true := bne_iff_ne.mpr h
      simp [List.filter, h, hb, occurrences] <;> omega

private theorem occurrences_eq_zero (n : Nat) (s : List Nat) :
    occurrences n s = 0 ↔ n ∉ s := by
  induction s with
  | nil => simp [occurrences]
  | cons i is ih =>
    by_cases h : i = n
    · simp [h, occurrences]
    · simp [h, Ne.symm h, occurrences, ih]

def previousDemand (n : Nat) (g : Gate) (s : List Nat) : List Nat :=
  if n ∈ s then g.inputs ++ s.filter (· != n) else s

private theorem before_length (n : Nat) (g : Gate) (s : List Nat) (hg : g.inputs.length ≤ 2) :
    (previousDemand n g s).length ≤ s.length + 1 := by
  have hcount := drop_occurrences_length n s
  by_cases hn : n ∈ s
  · have hpos : occurrences n s ≠ 0 := fun h => (occurrences_eq_zero n s).mp h hn
    simp only [previousDemand, if_pos hn, List.length_append]
    omega
  · simp [previousDemand, hn]

private theorem before_agree (n : Nat) (g : Gate) (s : List Nat) (x y : List Bool)
    (hx : x.length = n) (hy : y.length = n) (hop : g.op = .and ∨ g.op = .or)
    (h : AgreeOn (previousDemand n g s) x y) : AgreeOn s (extend x g) (extend y g) := by
  intro i hi
  simp only [extend, getD_snoc, hx, hy]
  by_cases he : i = n
  · subst i
    simp only [if_pos rfl]
    apply eval_mono g hop x y
    intro j hj
    exact h j (by simp [previousDemand, hi, hj])
  · simp only [if_neg he]
    apply h i
    by_cases hn : n ∈ s <;> simp [previousDemand, hn, hi, he]

private theorem list_support (gs : List Gate) (out n : Nat)
    (hgs : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) :
    ∃ s : List Nat, s.length ≤ gs.length + 1 ∧ ∀ x y : List Bool,
      x.length = n → y.length = n → AgreeOn s x y →
      (gs.foldl extend x).getD out false = true → (gs.foldl extend y).getD out false = true := by
  induction gs generalizing n with
  | nil =>
    exact ⟨[out], by simp, fun x y _ _ h => h out (by simp)⟩
  | cons g gs ih =>
    obtain ⟨hop, hlen⟩ := hgs g (by simp)
    obtain ⟨s, hs, hmono⟩ := ih (n + 1) (fun g' hg' => hgs g' (by simp [hg']))
    refine ⟨previousDemand n g s, ?_, ?_⟩
    · have h := before_length n g s hlen
      simp only [List.length_cons]
      omega
    · intro x y hx hy ha
      exact hmono (extend x g) (extend y g) (by simp [extend_length, hx])
        (by simp [extend_length, hy]) (before_agree n g s x y hx hy hop ha)

theorem support (C : Circuit) (n : Nat) (hC : PEqualNP.MetaComplexity.Monotone2 C) :
    ∃ s : List Nat, s.length ≤ C.size + 1 ∧ ∀ x y : List Bool,
      x.length = n → y.length = n → AgreeOn s x y → C.eval x = true → C.eval y = true := by
  apply list_support C.gates C.output n
  intro g hg
  obtain ⟨hop, hlen⟩ := hC g hg
  exact ⟨hop, hlen⟩

open PEqualNP.Outside.V_meta_124105__k11.PromisedTree

private theorem occurrences_append (n : Nat) (a b : List Nat) :
    occurrences n (a ++ b) = occurrences n a + occurrences n b := by
  induction a with
  | nil => simp [occurrences]
  | cons i is ih => simp [occurrences, ih, Nat.add_assoc]

private def plug (t : Formula) (n : Nat) (u : Formula) : Formula :=
  match t with
  | .var i => if i = n then u else .var i
  | .both a b => .both (plug a n u) (plug b n u)
  | .either a b => .either (plug a n u) (plug b n u)

private theorem plug_size (t : Formula) (n : Nat) (u : Formula) (hu : u.leaves.length = 2) :
    (plug t n u).leaves.length = t.leaves.length + occurrences n t.leaves := by
  induction t with
  | var i => by_cases h : i = n <;> simp [plug, Formula.leaves, h, occurrences, hu]
  | both a b ha hb | either a b ha hb =>
    simp only [plug, Formula.leaves, List.length_append, occurrences_append, ha, hb]
    omega

private theorem plug_eval (t : Formula) (n : Nat) (u : Formula) (f : Nat → Bool) :
    (plug t n u).eval f = t.eval (fun i => if i = n then u.eval f else f i) := by
  induction t with
  | var i => by_cases h : i = n <;> simp [plug, Formula.eval, h]
  | both a b ha hb | either a b ha hb => simp [plug, Formula.eval, ha, hb]

theorem formula_agree (t : Formula) (x y : List Bool) (h : AgreeOn t.leaves x y) :
    t.eval (fun i => x.getD i false) = true → t.eval (fun i => y.getD i false) = true := by
  induction t with
  | var i => exact h i (by simp [Formula.leaves])
  | both a b ha hb =>
    simp only [Formula.eval, Bool.and_eq_true]
    intro hxy
    exact ⟨ha (fun i hi => h i (by simp [Formula.leaves, hi])) hxy.1,
      hb (fun i hi => h i (by simp [Formula.leaves, hi])) hxy.2⟩
  | either a b ha hb =>
    simp only [Formula.eval, Bool.or_eq_true]
    intro hxy
    exact hxy.elim (fun h' => Or.inl (ha (fun i hi => h i (by simp [Formula.leaves, hi])) h'))
      (fun h' => Or.inr (hb (fun i hi => h i (by simp [Formula.leaves, hi])) h'))

private theorem binary_tree (g : Gate) (hg : g.op = .and ∨ g.op = .or)
    (hl : g.inputs.length = 2) : ∃ t : Formula, t.leaves.length = 2 ∧
      ∀ f : Nat → Bool, t.eval f = g.op.eval (g.inputs.map f) := by
  rcases g with ⟨op, ins⟩
  cases ins with
  | nil => simp at hl
  | cons i ins =>
    cases ins with
    | nil => simp at hl
    | cons j ins =>
      cases ins with
      | cons k ks => simp at hl
      | nil =>
        change op = .and ∨ op = .or at hg
        rcases hg with rfl | rfl
        · exact ⟨.both (.var i) (.var j), rfl, fun f => by simp [Formula.eval, GateOp.eval]⟩
        · exact ⟨.either (.var i) (.var j), rfl, fun f => by simp [Formula.eval, GateOp.eval]⟩

private theorem list_extremal (gs : List Gate) (out n : Nat)
    (hgs : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) :
    (∃ s : List Nat, s.length ≤ gs.length ∧ ∀ x y : List Bool,
      x.length = n → y.length = n → AgreeOn s x y →
      (gs.foldl extend x).getD out false = true → (gs.foldl extend y).getD out false = true) ∨
    (∃ t : Formula, t.leaves.length ≤ gs.length + 1 ∧ ∀ x : List Bool, x.length = n →
      (gs.foldl extend x).getD out false = t.eval (fun i => x.getD i false)) := by
  induction gs generalizing n with
  | nil => exact Or.inr ⟨.var out, by simp [Formula.leaves], fun _ _ => rfl⟩
  | cons g gs ih =>
    obtain ⟨hop, hlen⟩ := hgs g (by simp)
    rcases ih (n + 1) (fun g' hg' => hgs g' (by simp [hg'])) with ⟨s, hs, hmono⟩ | ⟨t, ht, he⟩
    · left
      refine ⟨previousDemand n g s, ?_, ?_⟩
      · have hb := before_length n g s hlen
        simp only [List.length_cons]; omega
      · intro x y hx hy ha
        exact hmono (extend x g) (extend y g) (by simp [extend_length, hx])
          (by simp [extend_length, hy]) (before_agree n g s x y hx hy hop ha)
    · by_cases hsmall : (previousDemand n g t.leaves).length ≤ (g :: gs).length
      · left
        refine ⟨previousDemand n g t.leaves, hsmall, ?_⟩
        intro x y hx hy ha
        change (gs.foldl extend (extend x g)).getD out false = true →
          (gs.foldl extend (extend y g)).getD out false = true
        rw [he (extend x g) (by simp [extend_length, hx]), he (extend y g) (by simp [extend_length, hy])]
        exact formula_agree t _ _ (before_agree n g t.leaves x y hx hy hop ha)
      · right
        have hn : n ∈ t.leaves := by
          apply Decidable.byContradiction
          intro hn
          exact hsmall (by simpa [previousDemand, hn] using ht)
        have hcount := drop_occurrences_length n t.leaves
        have hpos : occurrences n t.leaves ≠ 0 := fun h => (occurrences_eq_zero n t.leaves).mp h hn
        simp only [previousDemand, if_pos hn, List.length_append, List.length_cons] at hsmall
        have htwo : g.inputs.length = 2 := by omega
        have hone : occurrences n t.leaves = 1 := by omega
        obtain ⟨u, hu, hue⟩ := binary_tree g hop htwo
        refine ⟨plug t n u, ?_, ?_⟩
        · rw [plug_size t n u hu, hone, List.length_cons]
          omega
        · intro x hx
          change (gs.foldl extend (extend x g)).getD out false = _
          rw [he (extend x g) (by simp [extend_length, hx]), plug_eval]
          congr 1
          funext i
          simp only [extend, getD_snoc, hx, hue]

theorem extremal (C : Circuit) (n : Nat) (hC : PEqualNP.MetaComplexity.Monotone2 C) :
    (∃ s : List Nat, s.length ≤ C.size ∧ ∀ x y : List Bool,
      x.length = n → y.length = n → AgreeOn s x y → C.eval x = true → C.eval y = true) ∨
    (∃ t : Formula, t.leaves.length ≤ C.size + 1 ∧ ∀ x : List Bool, x.length = n →
      C.eval x = t.eval (fun i => x.getD i false)) := by
  apply list_extremal C.gates C.output n
  intro g hg
  obtain ⟨hop, hlen⟩ := hC g hg
  exact ⟨hop, hlen⟩

end PromisedSupport

namespace PromisedTree

private abbrev Four := Bool × Bool × Bool × Bool
private abbrev Eight := Four × Four

private def zip4 (op : Bool → Bool → Bool) : Four → Four → Four
  | (a, b, c, d), (e, f, g, h) => (op a e, op b f, op c g, op d h)

private def zip8 (op : Bool → Bool → Bool) (s t : Eight) : Eight :=
  (zip4 op s.1 t.1, zip4 op s.2 t.2)

private def mark (l : List Nat) : Four :=
  (decide (1 ∈ l), decide (4 ∈ l), decide (6 ∈ l), decide (8 ∈ l))

private def observe (t : Formula) : Eight :=
  ((t.eval (fun i => decide (i = 1)),
    t.eval (fun i => decide (i = 4)),
    t.eval (fun i => decide (i = 6)),
    t.eval (fun i => decide (i = 8))),
   (t.eval (fun i => decide (i = 1 ∨ i = 6)),
    t.eval (fun i => decide (i = 1 ∨ i = 8)),
    t.eval (fun i => decide (i = 4 ∨ i = 6)),
    t.eval (fun i => decide (i = 4 ∨ i = 8))))

private def patterns : Four → List Eight
  | (false, false, false, false) => [((false, false, false, false), (false, false, false, false))]
  | (true, false, false, false) => [((false, false, false, false), (false, false, false, false)),
      ((true, false, false, false), (true, true, false, false))]
  | (false, true, false, false) => [((false, false, false, false), (false, false, false, false)),
      ((false, true, false, false), (false, false, true, true))]
  | (true, true, false, false) => [((false, false, false, false), (false, false, false, false)),
      ((true, false, false, false), (true, true, false, false)),
      ((false, true, false, false), (false, false, true, true)),
      ((true, true, false, false), (true, true, true, true))]
  | (false, false, true, false) => [((false, false, false, false), (false, false, false, false)),
      ((false, false, true, false), (true, false, true, false))]
  | (true, false, true, false) => [((false, false, false, false), (false, false, false, false)),
      ((false, false, false, false), (true, false, false, false)),
      ((true, false, false, false), (true, true, false, false)),
      ((false, false, true, false), (true, false, true, false)),
      ((true, false, true, false), (true, true, true, false))]
  | (false, true, true, false) => [((false, false, false, false), (false, false, false, false)),
      ((false, false, false, false), (false, false, true, false)),
      ((false, false, true, false), (true, false, true, false)),
      ((false, true, false, false), (false, false, true, true)),
      ((false, true, true, false), (true, false, true, true))]
  | (true, true, true, false) => [((false, false, false, false), (false, false, false, false)),
      ((false, false, false, false), (true, false, false, false)),
      ((true, false, false, false), (true, true, false, false)),
      ((false, false, false, false), (false, false, true, false)),
      ((false, false, false, false), (true, false, true, false)),
      ((false, false, true, false), (true, false, true, false)),
      ((true, false, false, false), (true, true, true, false)),
      ((true, false, true, false), (true, true, true, false)),
      ((false, true, false, false), (false, false, true, true)),
      ((false, true, false, false), (true, false, true, true)),
      ((false, true, true, false), (true, false, true, true)),
      ((true, true, false, false), (true, true, true, true)),
      ((true, true, true, false), (true, true, true, true))]
  | (false, false, false, true) => [((false, false, false, false), (false, false, false, false)),
      ((false, false, false, true), (false, true, false, true))]
  | (true, false, false, true) => [((false, false, false, false), (false, false, false, false)),
      ((false, false, false, false), (false, true, false, false)),
      ((true, false, false, false), (true, true, false, false)),
      ((false, false, false, true), (false, true, false, true)),
      ((true, false, false, true), (true, true, false, true))]
  | (false, true, false, true) => [((false, false, false, false), (false, false, false, false)),
      ((false, false, false, false), (false, false, false, true)),
      ((false, false, false, true), (false, true, false, true)),
      ((false, true, false, false), (false, false, true, true)),
      ((false, true, false, true), (false, true, true, true))]
  | (true, true, false, true) => [((false, false, false, false), (false, false, false, false)),
      ((false, false, false, false), (false, true, false, false)),
      ((true, false, false, false), (true, true, false, false)),
      ((false, false, false, false), (false, false, false, true)),
      ((false, false, false, false), (false, true, false, true)),
      ((false, false, false, true), (false, true, false, true)),
      ((true, false, false, false), (true, true, false, true)),
      ((true, false, false, true), (true, true, false, true)),
      ((false, true, false, false), (false, false, true, true)),
      ((false, true, false, false), (false, true, true, true)),
      ((false, true, false, true), (false, true, true, true)),
      ((true, true, false, false), (true, true, true, true)),
      ((true, true, false, true), (true, true, true, true))]
  | (false, false, true, true) => [((false, false, false, false), (false, false, false, false)),
      ((false, false, true, false), (true, false, true, false)),
      ((false, false, false, true), (false, true, false, true)),
      ((false, false, true, true), (true, true, true, true))]
  | (true, false, true, true) => [((false, false, false, false), (false, false, false, false)),
      ((false, false, false, false), (true, false, false, false)),
      ((false, false, false, false), (false, true, false, false)),
      ((false, false, false, false), (true, true, false, false)),
      ((true, false, false, false), (true, true, false, false)),
      ((false, false, true, false), (true, false, true, false)),
      ((false, false, true, false), (true, true, true, false)),
      ((true, false, true, false), (true, true, true, false)),
      ((false, false, false, true), (false, true, false, true)),
      ((false, false, false, true), (true, true, false, true)),
      ((true, false, false, true), (true, true, false, true)),
      ((false, false, true, true), (true, true, true, true)),
      ((true, false, true, true), (true, true, true, true))]
  | (false, true, true, true) => [((false, false, false, false), (false, false, false, false)),
      ((false, false, false, false), (false, false, true, false)),
      ((false, false, true, false), (true, false, true, false)),
      ((false, false, false, false), (false, false, false, true)),
      ((false, false, false, true), (false, true, false, true)),
      ((false, false, false, false), (false, false, true, true)),
      ((false, true, false, false), (false, false, true, true)),
      ((false, false, true, false), (true, false, true, true)),
      ((false, true, true, false), (true, false, true, true)),
      ((false, false, false, true), (false, true, true, true)),
      ((false, true, false, true), (false, true, true, true)),
      ((false, false, true, true), (true, true, true, true)),
      ((false, true, true, true), (true, true, true, true))]
  | (true, true, true, true) => [((false, false, false, false), (false, false, false, false)),
      ((false, false, false, false), (true, false, false, false)),
      ((false, false, false, false), (false, true, false, false)),
      ((false, false, false, false), (true, true, false, false)),
      ((true, false, false, false), (true, true, false, false)),
      ((false, false, false, false), (false, false, true, false)),
      ((false, false, false, false), (true, false, true, false)),
      ((false, false, true, false), (true, false, true, false)),
      ((false, false, false, false), (false, true, true, false)),
      ((true, false, false, false), (true, true, true, false)),
      ((false, false, true, false), (true, true, true, false)),
      ((true, false, true, false), (true, true, true, false)),
      ((false, false, false, false), (false, false, false, true)),
      ((false, false, false, false), (true, false, false, true)),
      ((false, false, false, false), (false, true, false, true)),
      ((false, false, false, true), (false, true, false, true)),
      ((true, false, false, false), (true, true, false, true)),
      ((false, false, false, true), (true, true, false, true)),
      ((true, false, false, true), (true, true, false, true)),
      ((false, false, false, false), (false, false, true, true)),
      ((false, true, false, false), (false, false, true, true)),
      ((false, true, false, false), (true, false, true, true)),
      ((false, false, true, false), (true, false, true, true)),
      ((false, true, true, false), (true, false, true, true)),
      ((false, true, false, false), (false, true, true, true)),
      ((false, false, false, true), (false, true, true, true)),
      ((false, true, false, true), (false, true, true, true)),
      ((false, false, false, false), (true, true, true, true)),
      ((true, false, false, false), (true, true, true, true)),
      ((false, true, false, false), (true, true, true, true)),
      ((true, true, false, false), (true, true, true, true)),
      ((false, false, true, false), (true, true, true, true)),
      ((true, false, true, false), (true, true, true, true)),
      ((false, true, true, false), (true, true, true, true)),
      ((true, true, true, false), (true, true, true, true)),
      ((false, false, false, true), (true, true, true, true)),
      ((true, false, false, true), (true, true, true, true)),
      ((false, true, false, true), (true, true, true, true)),
      ((true, true, false, true), (true, true, true, true)),
      ((false, false, true, true), (true, true, true, true)),
      ((true, false, true, true), (true, true, true, true)),
      ((false, true, true, true), (true, true, true, true)),
      ((true, true, true, true), (true, true, true, true))]

private def masks : List Four :=
  [(false, false, false, false),
   (true, false, false, false),
   (false, true, false, false),
   (true, true, false, false),
   (false, false, true, false),
   (true, false, true, false),
   (false, true, true, false),
   (true, true, true, false),
   (false, false, false, true),
   (true, false, false, true),
   (false, true, false, true),
   (true, true, false, true),
   (false, false, true, true),
   (true, false, true, true),
   (false, true, true, true),
   (true, true, true, true)]

private theorem mask_mem (m : Four) : m ∈ masks := by
  rcases m with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem mark_append (l r : List Nat) :
    mark (l ++ r) = zip4 (· || ·) (mark l) (mark r) := by
  simp [mark, zip4, List.mem_append, Bool.decide_or]

private theorem mark_disjoint (l r : List Nat) (h : (l ++ r).Nodup) :
    zip4 (· && ·) (mark l) (mark r) = (false,false,false,false) := by
  have h' := List.nodup_append.mp h
  have hd (i : Nat) : (decide (i ∈ l) && decide (i ∈ r)) = false := by
    by_cases hl : i ∈ l
    · have hr : i ∉ r := fun hr => h'.2.2 i hl i hr rfl
      simp [hr]
    · simp [hl]
  simp [mark, zip4, hd]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem patterns_closed : ∀ m ∈ masks, ∀ n ∈ masks,
    zip4 (· && ·) m n = (false,false,false,false) →
    ∀ x ∈ patterns m, ∀ y ∈ patterns n,
      zip8 (· && ·) x y ∈ patterns (zip4 (· || ·) m n) ∧
      zip8 (· || ·) x y ∈ patterns (zip4 (· || ·) m n) := by
  have cert : masks.all (fun m => masks.all (fun n =>
      if zip4 (· && ·) m n = (false,false,false,false) then
        (patterns m).all (fun x => (patterns n).all (fun y =>
          ((patterns (zip4 (· || ·) m n)).contains (zip8 (· && ·) x y)) &&
            ((patterns (zip4 (· || ·) m n)).contains (zip8 (· || ·) x y))))
      else true)) = true := by decide
  intro m hm n hn h x hx y hy
  have hmn := List.all_eq_true.mp (List.all_eq_true.mp cert m hm) n hn
  simp only [if_pos h] at hmn
  have hv := List.all_eq_true.mp (List.all_eq_true.mp hmn x hx) y hy
  simpa only [Bool.and_eq_true, List.contains_iff_mem] using hv

private theorem var_ok (i : Nat) : observe (.var i) ∈ patterns (mark [i]) := by
  by_cases h1 : i = 1
  · subst i; decide
  by_cases h4 : i = 4
  · subst i; decide
  by_cases h6 : i = 6
  · subst i; decide
  by_cases h8 : i = 8
  · subst i; decide
  simp [mark, observe, Formula.eval, patterns, h1, h4, h6, h8,
    Ne.symm h1, Ne.symm h4, Ne.symm h6, Ne.symm h8]

private theorem observed (t : Formula) (h : t.leaves.Nodup) :
    observe t ∈ patterns (mark t.leaves) := by
  induction t with
  | var i => exact var_ok i
  | both a b ha hb =>
    change (a.leaves ++ b.leaves).Nodup at h
    have hs := List.nodup_append.mp h
    change zip8 (· && ·) (observe a) (observe b) ∈ patterns (mark (a.leaves ++ b.leaves))
    rw [mark_append]
    exact (patterns_closed _ (mask_mem _) _ (mask_mem _) (mark_disjoint _ _ h)
      _ (ha hs.1) _ (hb hs.2.1)).1
  | either a b ha hb =>
    change (a.leaves ++ b.leaves).Nodup at h
    have hs := List.nodup_append.mp h
    change zip8 (· || ·) (observe a) (observe b) ∈ patterns (mark (a.leaves ++ b.leaves))
    rw [mark_append]
    exact (patterns_closed _ (mask_mem _) _ (mask_mem _) (mark_disjoint _ _ h)
      _ (ha hs.1) _ (hb hs.2.1)).2

private theorem forbidden : ∀ m ∈ masks,
    ((false,false,false,false),(true,true,true,false)) ∉ patterns m := by
  have cert : masks.all (fun m => decide
      (((false,false,false,false),(true,true,true,false)) ∉ patterns m)) = true := by decide
  intro m hm
  exact of_decide_eq_true (List.all_eq_true.mp cert m hm)

theorem P4_impossible (t : Formula) (h : t.leaves.Nodup)
    (h0 : t.eval (fun i => decide (i = 1)) = false)
    (h1 : t.eval (fun i => decide (i = 4)) = false)
    (h2 : t.eval (fun i => decide (i = 6)) = false)
    (h3 : t.eval (fun i => decide (i = 8)) = false)
    (h4 : t.eval (fun i => decide (i = 1 ∨ i = 6)) = true)
    (h5 : t.eval (fun i => decide (i = 1 ∨ i = 8)) = true)
    (h6 : t.eval (fun i => decide (i = 4 ∨ i = 6)) = true)
    (h7 : t.eval (fun i => decide (i = 4 ∨ i = 8)) = false) : False := by
  apply forbidden _ (mask_mem (mark t.leaves))
  simpa only [observe, h0, h1, h2, h3, h4, h5, h6, h7] using observed t h

end PromisedTree

namespace PromisedTree

open PEqualNP.CircuitLowerBounds

private def witness124105 : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [6, 7]⟩,
    ⟨.or, [14, 10]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [0, 9]⟩,
    ⟨.and, [13, 8]⟩, ⟨.or, [13, 4]⟩, ⟨.and, [19, 16]⟩,
    ⟨.or, [17, 18]⟩, ⟨.or, [21, 20]⟩], 22⟩

set_option maxRecDepth 8192 in
theorem upper124105 :
    ∃ C : Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧ C.size ≤ 11 ∧
      PEqualNP.Represents.Represents
        (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 870284744 (6 * i.val + j.val)) C := by
  refine ⟨witness124105, ?_, ?_, by decide, ?_⟩
  · intro g hg
    simp [witness124105] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h <;>
      subst g <;> simp
  · intro j hj i hi
    have h : ∀ k : Fin 11, ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt witness124105 k.val).inputs, w < 12 + k.val := by decide
    exact h ⟨j, hj⟩ i hi
  · decide

end PromisedTree

namespace PromisedTable

open PEqualNP.CircuitLowerBounds
open PEqualNP.Represents
open PEqualNP.Outside.V_meta_124105__k11.PromisedSupport
open PEqualNP.Outside.V_meta_124105__k11.PromisedTree

def table (r c : Fin 6) : Bool := Nat.testBit 870284744 (6 * r.val + c.val)

def onPair (r c : Fin 6) (i : Nat) : Bool := decide (i = r.val ∨ i = 6 + c.val)

def forced : List Nat := [0,1,2,3,4,6,7,8,9,10,11]

private theorem beyond (x : List Bool) (i : Nat) (h : x.length ≤ i) : x.getD i false = false := by
  induction x generalizing i with
  | nil => rfl
  | cons a xs ih =>
    cases i with
    | zero => simp at h
    | succ i => exact ih i (by simpa using h)

private theorem input_length (r c : Fin 6) : (oneEach r c).length = 12 := by
  simp [oneEach]

private theorem input_pair (r c : Fin 6) (i : Nat) :
    (oneEach r c).getD i false = onPair r c i := by
  by_cases h : i < 12
  · have all : ∀ (u v : Fin 6) (j : Fin 12),
        (oneEach u v).getD j.val false = onPair u v j.val := by decide
    exact all r c ⟨i, h⟩
  · rw [beyond _ _ (by rw [input_length]; omega)]
    have hr := r.isLt
    have hc := c.isLt
    simp [onPair, show i ≠ r.val by omega, show i ≠ 6 + c.val by omega]

private def witnesses (k : Nat) : Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
  match k with
  | 0 => (0,3,1,3)
  | 1 => (1,0,0,0)
  | 2 => (2,0,0,0)
  | 3 => (3,0,0,0)
  | 4 => (4,0,0,0)
  | 6 => (1,0,1,3)
  | 7 => (1,1,1,3)
  | 8 => (1,2,1,3)
  | 9 => (0,3,0,0)
  | 10 => (1,4,1,3)
  | _ => (1,5,1,3)

private theorem certified (k : Nat) (hk : k ∈ forced) :
    let (a,b,c,d) := witnesses k
    table a b = true ∧ table c d = false ∧
      (a.val = k ∨ onPair c d a.val = true) ∧
      (6+b.val = k ∨ onPair c d (6+b.val) = true) := by
  have all : ∀ j : Fin 12, j.val ∈ forced →
      let (a,b,c,d) := witnesses j.val
      table a b = true ∧ table c d = false ∧
        (a.val = j.val ∨ onPair c d a.val = true) ∧
        (6+b.val = j.val ∨ onPair c d (6+b.val) = true) := by decide
  have h : k < 12 := by simp [forced] at hk; omega
  exact all ⟨k, h⟩ hk

private theorem must_use (C : Circuit) (s : List Nat) (hr : Represents table C)
    (hm : ∀ x y : List Bool, x.length = 12 → y.length = 12 → AgreeOn s x y →
      C.eval x = true → C.eval y = true) : ∀ k ∈ forced, k ∈ s := by
  intro k hk
  apply Classical.byContradiction
  intro hn
  have hc := certified k hk
  generalize hw : witnesses k = row at hc
  rcases row with ⟨a,b,c,d⟩
  obtain ⟨h1,h0,ha,hb⟩ := hc
  have hag : AgreeOn s (oneEach a b) (oneEach c d) := by
    intro j hjs hx
    rw [input_pair] at hx ⊢
    have hne : j ≠ k := fun he => hn (he ▸ hjs)
    rcases (of_decide_eq_true hx) with h | h
    · subst j; exact ha.resolve_left hne
    · subst j; exact hb.resolve_left hne
  have hv := hm _ _ (input_length a b) (input_length c d) hag ((hr a b).trans h1)
  rw [hr c d, h0] at hv
  contradiction

private theorem pull_member (a : Nat) (s : List Nat) (h : a ∈ s) :
    ∃ t, s.Perm (a :: t) := by
  induction s with
  | nil => simp at h
  | cons b s ih =>
    by_cases he : a = b
    · subst b; exact ⟨s, .refl _⟩
    · have h' : a ∈ s := (List.mem_cons.mp h).resolve_left he
      obtain ⟨t, ht⟩ := ih h'
      exact ⟨b :: t, (ht.cons b).trans (by apply List.Perm.swap)⟩

private theorem pull_all (a s : List Nat) (hn : a.Nodup) (hs : ∀ i ∈ a, i ∈ s) :
    ∃ t, s.Perm (a ++ t) := by
  induction a generalizing s with
  | nil => exact ⟨s, .refl _⟩
  | cons x a ih =>
    obtain ⟨hx, hna⟩ := List.nodup_cons.mp hn
    obtain ⟨u, hu⟩ := pull_member x s (hs x (by simp))
    have hsub : ∀ i ∈ a, i ∈ u := by
      intro i hi
      have hm := hu.mem_iff.mp (hs i (by simp [hi]))
      exact (List.mem_cons.mp hm).resolve_left (fun h => hx (h ▸ hi))
    obtain ⟨v,hv⟩ := ih u hna hsub
    exact ⟨v, hu.trans (hv.cons x)⟩

private theorem pair_eval (C : Circuit) (t : Formula) (hr : Represents table C)
    (he : ∀ x : List Bool, x.length = 12 → C.eval x = t.eval (fun i => x.getD i false))
    (r c : Fin 6) : t.eval (onPair r c) = table r c := by
  have hw : (fun i => (oneEach r c).getD i false) = onPair r c := funext (input_pair r c)
  have hv := he (oneEach r c) (input_length r c)
  rw [hw] at hv
  exact hv.symm.trans (hr r c)

private theorem singleton_false (t : Formula) (r c : Fin 6) (a : Nat)
    (ha : onPair r c a = true) (h0 : t.eval (onPair r c) = false) :
    t.eval (fun i => decide (i = a)) = false := by
  cases ht : t.eval (fun i => decide (i = a)) with
  | false => rfl
  | true =>
    have hp := t.monotone (fun i => decide (i = a)) (onPair r c) (by
      intro i hi
      have hh : i = a := of_decide_eq_true hi
      simpa [hh] using ha) ht
    rw [h0] at hp
    contradiction

private theorem no_short_support (C : Circuit) (hr : Represents table C) (s : List Nat)
    (hm : ∀ x y : List Bool, x.length = 12 → y.length = 12 → AgreeOn s x y →
      C.eval x = true → C.eval y = true) : ∃ t, s.Perm (forced ++ t) :=
  pull_all forced s (by decide) (must_use C s hr hm)

private theorem tree_unique (C : Circuit) (t : Formula) (hs : t.leaves.length ≤ 11)
    (hr : Represents table C)
    (he : ∀ x : List Bool, x.length = 12 → C.eval x = t.eval (fun i => x.getD i false)) :
    t.leaves.Nodup := by
  obtain ⟨u, hp⟩ := no_short_support C hr t.leaves (by
    intro x y hx hy ha
    rw [he x hx, he y hy]
    exact PEqualNP.Outside.V_meta_124105__k11.PromisedSupport.formula_agree t x y ha)
  have hl := hp.length_eq
  have hf : forced.length = 11 := rfl
  rw [List.length_append, hf] at hl
  have hu : u = [] := List.length_eq_zero_iff.mp (by omega)
  subst u
  simp only [List.append_nil] at hp
  exact hp.nodup_iff.mpr (by decide)

theorem lower124105 (C : Circuit) (hm : PEqualNP.MetaComplexity.Monotone2 C)
    (hr : Represents table C) : 11 ≤ C.size := by
  apply Classical.byContradiction
  intro hn
  rcases extremal C 12 hm with ⟨s,hs,h⟩ | ⟨t,ht,he⟩
  · obtain ⟨u,hu⟩ := no_short_support C hr s h
    have hl := hu.length_eq
    rw [List.length_append, show forced.length = 11 from rfl] at hl
    omega
  · have hu := tree_unique C t (by omega) hr he
    have p := pair_eval C t hr he
    apply P4_impossible t hu
    · exact singleton_false t 1 3 1 (by decide) ((p 1 3).trans (by decide))
    · exact singleton_false t 4 3 4 (by decide) ((p 4 3).trans (by decide))
    · exact singleton_false t 5 0 6 (by decide) ((p 5 0).trans (by decide))
    · exact singleton_false t 5 2 8 (by decide) ((p 5 2).trans (by decide))
    · exact (p 1 0).trans (by decide)
    · exact (p 1 2).trans (by decide)
    · exact (p 4 0).trans (by decide)
    · exact (p 4 2).trans (by decide)

end PromisedTable

end PEqualNP.Outside.V_meta_124105__k11

theorem PEqualNP.Outside.V_meta_124105__k11 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 870284744 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 870284744 (6 * i.val + j.val)) C →
  11 ≤ C.size)) := by
  exact ⟨PEqualNP.Outside.V_meta_124105__k11.PromisedTree.upper124105,
    fun C hm _ hr => PEqualNP.Outside.V_meta_124105__k11.PromisedTable.lower124105 C hm hr⟩
