import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_125953__k8
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool
def tbl (n : ℕ) (a : ℕ) : BFn n := fun x => a.testBit (PEqualNP.MetaComplexity.tableIndex x)
def pt (n : ℕ) (a : ℕ) : Fin n → Bool := fun i => a.testBit i.val

private lemma lLC {α : Type _} {a : α} {l : List α} : (a :: l).length = l.length + 1 := List.length_cons
private lemma lLA {α : Type _} {l1 l2 : List α} : (l1 ++ l2).length = l1.length + l2.length := List.length_append
private lemma fUN {α : Type _} [DecidableEq α] {β : α → Sort _} {f : ∀ a, β a} {a b : α} {v : β a} (h : b ≠ a) :
    Function.update f a v b = f b := Function.update_of_ne h v f
private lemma fUS {α : Type _} [DecidableEq α] {β : α → Sort _} {f : ∀ a, β a} {a : α} {v : β a} :
    Function.update f a v a = v := Function.update_self a v f
private lemma nAA (a b d : Nat) : a + b + d = a + (b + d) := Nat.add_assoc a b d
private lemma lMMp {α β γ : Type _} {g : β → γ} {f : α → β} {l : List α} :
    (l.map f).map g = l.map (g ∘ f) := List.map_map
private lemma lGD {α : Type _} (l : List α) (d : α) {i : Nat} (h : l.length ≤ i) :
    l.getD i d = d := List.getD_eq_default l d h

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def q3 (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

private lemma zd (gs gs' : List Gate) (w : List Bool) :
    q3 (gs ++ gs') w = q3 gs' (q3 gs w) := by
  simp [q3, List.foldl_append]

private lemma y1 (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, q3 gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [q3], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : q3 (g :: gs) w = q3 gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

private lemma qu (gs : List Gate) (w : List Bool) :
    (q3 gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := y1 gs w
  rw [ht]; simp [hl]

private def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

private lemma q8 {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [lGD _ _ (by simp; omega), lGD _ _ (by omega)]

private lemma z0 {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by simp

private lemma z2 {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by subst h; simp

private def yb {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

private lemma q71 {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

private lemma kf {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ yb L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ := q71 _ _ _

private def zb {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [yb L g]) L

private def qr (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

private def q207 {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

private lemma k6 {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), q207 x y L w w' →
      q207 x y (zb gs L) (q3 gs w) (q3 gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [yb L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [z0] at hj
      rw [h1, z0, h2, z0]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((kf L g i).2 ⟨a, ha, hi⟩))
    · rw [q8 _ _ _ _ hjl] at hj
      rw [q8 _ _ _ _ (by omega), q8 _ _ _ _ (by omega)]
      exact h3 j hj

private lemma j4 {n : ℕ} (x y : Fin n → Bool) :
    q207 x y (qr n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [qr], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [qr, hjn])
    simp [hjn, hx]
  · rw [lGD _ _ (by simp; omega), lGD _ _ (by simp; omega)]

private def vg (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

private lemma q107 (g : Gate) (F : ℕ → Bool) :
    (vg g).op.eval ((vg g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [vg]
  cases inputs <;> simp [GateOp.eval]

private def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

private lemma q45 (g : Gate) (h : Ok g) : NOk (vg g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [vg]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [vg]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [vg]

private lemma jd (gs : List Gate) : ∀ w : List Bool, q3 (gs.map vg) w = q3 gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : q3 ((g :: gs).map vg) w = q3 (gs.map vg)
        (w ++ [(vg g).op.eval ((vg g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : q3 (g :: gs) w = q3 gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, q107, ih]

private abbrev Stat := Sum Bool ℕ
private def ze (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false
private def qn (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m
private def wr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)
private def ko (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)
private def ji (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)
private def qg (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => ko m ins
  | GateOp.or => ji m ins
  | GateOp.not => wr m ins
  | _ => (none, Sum.inl false)

private lemma q151 (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (qg op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [qg] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [ko, Ok]
    subst g; simp
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [ji, Ok]
    subst g; simp
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp_all [wr, Ok]
    subst g; simp
  · simp at hg
  · simp at hg

private lemma jh (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (qg op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;> simp_all [qg, ko]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;> simp_all [qg, ji]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [qg, wr]

private lemma kn (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, qn w.length s) :
    qn (w.length + (qg op w.length ins).1.toList.length) (qg op w.length ins).2 ∧
    ze (q3 (qg op w.length ins).1.toList w) (qg op w.length ins).2 = op.eval (ins.map (ze w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [qg, ko, qn, ze, GateOp.eval]
    · cases a <;> simp_all [qg, ko, qn, ze, GateOp.eval, q3]
    · cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;> simp_all [qg, ko, qn, ze, GateOp.eval, q3]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [qg, ji, qn, ze, GateOp.eval]
    · cases a <;> simp_all [qg, ji, qn, ze, GateOp.eval, q3]
    · cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;> simp_all [qg, ji, qn, ze, GateOp.eval, q3]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [qg, wr, qn, ze, GateOp.eval]
    · cases a <;> simp_all [qg, wr, qn, ze, GateOp.eval, q3]

private def qa (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(qg g.op (n + acc.2.length) (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
   acc.2 ++ (qg g.op (n + acc.2.length) (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

private def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (qa n) acc

private lemma k4 (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (qa n acc g) := rfl

private lemma wy (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [k4, ih (qa n acc g) (by simp [qa]; omega)]
    exact q8 _ _ _ _ (by omega)

private lemma y2 {α : Type} (o : Option α) : o.toList.length ≤ 1 := by cases o <;> simp

private lemma q156 (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (qa n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact q151 _ _ _ g' (by simpa using h1)

private lemma q29 (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (qa n acc g)
    have h2 : (qa n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [qa, lLA]
      have := y2 (qg g.op (n + acc.2.length) (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [k4, lLC]; omega

private lemma zt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [k4, lLC]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (qg g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply jh
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (qa n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (qg g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := q29 n gs (qa n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (qa n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [qa]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [qa]
          rw [q8 _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (qa n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [qa, lLA]
        have := y2 (qg g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

private lemma km {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, qn m s → qn m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

private lemma jg (w t : List Bool) : ∀ s : Stat, qn w.length s → ze (w ++ t) s = ze w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

private def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    qn (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    ze (q3 acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

private lemma j7 (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (q3 gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (qa n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := q3 acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', qu, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := kn g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := qg g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (ze w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, lMMp]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : q3 (acc.2 ++ r.1.toList) y = q3 r.1.toList w' := by rw [zd]
    obtain ⟨t, ht, _⟩ := y1 r.1.toList w'
    refine ⟨by simp [qa, hl], ?_⟩
    intro i
    show qn (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      ze (q3 (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, lLA, ← nAA]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [z0, hl, z0]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [q8 _ _ _ _ hil, q8 _ _ _ _ (by omega)]
      refine ⟨km (by omega) _ (hi i).1, ?_⟩
      rw [ht, jg _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

private def qd (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

private lemma q159 (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (qd n b, []) := by
  refine ⟨by simp [qd], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [qd]
    rw [z2 _ _ _ _ l1, z2 _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [qd]
    rw [q8 _ _ _ _ (by omega), q8 _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, qn, ze, q3]
    · rw [lGD _ _ (by omega), lGD _ _ (by omega)]
      exact ⟨trivial, rfl⟩

private lemma q134 (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']; simp

private lemma jr (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (zb gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [yb L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [z0]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (kf L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [q8 _ _ _ _ hjl]; exact h j hj

private lemma q74 (m j : ℕ) (h : j < m) : (qr m).getD j ∅ = {⟨j, h⟩} := by simp [qr, h]

private lemma yi (n : ℕ) : ∀ j : ℕ, j ≠ n → Fin.last n ∉ (qr (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (qr (n + 1)).getD j ∅ = {⟨j, hlt⟩} := q74 (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [lGD _ _ (by simp [qr]; omega)]; simp

private lemma q115 (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s', s' + 1 ≤ s ∧ HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s' := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set gs := C.gates.map vg with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact q45 g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (q3 gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, jd, ← hev x]; rfl
  set acc := elim n gs (qd n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (q3 gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [q134]
    exact j7 n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (q159 n b y)
  have hval : ∀ y : Fin n → Bool,
      ze (q3 acc.2 (List.ofFn y)) (acc.1.getD C.output (Sum.inl false)) = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | inr j =>
    have hlen : acc.2.length + 1 ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := zt n n gs (qd n b, []) hnok (by simp [qd])
          ⟨b, z2 _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, wy n n _ gs _ (by simp [qd])] at hst
          have hb : (qd n b).getD n (Sum.inl false) = Sum.inl b := z2 _ _ _ _ (by simp)
          rw [show ((qd n b, ([] : List Gate))).1 = qd n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := jr n gs (qr (n + 1)) hread (yi n) C.output hout
        have hag := (k6 (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (j4 _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [fUN this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨acc.2.length, hlen, ⟨acc.2, j⟩, q156 n gs _ (by simp), le_refl _, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

private def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m
private def jt (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩
private def q174 (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (jt n m π), wmap n m π C.output⟩
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
private def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

private lemma q182 (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (jt n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (jt n m π g).op.eval ((jt n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [jt, lMMp]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split <;> omega
    rw [he, hw, z0, z0]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split <;> omega
    rw [lGD _ _ (by simp; omega), lGD _ _ (by simp; omega)]

private lemma q184 (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (jt n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih => intro W W' h; exact ih _ _ (q182 n m π W W' g h)

private lemma q183 (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [lGD _ _ (by simp), lGD _ _ (by simp; omega)]

lemma yn {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨q174 n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [jt] using (ok g0 hg0).2⟩
  · simpa [q174, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    exact (q184 n m π C.gates _ _ (q183 n m π x)).2.2 C.output

lemma elimSwap (n : ℕ) (f : BFn (n + 1)) (p : Fin (n + 1)) (b : Bool) (g : BFn n) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x p (!x p)) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, g y ≠ g y')
    (heq : ∀ y : Fin n → Bool, f (Fin.snoc y b ∘ ⇑(Equiv.swap p (Fin.last n))) = g y)
    (h : HasCircuitSize (n + 1) f s) :
    ∃ s', s' + 1 ≤ s ∧ HasCircuitSize n g s' := by
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap p (Fin.last n) with hσ
  have hg : HasCircuitSize (n + 1) (fun x => f (x ∘ σ)) s := yn (⇑σ) f s h
  have hss : ∀ x : Fin (n + 1) → Bool, (x ∘ σ) ∘ σ = x := by
    intro x; funext j; simp [hσ, Equiv.swap_apply_self]
  have hsl : σ.symm (Fin.last n) = p := by
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_right]
  have hdep' : ∃ x : Fin (n + 1) → Bool,
      (fun x => f (x ∘ σ)) (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ (fun x => f (x ∘ σ)) x := by
    obtain ⟨x0, hx0⟩ := hdep
    refine ⟨x0 ∘ σ, ?_⟩
    simp only
    rw [Function.update_comp_equiv, hsl, hss]
    have : (x0 ∘ ⇑σ) (Fin.last n) = x0 p := by simp [hσ, Equiv.swap_apply_right]
    rw [this]; exact hx0
  have hnc' : ∃ y y' : Fin n → Bool,
      (fun x => f (x ∘ σ)) (Fin.snoc y b) ≠ (fun x => f (x ∘ σ)) (Fin.snoc y' b) := by
    obtain ⟨y, y', hy⟩ := hnc
    refine ⟨y, y', ?_⟩
    simpa only [heq] using hy
  obtain ⟨s', hs, h'⟩ := q115 n (fun x => f (x ∘ σ)) b s hdep' hnc' hg
  have hfun : (fun y : Fin n → Bool => f (Fin.snoc y b ∘ σ)) = g := funext heq
  rw [hfun] at h'
  exact ⟨s', hs, h'⟩

def fn (x : Fin 6 → Bool) : Bool := (18375811297230170115 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [1, 2], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [3, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [0, 6], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [4, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [5, 9], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [3, 10], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [11, 12]] 13

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 fn 8 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def rows : List ℕ := [0,1,2,3,4,5,6,7]
def F : List (List ℕ) := enc2 3 4 (rowFun 3 (tbl 3 169)) rows

def c_Kw : List Nat := [
  0x118706a0000000000b100012d0691860d100000000000000018502b0d00cf12c00006807f0000000b001e06712b12a04204104d0001840000af0390000660ce0cd0ae00000000012900000012800000018300018207e1810cc04c0000000000ad0ac0651270640000001801261251240000000000000000ab17f1230aa12200000017e0cb0ca17d0c91210000001200c80a907d07c07b00017c17b0c70a807a06306200011f00017a00000000000017900017817700011e00000000017600000011d1751741730000a700000017217100000011c11b17004b0000000a60a50790c600000011a1190c507800000007700000016f06116e00004016d0c40000c30600a400000003804a00000f0a301c00011803707600016c04911703601803500900e00601200300100d011005,
  0x100001308a08900000000014114013f00013e00800013d00013c0e20e10880000000000000001a91a81a70000b71a60000000e01a513b0000000000001a40df00000000004f0b61a30001a213a1390000000000001380001a11a000006f00019f19e00019d00000013719c13600013519b19a00013406e13308704e0861990001980000000000000001970000000000000000000000000000000000000de06d1960000000000000001950000001940850dd0841930000000b51321920b40000000dc0830db0000000820000000000da0000d900019100000000019018f00000000018e00000008106c0d80000800000000000d713113000012f00018d18c00000000000000000018b0d618a12e0d51890000000000000d40001880b30000d30000000000000000d206b0b2000,
  0x11c40000000000000001500000001c31c20000000000f00000000000000000000000000000ef0001c10ee1c00000000000980000000001bf1be0000000000000970000ed14f1bd0001bc1bb00002d02c14e0000ec00014d1ba00014c00009600000000003a0530000000000000000000950000000eb1b90000000001b80ea0e90000521b70000000001b61b500000014b0e80001b41b31b20000000bc0510000000000000941b100000014a0bb0931b01af0920ba0e70910e609008f08e00014900000014800002100001a0000000000000190001ae1ad0001ac0000000000000000000430201ab00014700008d08c0b900014605000014500000000000000000001f1441430000000000000001420000b808b0000e50000000000000000000170e40e30000000000000001aa,
  0x10070000000461db0001da0000000001050000000000000000001d90000000000001d80000000000000001d700000000000015b0000000000000bf1041031020001010be0000000001000ff0fe0fd0fc0000000000000000001d61d50000710000000150fb15a0000000fa00000000000000000005d05c00004500000003e0321d400000005b00000000000000000005a03d00003100000003c03005900000000000a0f900001405809f00000002f0000001d300000000001000b1d20000000001d11590000000000f80000001d00571580001cf03b1571ce0001cd0f70560000000bd0001560000000701551541cc1cb1530000001521ca0550000001c91c81510001c704409e0000000f61c609d0f500009c0540000f409b1c50f300002e0000f200009a0990f1000000000,
  0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ff0000000000000000001160000000000000000000000001fe0000001fd00000016a1151fc1691680480001fb02a1fa1671140750000001661f91f81650000000a20740a10000001f70000290a01f600000000000000000000001d0731131f51f41f31f205f0000000340000000000000001f11f00001ef0000000000000000000000330281121111640251ee1ed1631ec16216116015f1eb0000000000000000241ea1e91e80001101e71e61e510f0000000000001e415e1e302302710e15d10d15c01b10c02210b1e20720161e10471e010a0261090c01df0000001081de1dd1dc00000010703f00c05e000000106004002,
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020320216b0000000000000000000000000000000000000000000000000000000000000000c20000000000000000000000000000000000000000000000000000000000000c1000000000000000000000201200000000000000000000000000000000000000000,
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
noncomputable def c_K : List Nat := unpack 12 c_Kw

def c_S0 : List Nat := [
  0x14071021c310b11902100604522402b4091031c515b11b01a4a80250281052460f41c715c11d10c4ca10904a1064030ff3ff0fd4010fe40d1000004ed1f000d11504011307431200906e00006900f1171f03bb0e01be20306b0141bd0b811d10c11b01a1190212660bd27310411f0bf50f10706d0f82690be40a0fc40510120208e0060454a802540710222402b0281054ca1094091032460f404a10640d1004010fe3ff0fd4030ff0004ed3c720400d11704111511311307431200906e00006900f3bb0e11c003511d10c1c715c11b01a1c515b1190211c310b2660bd11f0bf1c910850f10706d0f82690be1bd0b806b01427310440a0fc40510120208e0060454a802540710222402b0281054ca1094091032460f404a10640d1004010fe3ff0fd4030ff0004ed3c71be203,
  0x111307e31c07031403006e00006b05711704111504011f10027310626b0be06d0ff2690bd0003c60683131081aa1c402922e12d31c0702731060003c606f11b1071461c21f920c18831c0702731060003c606f1190fe1d940a0fe00027410410440a0fe0002731061d840a0fe0002701051d740a0fe00026f1031d640a0fe00026c10215a40a0fe00026b0be0be40a0fe0002690bd0bd40a0fe00026610110850f0fd0001c90bf0bf50f0fd00011f1001de50f0fd00006d0ff1da50f0fd00040a0fe1df4ed1f000050f0fd1dd4ed1f00001a50fc1dc4ed1f00000fb0f81db4ed1f000004b0f403031507e06e00011200d06b01306900f1171ef1151ee3bc13e3bb0871bc0351c108c1bf08b3c72041c910811f0bf50f10706d0f826b15a2690be2660bd40a0fc40510120208e,
  0x112a20006500031231431111915c00815b1e315915d1571e20b00020090ba0af0a20b300115d0030002044a80ac2ae15b0040090ba0051480030182af01b2ac0752ab11600708e0002012022040ad15a0050f50790f30620f71652ee0f20f11640fb0f80002440f819a1a004d13e0110d11710d511b0d311a0cf04a2d31bd2d00ec0260100251bb0002040280d622722802a37a10c0110cf04a0d30a40d10782d00ec2ce14d02601002514c0d502337b0843790b402905d0d700b0002022044ca22522702a17f1090271a00170f809f19b1a619d1a719f1a84ed1f01a50fc0001c411a4ca3a61a21070351c701c1c50721c31121bf08b1c108c1bd13e3bd01306a00006f0093131081c90bf50f0fd2690bd06d0ff0003c606811d0fe0421c61fa2500d511c00d11b1071190fe,
  0x10282042022af2311a60110d11fe0d310f0d700b0cf1150d51710004ca4a80af15b17e17b1960110d31e60d11e40d700b0004ca0d40ce17918803417d1e917b1e81791e718103e0004ca17e0d517111e0d40112db0f00d30a10d10730cf0a002a0100271c217d06c17b0831790b302503938219637f0dd37b0843790b43770db2090bb2b305f20c0e93600d92b606020e09436208115a00815902215702615d0032b80760020040090202ab0480ae0020b100e0ad01b0b30014a904520108e00509100709200022322e0280d62042022af23117f15a00400908f0030182ad0362ab0480ae0020050910b100e2ae15b0ad15a0b30014a904500709200020420220108e00400908f0030182ad0362ab0480ae0020050910b100e2ae15b0ad15a0b300100708e4a90212050ce203,
  0x117f1a72311a620e0943620812090bb15a0080020041590220090201570262b80762b305f2ab0480ae0020050910b100e0ad01b02902b0d700b18103e0b300115d0034a904500709220108e00022322422a22e4ca2042022af1970a50d40112ce02c0d30a10d10730cf0a002a01017d06c17b0831790b30250390271c337f0dd37b0843790b43770db38419702902b20108e0002232240d620420220820f23017f1a71f50d51710001184ca1c24a81a00f617e17901719f1ed19d1ec19b1621a50fc4ed1f00001a21a00f715a1790d20112db0f00d107302a0100270ed02503937e06c37708217c03417b1961791880cf1150d517117f15a0d700b18103e15a0081590220090202ab04820108e1570260ae0020b100e0ad01b0b300115d0034a904500709200022322a22e4ca,
  0x115b0090ba2af19720108e02902b0d700b4a904500709200022322422622a22e4ca20420203901002709502b0a02cd0770250390002230283761780cf1a601002709502b0a12cd11802503900022302837617c0d307301002709502b0732cd0c402503900022302837617a0d10ed0780d00112ce02c0cf0a002a01002714e0250390d310f37a0833770da17a0341790ed17d1150d517102902b0d700b18103e00022322422622a4ca4a80ad15617e19600815b1fd1591fc0ce18815d0030d51710004ca4a80ad15617e1790ed0a40d20112ce02c0d10730cf0a002a0100270ed17b0831790b302503937e06c37b0dc37913137708202902b00022322422a0d60d417d1150a40d20112ce02c0d107302a0100270ed02503937e06c37708217c0341791880cf11517b1960d5171,
  0x102b07317d11502902b00022322422622a0d60d40a10100271bf0250522d41742cd11800022322a02802a0d30a00100271bc0250522d016f2cd0c400022322602802a0d10780110d30a40d10780000d60d40ce2cf0920110cf04a0d10782d00962ce02c0d30a10002242260d60d417c02b0730110cf04a0d10782d00962ce02c0d30a102a07317d1150d51710d700b00022322422622a4ca17e0830100270eb0250522ce0c52cd0770ce06c02902b0002232244ca17e17c02a0730110d11e50d310f17a0341791880d700b18103e0d51710004ca17e17c02a0ce06c09602a0232d111b0002264ca20417f0d504502c02a0232cf0a50d40110cf1a60d30730d10ed17d06c17b0831790b337f0dd37b0843790b43770db17e1962090bb0020040051482b30a32ac07515710d0ac,
  0x11081170411150401bf08b1c108c1bd0873ba07350f0fd1c90bf11f10026610126c1020003c62021c222811a3130a403c06810831706831201d26c1020003c622822511b07808d35707f00400415a0080031471590221570262ad0360ae0020b100e0ad01b2ae02b20811c2020a52d40ee2ce02c00904720404502a0230d40a115d0030b30010070064a91e017e0830d700b4cb01a22b06a22702a22501d22203811a00d11915c11d0fe1170691150673101d231903131502f06a00006f00911304c31310806900f11f10026610126f10326b0be06d0ff2690bd0003c63ba0730a30ac0022b21b30b115d35d18e15800815b0801570d73581af0040040030900af0a20070060b300115d0030004a82050082092ae02b0100270eb0250522ce0c52cd0770ce0110d30a00d1078,
  0x106731903131502f06a00011d0fe11304c06f00911f10026f10326b0be06d0ff2690bd0003c620511a31206807800d1170691190ce11506731903131502f06a00011d0fe0690b306f00911304c3130a411b07822402c2290972cf0a52d20a61c314620308d20101920609320c1b735707f3550d600400415a0080030bb1590221570262b60602b305f2b00372ad0362ab0480ae0020b100e0ad01b2ae02b0070060b300115d00300904702a02317e1714cb0254a904611f10026f10326b0be06d0ff2690bd0003c60d52052090b401c1c603511c00d1c50e41190651170cd1150cc3c005931000a1bf08b1c108c1bd0873ba07350f0fd1c90bf11f10026c1022661010003c62001c222811a11206e0690b301c1c603511c00d1c50e406f02e1130ad3c005931000a119129068,
  0x109315710d2b00490ac0020af08c15b18f0b10c235d1b22b31b100400400304822a0ee2d511c2090b400700615d00300904702a02317e1714cb0252ab08b0b30014a904606d0ff26c10226f1030003c60d52050a50b306f02e1130ad31000a0681083120a51c313b3ba0732661010003c620522820011a0bb0b306807806f00911304c1c313b3ba0732690bd0003c620522820011a3120a500815902215702615d00300904702a02317e1714cb0254a90460000d515a0af08c0221580080ae00215b0801570d70b100e0ad01b3580e62ae0900b300115d00300904702a02317e1714cb0254a90460000d52050030480020b116b0af0480ad1160000b22ab08b0351c701c1c50721c31121bf08b1c108c1bd0873ba0731c90bf50f0fd0003c606e11d0a400d1170691190ce115,
  0x11714cb0254a90460fb0f811f10027310626f10326b0be06d0ff4ed1f00003c60d511a0680fe0050f50790f30620f10612ee09804600c0f90320fb0f804b0f44ed1f00002451a30480f604c0ed00c04709804d1652ef0a704b0f40002452001a00480f70dd09f1a31330f90273990864ed1f00004ca11a2001c42231a10db01719f11119d11019b1630f809f1a50fc4ed1f00004ca11a1c41a01a20ce10806900a31200931102e2661012690bd0003c606f0bb00d11706911506731903131502f11912a11304c06a00031310811d0a411f10026f10326b0be06d0ff0003c620311a06e0680b400006903c06b02f31706806f11431402a06d0ff26c10226b0be00002b22722811b0b300006903c06b03131706806f11431806a11a0bb2010192290973551302d20a6158008206,
  0x10a406f0bb27410427010506d0ff26b0be11f1000003c60d510d00815b19015918d35f1b435b1b015710d2b40c32b004915d0030004a800820620a0030ad0910490ac15b2b10932af0910004a82042060050fe0fe11b0ae06900a22214b2cd1192010ce2050a52ab08b0b300100904715d00300700602a02317e1714cb0254a90462661010003c60d53100db00815b0d615712f15906b3540193591ae00400400301800000615c0082aa2042010ce0050f51f80f31f719f04d19d0850f91680f116404c0ed0f70dd04905619b13a3981333a40b61a20ce1a10db22e14f2d917820d0d422214b11800d2cd1191170691c50e211506720108e31d0fa3190313bf03b31502f11304c2030b406a0003131082440073ba0732510421c602811d0a406f0bb02a0232260452050a517e,
  0x10040ac20611a0670d93610e915a0081570262b606015906b0ae0023590b90b100e2ae15b20d0d420507831d0fa31310806a00006900a31106520101806f0bb15d0032ab08b0b30011180ad27310606d0ff2661010003c64a80ac11a00304c00d11706911506731903131502f11304c06a00031310806900a3110a511d0a406f0bb11f10026f10326b0be06d0ff2661010003c611a1180ad00d1170cd1150cc1130ad11f10000011c11a1183110a508136309415a08c2b80760ae0020b100e2ae15b0ad0910020040050fe20f11e20b11d2db0f02d70ef23018b22c0b231e1d431a05b2070a60680002d309706b02f2280b331402a11a00d1190651170cd1150cc1130ad3100db2010ce2260452050a52ab08b00904702a02317e1714cb02515d0030b30010070064a904611d,
  0x10250521a20c02d81772d51732cd0c402905d0002230f80f13a43a04ca0d102c0583be01631415c2480431180ad39c06e11b01d22609622402c02a0a022b04e1a20c12d111a31000a31309e06800006b0133bc0122460532f007a1c602811d0a406f0bb02905d26b0be4ed1f02690bd06d0ff2661010003c62230f80f10493a04ca2ce0d30b300c0491540470982f61232ef07904b0f400024524c04c0f504c0221580080ae00215b0801570d70b100e3580e62ae09020404c0020040070060b300115d0030004a80040ac20c0080690d93610e915a0081570262b606015906b0ae0023590b90b100e2ae15b0b300115d0030004a80ac20c00320404c08e2050782000202030b431310800800406903c00304c3170d01180ad06f0bb0070062ab08b0b300126c1020003c64a8,
  0x13ba0732ef0613c414524e0552f806331a05b31309e06800006b0133bc0122460532f007a1c602811d0a406f0bb1a50fc4ed1f02690bd06d0ff2701050003c62230f80f119a0493a04ca05203417d08217b0da17f20037609517910e02601002905d18103e0250522cd0770002230f80f14ca0cf1a21a102a0b306e39d04322614e24901637a1933bf05820412b31415c1180ad17e03411b01d17d08217b0da2240eb37609517910e02601002b14f22f0b63a50562510421c602811d0a406f0bb31000a02905d18103e2ce0c52d91760250522cd07726b0be2661014ed1f00003c62230490693124ca0cf1a302c0b30d20112cf0920d510d0d700b0d102c3a50562510421c602811d0a406f0bb4ed1f00003c62230f80f10493a04ca0ce0a001002b0ee0271c122b04e22f0b6,
  0x12ee02d2440071c602811d18a31d1593ba00f06800006f08225005624e0f60f91113a40df3a20de39904d0f70151190211bd0b806b0140fb0f84ed1f027310626610106d0ff0000494a93c719f09514422d1871c40293c414511a00d1c602811d0d311704111504011307431b0f931200911f1004ed1f02701052690bd0001181bc24f06f0820351c701c1c507211c0a511b0251c10e11bf0e006f02e3ba00f31000a1190211c310b1c90bf50f0fd2661010004a924d1bc22b06907701e3c31d31c603531806a1c51f106f02e31000a1bf0e01c10e13ba00f26f1031c90bf50f0fd2661010001c224d1bc22b06911b0250171a10711a310a4a80251a50fc00019a19c19e4cb02c09f1c514411b0b222d0ef02a0b31a00171a302c2d61750ce0a019d08519f04d39802d244007,
  0x12661014ed1f00004a911c1a30490690a009b39a1362470122240663bd09e2690bd0001c71a304906911b3130870050f91630f11ea0fb0f84ed1f00000f60f20f404c19b0770b522b0771a201706800019f0df06b03d3a50563c201e2510421c602811d0a41bd08706f0bb3ba0733c70a024c06f19d13919b1381a10711a50fc06d0ff26f1034ed1f00000494a93a10951ab23118c1c40293c81ad11a00d1c602811d0b025215824a0542fc1272f40a90f20050f903204d1cd0f50640f10632f905511704111504024f08211307431f0fb31705a31200906e00006907722a0b51a201719f09506b0141bd0b80f70151a107111902119b13819d13924c06f11f1004ed1f00fb0f827410426c1022690bd06d0ff1a50fc2731060000494a93a13c70a00050f50790f30620f1061,
  0x10b00020af0a21a11322af1492000200080a439906d2ab08b0b300104b0f40001a304825122224724d19a2444a82050040ac0c517a0f813e2ee0f200022219a2441a004d0c40050f71240f507c0f307b2f61ca2f009a04600c0f90320fb0f804b0f44ed1f00001a304824724d2080f004c0b80220ae0021580080b100e15b0801570d82ae0903580e63600e800200420c0690070060b300115d0030004a82050040ac0080a40040050930031472b00372ad0360ae0020b100e0ad01b2ae02b0b300100700620412b2021292081862071850091fb4a902131200931403031705a31804426f10326c10226b0be2690bd00006f1190460163bf05824804331402a39c06e2260a122501d31308722203811a0a531000a0d50461190211c60280d700b4cb10a22b04e3a109526b0be,
  0x115a00835608d1590221570262ad0360ae0020b100e0ad01b2ae02b0090202010190040cc2040c92f20f52450992480e339906d3be0e22260cf2230ae1c402931403031102e25001f06e0003c610806902531201d1c305e06b0133bc01222419b39a0f32020a82f009a19b1622ab08b0b300135509015d0034a90151bd1413c201e22a0b53a01cb26b0be26610106d0ff50f0fd4ed1f02690bd0001a30481c72470470f724d20911b0c400815b0d615913015712f00015c3550900050f11200f70a80f507c0f307b2f20f52f009a04600c0f903204d0c41a11322030e52000200080040030902af01b2ac0750ac0c539906d0070062ab08b0b30010fb0f804b0f44ed1f00001a304825122224724924d19a2444a82050040cc04b2fa03a0f00b804600c04d0c420914a2b20c2,
  0x106003a25001f2fb07d3c606720d0ea2070502b60602b00370004a80040091c70470f70ac11a0af0b803a25001f2fb07d3c606720d0ea2070502b60602b00370ae0020b10c20ad0752b314a2ad0e50080040050190030182000c511b0c41bd1412080b83c201e3bc0122020a81a10240070062ab08b0b300135509015d0034a90150f60050f507c0f90320f307b2f009a04600c0fb0f804b0f44ed1f00001a30481c72470f004c24d0cc07f15a00835608d1590221570262ad0360ae0020040a40b100e0ad01b2ae02b2040c92f20f524818411c00d11307411716611511311904631403006e00006900f3bb0072450dd0090201bf13f1c114006b01315d0032ab08b0b30014a901511f10026b0be06d0ff2661012690bd0000481c73bd0470f72031a02091bc11a2000c507f,
  0x11c037a0ec17910e2d51722d104a18103e0004ca02a22722b17e0270cf0c504a0ce0922d01ba2ce1b90000d60d42252270250c40100271be02514c37c19437919117a03417d0dc17919237a10c00002a0280d618020422522717e2280c209c2f111f24701222501d3bd0133130572690bd0001c704d0f911b06b0b800006f0bb06905c06b0133c701f3c504f3bc0122510f724f15624609c2fa1802f80642f107c06d0ff2701052690bd0001c704d0f507500006f0bb06905906b0133c701f3c108a3bc0122510f724b15224609c2fa0cb2f40a92f107b06d0ff26c1022690bd0001c704d0f30670b406f0bb06905c3c701f3c504f25103a24f0bc2fb07d2f90ab20d0ea20b0512b616e2b403f0b00020af0b80b30010ad0752ad0e52701050004a80040091c70470f720311a,
  0x11c706f01018222e12d2fb0f711a00d25001f11307e11704111504011d1691190463c60bb31c07031403031200906e0102690bd26b0be27310611f1000001c704d0f90340020b103f0af0370ad0492b50512b10500080040050190030183550902ab08b15d0030b300100700620a0d22060d02000654a90211180a511b03822317b2ef1c424400731a05b31603c3ba00f31000a06803411d01c27010526c10226610150f0fd0001c704d0f906e01013137814d17c06c2cf0920cf0c50260100250c417f10922a17f22617d22411f2f61552f21502f009c2030b42050780d510d24d01e24901624701211b0b83c70143c303d3bf03b3bd01331305706a00002b16802905d0d700b4cb1e127310626f10326b0be2690bd06d0ff0001c704d0f906e06803403417b19517d0dc37e,
  0x11b82b41b62000202ab08b0b300135509015d0034a901527010526610106d0ff2690bd1c60b804b0f400004c11a0f720a20c00907400d11716611511311307411904611f10000011a1be1c01bc11c06f03502e31018306e01c26610150f0fd1c60b800024511d0280351c50721c31121c11f41bf1f31bd1f211c0281c90bf50f0fd4ed1f00001c60b806f3a004e24d0251bd0331c305e50f0fd0001a311b04906922b0930020b103f0af0370ad0492b51b52b109300020620a0b20050920910ac0a40020040070060004a800820620a20500406c08e2050ca2030c72000a70f60050f10612f31c72f11c52ee0f22480e324608924513d3be0e23bc0883bb13c2260cf2240662230ae1c402931403031200931102e0f30670f50750fb0f826b0be2690bd2661010000f804d11b,
  0x111a1a32f82fa0b600d11307e11704111504011904631403031200906e06006903511f10026b0be2690bd00011a1a30f720a1a000811c03903922f0b622b04e22706e22513622206d3a50563a106f39d04339b09b39802d0480dd2ef0a72010ce2440072030b42050782510423ba07324d01e2490162470123c70143c303d3bf03b3bd01331305706a0004cb10a00700615d0032ab08b0b30014a90151c60b827310626f10326b0be2690bd06d0ff00011a1a30f71a000806806e0600d21180a531a05b31000a27010526610100011a20a11c0690350d21180a531a05b31000a06800006f03511d0281bd1a906b0131c11401bf13f3be0163bc0122440f124809d24605304800c2f20ca0470602f00c720415b20208f2af00e2ad1170b00020ad16d0af16c2ee0c60050192b6,
  0x111504011904631403031200911f10026b0be2690bd00011a11c06f02808136309415a0082b807615906b0ae0023590b90b100e1570d82ae15b3600e80ad09120506c0020040090202ab08b00509215d0030b30010070062070aa2010c620f12820c07d20b0ac4a90150f60050f31272f50542ef0f12fd1580480cc25312e24c0d124b0b02460af31f0fb31804431705a31200924502806e01c0f90320f10630f50640fb0f81c60b827410426f10326c1022690bd50f0fd4ed1f000004c1a32f82fb11d0390910ac0690020040050922070aa2f50540480cc24c0d124b0b02460af31804431705a31200906e01c11c0390090740b300100700620d1811a102420b0ac4a90150f60050f30cb0f90320f10630f50641c60b826f10326c1022690bd50f0fd4ed1f00fb0f800004c,
  0x127310604b0f41c60b800004c11a1a30210601a10240f60390090202ab08b0b300120108e4a90212030b42050781180ad3c701431305706a00006900d06f0280f31262f80354ed1f02731062690bd06d0ff00004c11a1a311c04007a2f10530f00050480ed0f90322470123bd0130f504c2440073ba0733c701424d01e3c303d0fb0f81c60b826f1032731062690bd4ed1f000004c1a30f206b0f60390ed0f707d04915720d0d42440072510421180ad3ba0733c701431d0fa06a00006900d06f02811d0392fa0b606d0ff2731061c60b800011a04c1a32f80350020af0370b103f0ad0c32b10502b50510080040050190030183550902ab08b15d0030b30010070064a90212060d02000651180a520a03531603c31000a26c10226610100011a11c06900d00d11307e117041,
  0x10cb19b1990f107a3a50562fb15739b09b2f10531a30212470123bd0132510420f504c2440073ba0733c701424d01e3c303d06a00006900d11d01c06f0400fb0f84ed1f01a50fc1c60b826f10306d0ff50f0fd2731062690bd00004c11a04902c02c4ca10719f0de19d1a019b19f3a71d03a30f639f1c904800c0470351c507225312e24f0d324b0b011c02831f0fb31b0f931705a1a302104b0f450f0fd27410427010526c10200004c11a06f0400270f809f1a00174cb02c19b13a19f13419d19a3a41ce39a0f32460af3120092500d531c0701c507211c0284ed1f01a50fc50f0fd2731062690bd00011a1a206f04703504b2fa03a0f00cc04600c0490552500d524f0d324c0d12460af31c07031b0f931804431200906e01c11c0402f803550f0fd2690bd26f103270105,
  0x10f51610f315f3990851c60b80fb0f84ed1f000004c0470f619d00d0050f507c0f307b2f009a2460893bc0880f104b2240662fa03a1c402931200925001f06e0003c607306900f3bb0072450982ef02106b00d0f70240f902711a0350fb0f81c60b82690bd06d0ff2661014ed1f000004c0471a102c0050f50790f30620f10610fb0f80000f80f62ef0210050f30620f10612ee0980f504c2440073ba07324d01e3c70143c303d0f90270f70240fb0f81c60b827310626f1034ed1f000004c0471a106b00d0171a108619f04d19d08519b19839809904600c04902c20108e2440072030b42050783ba0733c701431305706a00006900d11d01c06f0401a302150f0fd06d0ff2690bd2731061c60b804b0f41a50fc00004c11a0350050f70240f90271a001719f0df19d1a40f3,
  0x101e0f00052ef0214a909524c06f0f91113a01a139904d19e01719d02c1bd0331c305e0d700b4cb01a0f715a06d0ff2661011c60b826f1030fb0f84ed1f01a50fc50f0fd00011b1a20491a019a0f20f404008211904606e00006900f24e0553bb00706b03b2f806324502d3be0160f00052ef0212480430f911039c19c39908506d0ff2661011c60b826b0be0fb0f84ed1f00001bc0490f60f20f419d02c0770f51600f315e4ed1f000004c0f619b00d0770f51600f315e19a01719f04019d00d0f715a1a102c11a0354ed1f01a50fc00004c1a20470410882240661c402931200906e00006b0143c607306900f3bd0893bb0072470f324509939b13439904d2690bd06d0ff2731062661011c60b800011b04719f04001f25103a3c60732fb04b3bb0070f00052450990f9110,
  0x10583c405c3ba00f31000a06800006f01706b03b3c00b73be01624a05424809d0d52012f91262f40a92f20c81bd0331c305e0d700b4cb01a0f90270070062ab08b0b300135509015d0034a90712690bd1c60b826b0be27010526610106d0ff4ed1f050f0fd00011b1a20491a12ee0f302c0e422912c1c402931705a26c10200011b3c106f01708211904606e00006900f3bb00724e0f624502d06b03b3a20de39904d3be01619e01724809d19d15f2f20c82ef0620f20400f502c19b00d0f715a1bd03311a03504800c04704106d0ff2661011c60b826b0be1a50fc4ed1f004b0f450f0fd00004c1a21a004201719f1eb19d16119b00d0f715a1a50fc4ed1f000004c1a21a00f502c04611817906e00017f1ff06900f0ce0113bb00706b03d0d516a0d30c10d10c024502d3c2,
  0x12f51220f40050f104d0af0a22af14920419d39c1c622702a3150582480e31bd0331c305e0d700b4cb01a2f30400f302c22203831000a11a03524a08a3c005900800400501935509015d00300301820008639802d2440073ba00f04800c0470412ef0210f90270f70242ab08b0b30010070064a90711a00421c60b82690bd0fb0f826b0be4ed1f004b0f426610126c10250f0fd00004c1a20693bf04a09602a0b32d104a0ce0110d516a0d30c10d10c00d700b0f90274ed1f00004ca1a21a12232260f104d0050f517c0f11200fb0f80000f80f60f22f304001d2240a131309e22b0253bc01224c06f24609b3a01a239a1352080e720208f2b305f2ad0360ae0020b103f0ad0c32b505100800400501900301820a1a32000863a21cc39802d22702a24e04f244007222038315,
  0x10350fb0f806d0ff4ed1f004b0f450f0fd00004c1a204a0050f51230f107a2f71542f105324d01e2470123c303d3bd0130fb0f81c60b826f1032690bd0000490f80f60f206b01109702a0b32d21700ce0110d30c10d10c00f00050f51220d508c2f415115b08039f13735806b2070501581f62b00370ae0020b100e0ad01b2ae0ba20519e39d0432490163bf04a00800400501900301820008639802d24a08a2280682440072220383c005931603c3ba00f31000a0d700b4cb01a0070062ab08b0b300135509015d0034a90710f302c2ef0210f90270f70241a004204800c04704111a0350fb0f81c60b826c10226610104b0f44ed1f000004c1a206904c13520208f39b09b2ad1172470120b00023bd09e0ad04931201d2b10502240a120613722b02539e15124c04c0d5202,
  0x10004ca22a22322922d2240060b22260110922070a620b11d0040042d30972d70ef00904700304802a0232040450004ca22922d0060b22260d517f00d05524f0822f80641190460f400506e0000f101106b0390f30211bd03311a0350f90321a204a19b00d0fb0f806d0ff4ed1f050f0fd00004c0f604906802700006f01706b03b3c00b73be01624a05424809d2f40a92f20c806d0ff26b0be1c60b800011b0490680f30211a522f1893a41cf31d15925001f3c60523a10b522203822b09331000a06800006f0173c00b724a0542fb04b2f41214cb01a11a0350f90321a204a2731061c60b826610106d0ff4ed1f000004c19a04906a0f10110050f50640f10632f905524f08211904606e00006b01106904c0f302c2ef0210f70240f90271a004204800c0470411bd03311a,
  0x11c60b827010526610104b0f44ed1f050f0fd00004c22b22504801f0cc0f104b24608924c1432fa03a3bc0883c214225001f1c40293c610806e0001a204a06b03131806a31201d11a03504600c1c60b806d0ff04b0f426f10300004c22b22504806800d0cc24c1432460893c21423bc08822a0b12240660f104b1c40293180443120092fa03a06e00025001f06b0143c607306900f3bb0072450ed04600c04900d11a0351a204a1c60b826f1032690bd06d0ff27310626610104b0f400004c0f601c0162480433bf05839c06e31402a2260110b30010070064a90a011d01c22501d22c0b222806822203806f02e22b09331308731a05b31603c31000a0680274cb01a11a0351a204a1c60b826b0be50f0fd26610127010526c10200004c0f604900d08317f00d0d40a10d700b,
  0x11c60b827010526610106d0ff2690bd26f1034ed1f050f0fd00004c22b00d00d20506c0090202010c60050922ef0f12070aa20b0ac24513d2f50542f90553bb13c24b0b724f08222912c2260cf2230ae3c10171c402902b11411904631705a31403031102e06e00006909304801f1bd03302905d0d700b18103e4cb01a1a204a2ab08b0b30014a90150f601c06b03131806a11a0351c60b826c10226b0be26610106d0ff26f10350f0fd00004c22b22502108437a10c17e0c20000280d618002a22522722820400d0020b103f0af05f0ad0a32b50512b20e700800420a0ab0050190030182091252f80bc2000dd2f715324e04f24400724d0253c405c3ba00f06800d04600c1bd0331c305e11a0351a10240070062ab08b0b300135509015d0034a90150f601c3a004e1a204a,
  0x13ba07322702a3c701431502f06a00006900904600c0d700b4cb01a1a204a06f0443190b122b00d11a0351c60b827310626b0be06d0ff04b0f426f10300004c22404800f0020b103f0af0370ad0492b50512b105000800420a0ab20617e0050190030182f80bc2f41c82000dd24e04f24a08a2440073c405c3c00593ba00f1a10240070062ab08b0b300135509015d0034a90150f601c04600c1c60b827010526c10226610104b0f44ed1f000004c0480690090020b103f0af05f0ad0a32b50512b20e700800420a0ab0050190030182091252f80bc2000dd2f715304600c24e04f24400724d0250490933c405c3ba00f06800006f00931306622502106b0313a004e31806a1bd0331c305e11a0351a204a1a10240070062ab08b0b300135509015d0034a90150f601c04b0f4,
  0x110200006900c0341c60b804c00a0000f900b07504c00a1c60b80000f500906704c00a1c60b80000f300700904908706800006b05731201d22400706f0443190b122b00d1a204a11a0351c60b806d0ff2690bd26f10300004c00a0162480433bf05839c06e31402a22601122c0b222806822203831a05b31603c31000a06800006b00c04800f4cb01a1a204a0070060b30014a90150f601c06f0443190b122b00d11a0351c60b826b0be27010526c10226610106d0ff26f10300004c2240070a72ee02d20108e39906d2050ca2030c72230a12440072f309d2f10530d510d3ba07324901622702a2470123c70143bf03b31502f3bd0130d700b4cb01a11a0351a204a0f601c22b00d04800f1c60b827310626b0be2690bd00004c22406b00c06d3980992230a12440070d510d,
  0x102811b00211d00006e0010000030101c60b804c00a0f900b06e00100011b00216904c00a06e00100011d00000006900c06d0ff06b00400006e00107f15a00835608d1590221570262ad0360ae0020040a40b100e0ad01b15d0030b30012ae02b2040c92020a80091674a90152081240f60402f61552f21502f009c24d01e2490162470123c303d3bf03b3bd01304c00a0f30070f900b1c60b826f10326b0be2690bd00006b00408136309415a0082b807615906b0ae0021570d83590b90b100e3600e82ae15b20c0690ad09120506c00200400509215d0030b300100700620f12820b0ac2070aa0091674a90150f60050f11212fd1d12f91562f51522521ac24e04f24a08a3c81d53c405c3c005904c00a0f900b0f50090f30070fb0f81c60b827410427010526c]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 12 c_S0 (by decide +kernel)

theorem lb_leaf : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 3 (tbl 3 169) t → 5 ≤ t :=
  size_of_unsat2 3 4 (tbl 3 169) rows (by decide) unsat

theorem lb_2 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 (tbl 4 65027) t → 6 ≤ t := by
  intro t ht
  obtain ⟨s', hs', hsub⟩ := elimSwap 3 (tbl 4 65027) ⟨0, by decide⟩ false (tbl 3 169) t
    ⟨pt 4 8, by decide +kernel⟩ ⟨pt 3 1, pt 3 0, by decide +kernel⟩ (by decide +kernel) ht
  have hl := lb_leaf s' hsub
  omega

theorem lb_1 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 (tbl 5 4278451715) t → 7 ≤ t := by
  intro t ht
  obtain ⟨s', hs', hsub⟩ := elimSwap 4 (tbl 5 4278451715) ⟨0, by decide⟩ false (tbl 4 65027) t
    ⟨pt 5 8, by decide +kernel⟩ ⟨pt 4 2, pt 4 0, by decide +kernel⟩ (by decide +kernel) ht
  have hl := lb_2 s' hsub
  omega

theorem lb_0 : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (tbl 6 18375811297230170115) t → 8 ≤ t := by
  intro t ht
  obtain ⟨s', hs', hsub⟩ := elimSwap 5 (tbl 6 18375811297230170115) ⟨0, by decide⟩ true (tbl 5 4278451715) t
    ⟨pt 6 10, by decide +kernel⟩ ⟨pt 5 2, pt 5 0, by decide +kernel⟩ (by decide +kernel) ht
  have hl := lb_1 s' hsub
  omega

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 fn t → 8 ≤ t := lb_0

end PEqualNP.Outside.V_meta_125953__k8

theorem PEqualNP.Outside.V_meta_125953__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18375811297230170115 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18375811297230170115 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_125953__k8.upper, PEqualNP.Outside.V_meta_125953__k8.lower⟩
