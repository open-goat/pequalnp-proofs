import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2718

abbrev Reply := ℕ × ℕ
abbrev Cell (m M : ℕ) := Fin m × Fin M

def Ordered {X Y : Type} [LE X] [LE Y] (a b : X × Y → ℕ) : Prop :=
  ∀ x y, x.1 ≤ y.1 → x.2 ≤ y.2 → a y ≤ a x ∧ b x ≤ b y

def Optimum {X : Type} (a b : X → ℕ) (v : ℕ) : Prop :=
  (∃ p, v = max (a p) (b p)) ∧ ∀ p, v ≤ max (a p) (b p)

def history {X : Type} (ask : List Reply → X) (obs : X → Reply) (k : ℕ) : List Reply :=
  Nat.rec [] (fun _ t => obs (ask t) :: t) k

theorem history_succ {X : Type} (ask : List Reply → X) (obs : X → Reply) (k : ℕ) :
    history ask obs (k + 1) = obs (ask (history ask obs k)) :: history ask obs k := rfl

theorem history_length {X : Type} (ask : List Reply → X) (obs : X → Reply) (k : ℕ) :
    (history ask obs k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [history_succ, ih]

theorem history_mem {X : Type} (ask : List Reply → X) (obs : X → Reply) (k : ℕ) {r : Reply}
    (hr : r ∈ history ask obs k) : ∃ x, r = obs x := by
  induction k with
  | zero => exact False.elim (List.not_mem_nil hr)
  | succ k ih =>
    obtain e | h := List.mem_cons.mp hr
    · exact ⟨_, e⟩
    · exact ih h

inductive Query (X R : Type) where
  | done (value : R)
  | ask (point : X) (next : Reply → Query X R)

namespace Query

variable {X R S : Type}

def bind (next : R → Query X S) : Query X R → Query X S
  | .done value => next value
  | .ask point rest => .ask point (fun r => (rest r).bind next)

def result (obs : X → Reply) : Query X R → R
  | .done value => value
  | .ask point rest => (rest (obs point)).result obs

def trace (obs : X → Reply) : Query X R → List X
  | .done _ => []
  | .ask point rest => point :: (rest (obs point)).trace obs

theorem trace_bind (obs : X → Reply) (t : Query X R) (next : R → Query X S) :
    (t.bind next).trace obs = t.trace obs ++ (next (t.result obs)).trace obs := by
  induction t with
  | done => rfl
  | ask p rest ih => simp only [bind, trace, result, List.cons_append, ih]

inductive Budget : Query X R → ℕ → Prop
  | done (value : R) (k : ℕ) : Budget (.done value) k
  | ask (point : X) (next : Reply → Query X R) (k : ℕ) :
      (∀ r, Budget (next r) k) → Budget (.ask point next) (k + 1)

theorem budget_mono {t : Query X R} {k l : ℕ} (ok : t.Budget k) (le : k ≤ l) :
    t.Budget l := by
  induction ok generalizing l with
  | done value => exact .done value _
  | ask point next k ok ih =>
    cases l with
    | zero => omega
    | succ l => exact .ask point next l (fun r => ih r (by omega))

theorem budget_bind (t : Query X R) (next : R → Query X S) (k l : ℕ)
    (ok : t.Budget k) (cont : ∀ r, (next r).Budget l) : (t.bind next).Budget (l + k) := by
  induction ok with
  | done value k => exact budget_mono (cont value) (Nat.le_add_right _ _)
  | ask point rest k ok ih => exact .ask point _ _ ih

def advance (r : Reply) : Query X R → Query X R
  | .done value => .done value
  | .ask _ rest => rest r

def question (default : X) : Query X R → X
  | .done _ => default
  | .ask point _ => point

def askFrom (default : X) (t : Query X R) (rs : List Reply) : X :=
  (rs.foldr advance t).question default

theorem askFrom_append (default : X) (t : Query X R) (rs ss : List Reply) :
    t.askFrom default (rs ++ ss) = (ss.foldr advance t).askFrom default rs := by
  simp [askFrom, List.foldr_append]

theorem history_ask (default : X) (obs : X → Reply)
    (point : X) (next : Reply → Query X R) (k : ℕ) :
    history ((Query.ask point next).askFrom default) obs (k + 1) =
      history ((next (obs point)).askFrom default) obs k ++ [obs point] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [history_succ (k := k + 1), ih, askFrom_append, List.foldr_cons,
      List.foldr_nil, advance]
    rfl

theorem trace_observed (default : X) (obs : X → Reply) {t : Query X R} {k : ℕ}
    (ok : t.Budget k) {p : X} (seen : p ∈ t.trace obs) :
    obs p ∈ history (t.askFrom default) obs k := by
  induction ok with
  | done => exact False.elim (List.not_mem_nil seen)
  | ask point next k ok ih =>
    rw [history_ask]
    obtain e | h := List.mem_cons.mp seen
    · exact List.mem_append_right _ (by simp [e])
    · exact List.mem_append_left _ (ih (obs point) h)

end Query
end PEqualNP.Outside.L_lib_2718

namespace PEqualNP.Outside.L_lib_2718

def isCrossed (r : Reply) : Prop := r.1 ≤ r.2
private instance (r : Reply) : Decidable (isCrossed r) := Nat.decLe _ _

def bisect {X : Type} (pos : ℕ → X) : ℕ → ℕ → ℕ → Query X ℕ
  | 0, lo, _ => .done lo
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      .ask (pos mid) fun r =>
        if isCrossed r then bisect pos fuel lo mid else bisect pos fuel (mid + 1) hi
    else .done lo

theorem bisect_budget {X : Type} (pos : ℕ → X) (fuel lo hi : ℕ) :
    (bisect pos fuel lo hi).Budget fuel := by
  induction fuel generalizing lo hi with
  | zero => exact .done _ _
  | succ fuel ih =>
    unfold bisect
    split
    · apply Query.Budget.ask
      intro r
      split <;> exact ih _ _
    · exact .done _ _

theorem bisect_result {X : Type} (pos : ℕ → X) (obs : X → Reply) (M target : ℕ)
    (answer : ∀ j < M, isCrossed (obs (pos j)) ↔ target ≤ j)
    (fuel lo hi : ℕ) (hlo : lo ≤ target) (hhi : target ≤ hi) (cap : hi ≤ M)
    (size : hi - lo + 1 ≤ 2 ^ fuel) :
    (bisect pos fuel lo hi).result obs = target := by
  induction fuel generalizing lo hi with
  | zero =>
    change lo = target
    simp only [pow_zero] at size
    omega
  | succ fuel ih =>
    by_cases gap : lo < hi
    · let mid := (lo + hi) / 2
      have midlt : mid < hi := by dsimp [mid]; omega
      have midle : lo ≤ mid := by dsimp [mid]; omega
      have below := answer mid (midlt.trans_le cap)
      have size' : hi - lo + 1 ≤ 2 ^ fuel * 2 := by simpa only [pow_succ] using size
      rw [bisect, ite_eq_left gap]
      change (if isCrossed (obs (pos mid)) then bisect pos fuel lo mid
        else bisect pos fuel (mid + 1) hi).result obs = target
      by_cases lands : isCrossed (obs (pos mid))
      · rw [ite_eq_left lands]
        apply ih _ _ hlo (below.mp lands) (midlt.le.trans cap)
        dsimp [mid] at *
        omega
      · rw [ite_eq_right lands]
        have hl : mid + 1 ≤ target := by have := mt below.mpr lands; omega
        apply ih _ _ hl hhi cap
        dsimp [mid] at *
        omega
    · rw [bisect, ite_eq_right gap]
      change lo = target
      omega

def seekBlock {X : Type} (pos : ℕ → X) (width : ℕ) : ℕ → Query X ℕ
  | 0 => .done 0
  | q + 1 => .ask (pos ((q + 1) * width - 1)) fun r =>
    if isCrossed r then seekBlock pos width q else .done (q + 1)

theorem seekBlock_budget {X R : Type} (pos : ℕ → X) (width q base : ℕ)
    (next : ℕ → Query X R) (good : ∀ s ≤ q, (next s).Budget (base + s)) :
    ((seekBlock pos width q).bind next).Budget (base + q + 1) := by
  induction q with
  | zero => exact Query.budget_mono (good 0 (by omega)) (by omega)
  | succ q ih =>
    apply Query.Budget.ask
    intro r
    change ((if isCrossed r then seekBlock pos width q else .done (q + 1)).bind next).Budget
      (base + (q + 1))
    split
    · exact ih (fun s hs => good s (by omega))
    · exact good (q + 1) le_rfl

theorem seekBlock_result {X : Type} (pos : ℕ → X) (obs : X → Reply) (M target width q : ℕ)
    (answer : ∀ j < M, isCrossed (obs (pos j)) ↔ target ≤ j)
    (positive : 0 < width) (valid : q * width ≤ M) (above : target < (q + 1) * width) :
    let s := (seekBlock pos width q).result obs
    s ≤ q ∧ s * width ≤ target ∧ target < (s + 1) * width := by
  induction q with
  | zero => simpa [seekBlock, Query.result] using above
  | succ q ih =>
    let j := (q + 1) * width - 1
    have productPositive : 0 < (q + 1) * width := Nat.mul_pos (by omega) positive
    have below : j < M := by dsimp [j]; omega
    have side := answer j below
    change
      let s := (if isCrossed (obs (pos j)) then seekBlock pos width q else .done (q + 1)).result obs
      s ≤ q + 1 ∧ s * width ≤ target ∧ target < (s + 1) * width
    by_cases test : isCrossed (obs (pos j))
    · rw [ite_eq_left test]
      have smaller := ih ((Nat.mul_le_mul_right _ (Nat.le_succ q)).trans valid)
        (by have := side.mp test; dsimp [j] at this; omega)
      exact ⟨smaller.1.trans (Nat.le_succ q), smaller.2⟩
    · rw [ite_eq_right test]
      have := mt side.mpr test
      exact ⟨le_rfl, by change (q + 1) * width ≤ target; dsimp [j] at this; omega, above⟩

end PEqualNP.Outside.L_lib_2718

namespace PEqualNP.Outside.L_lib_2718

private def column {m M : ℕ} (hM : 0 < M) (i : Fin m) (j : ℕ) : Cell m M :=
  (i, ⟨min j (M - 1), by omega⟩)

private theorem column_val {m M : ℕ} (hM : 0 < M) (i : Fin m) {j : ℕ} (hj : j < M) :
    (column hM i j).2.val = j := by
  apply min_eq_left
  omega

private def hit {m M : ℕ} (a b : Cell m M → ℕ) (i : Fin m) (j : ℕ) : Prop :=
  j = M ∨ ∃ hj : j < M, a (i, ⟨j, hj⟩) ≤ b (i, ⟨j, hj⟩)

private theorem some_hit {m M : ℕ} (a b : Cell m M → ℕ) (i : Fin m) :
    ∃ j, hit a b i j := ⟨M, Or.inl rfl⟩

private noncomputable def crossing {m M : ℕ} (a b : Cell m M → ℕ) (i : Fin m) : ℕ := by
  classical
  exact Nat.find (some_hit a b i)

private theorem crossing_spec {m M : ℕ} (a b : Cell m M → ℕ) (i : Fin m) :
    hit a b i (crossing a b i) := by
  classical
  exact Nat.find_spec (some_hit a b i)

private theorem crossing_min {m M : ℕ} {a b : Cell m M → ℕ} {i : Fin m} {j : ℕ}
    (h : hit a b i j) : crossing a b i ≤ j := by
  classical
  exact Nat.find_min' (some_hit a b i) h

private theorem crossing_le {m M : ℕ} (a b : Cell m M → ℕ) (i : Fin m) :
    crossing a b i ≤ M := crossing_min (Or.inl rfl)

private theorem crossing_mono {m M : ℕ} {a b : Cell m M → ℕ} (ord : Ordered a b)
    {i j : Fin m} (le : i ≤ j) : crossing a b j ≤ crossing a b i := by
  obtain e | ⟨ht, h⟩ := crossing_spec a b i
  · have le := crossing_le a b j
    omega
  · apply crossing_min
    have ordered := ord (i, ⟨crossing a b i, ht⟩) (j, ⟨crossing a b i, ht⟩) le le_rfl
    exact Or.inr ⟨ht, ordered.1.trans (h.trans ordered.2)⟩

private theorem crossing_answer {m M : ℕ} {a b : Cell m M → ℕ} (ord : Ordered a b)
    (hM : 0 < M) (i : Fin m) (j : ℕ) (hj : j < M) :
    isCrossed (a (column hM i j), b (column hM i j)) ↔ crossing a b i ≤ j := by
  have eq : column hM i j = (i, ⟨j, hj⟩) :=
    Prod.ext rfl (Fin.ext (column_val hM i hj))
  rw [eq]
  constructor
  · intro h
    exact crossing_min (Or.inr ⟨hj, h⟩)
  · intro ht
    obtain e | ⟨ht', h⟩ := crossing_spec a b i
    · omega
    · have ordered := ord (i, ⟨crossing a b i, ht'⟩) (i, ⟨j, hj⟩) le_rfl ht
      exact ordered.1.trans (h.trans ordered.2)

private theorem row_candidate {m M : ℕ} {a b : Cell m M → ℕ} (ord : Ordered a b)
    (hM : 0 < M) (p : Cell m M) :
    ∃ j, (j = crossing a b p.1 - 1 ∨ j = crossing a b p.1) ∧
      max (a (column hM p.1 j)) (b (column hM p.1 j)) ≤ max (a p) (b p) := by
  by_cases before : p.2.val < crossing a b p.1
  · have bound := crossing_le a b p.1
    let j := crossing a b p.1 - 1
    have hj : j < M := by dsimp [j]; omega
    have notCrossed := mt (crossing_answer ord hM p.1 j hj).mp
      (show ¬crossing a b p.1 ≤ j by dsimp [j]; omega)
    have compared := ord p (column hM p.1 j) le_rfl
      (show p.2 ≤ (column hM p.1 j).2 by
        change p.2.val ≤ (column hM p.1 j).2.val
        rw [column_val hM p.1 hj]
        dsimp [j]
        omega)
    have ba : b (column hM p.1 j) ≤ a (column hM p.1 j) := by
      change ¬a (column hM p.1 j) ≤ b (column hM p.1 j) at notCrossed
      omega
    exact ⟨j, Or.inl rfl, (max_eq_left ba).trans_le (compared.1.trans (le_max_left _ _))⟩
  · let j := crossing a b p.1
    have pval := p.2.isLt
    have hj : j < M := by dsimp [j]; omega
    have crossed := (crossing_answer ord hM p.1 j hj).2 (show crossing a b p.1 ≤ j from le_rfl)
    have compared := ord (column hM p.1 j) p le_rfl
      (show (column hM p.1 j).2 ≤ p.2 by
        change (column hM p.1 j).2.val ≤ p.2.val
        rw [column_val hM p.1 hj]
        dsimp [j]
        omega)
    exact ⟨j, Or.inr rfl, (max_eq_right crossed).trans_le (compared.2.trans (le_max_right _ _))⟩

private def finishRow {X : Type} (pos : ℕ → X) (t : ℕ) (rest : Query X Unit) : Query X Unit :=
  .ask (pos (t - 1)) fun _ => .ask (pos t) fun _ => rest

private def scanRows {m M : ℕ} (hM : 0 < M) (width fuel : ℕ) :
    (rows : ℕ) → rows ≤ m → ℕ → Query (Cell m M) Unit
  | 0, _, _ => .done ()
  | rows + 1, atMost, q =>
    let i : Fin m := ⟨m - (rows + 1), by omega⟩
    let pos := column hM i
    (seekBlock pos width q).bind fun s =>
      (bisect pos fuel (s * width) (min M ((s + 1) * width - 1))).bind fun t =>
        finishRow pos t (scanRows hM width fuel rows (by omega) s)

private theorem scan_budget {m M : ℕ} (hM : 0 < M) (width fuel : ℕ)
    (rows : ℕ) (atMost : rows ≤ m) (q : ℕ) :
    (scanRows hM width fuel rows atMost q).Budget (rows * (fuel + 3) + q) := by
  induction rows generalizing q with
  | zero => exact .done () _
  | succ rows ih =>
    let i : Fin m := ⟨m - (rows + 1), by omega⟩
    let pos := column hM i
    let next := fun s =>
      (bisect pos fuel (s * width) (min M ((s + 1) * width - 1))).bind fun t =>
        finishRow pos t (scanRows hM width fuel rows (by omega) s)
    have ok (s : ℕ) : (next s).Budget (rows * (fuel + 3) + fuel + 2 + s) := by
      have rest (t : ℕ) :
          (finishRow pos t (scanRows hM width fuel rows (by omega) s)).Budget
            (rows * (fuel + 3) + s + 2) :=
        .ask (pos (t - 1)) _ _ fun _ => .ask (pos t) _ _ fun _ => ih (by omega) s
      have budget := Query.budget_bind _ _ fuel (rows * (fuel + 3) + s + 2)
        (bisect_budget pos fuel (s * width) (min M ((s + 1) * width - 1))) rest
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using budget
    have budget := seekBlock_budget pos width q (rows * (fuel + 3) + fuel + 2) next (fun s _ => ok s)
    change ((seekBlock pos width q).bind next).Budget ((rows + 1) * (fuel + 3) + q)
    convert budget using 1
    rw [Nat.succ_mul]
    omega

private theorem scan_trace {m M : ℕ} {a b : Cell m M → ℕ} (ord : Ordered a b)
    (hM : 0 < M) (width fuel : ℕ) (positive : 0 < width) (sized : width ≤ 2 ^ fuel)
    (rows : ℕ) (atMost : rows ≤ m) (q : ℕ) (valid : q * width ≤ M)
    (upper : ∀ i : Fin m, m - rows ≤ i.val → crossing a b i < (q + 1) * width)
    (j : Fin m) (after : m - rows ≤ j.val) :
    let trace := (scanRows hM width fuel rows atMost q).trace (fun p => (a p, b p))
    column hM j (crossing a b j - 1) ∈ trace ∧ column hM j (crossing a b j) ∈ trace := by
  induction rows generalizing q with
  | zero => have := j.isLt; omega
  | succ rows ih =>
    let i : Fin m := ⟨m - (rows + 1), by omega⟩
    let pos := column hM i
    let obs := fun p : Cell m M => (a p, b p)
    let s := (seekBlock pos width q).result obs
    have answer := crossing_answer ord hM i
    have block : s ≤ q ∧ s * width ≤ crossing a b i ∧ crossing a b i < (s + 1) * width :=
      seekBlock_result pos obs M (crossing a b i) width q answer positive valid (upper i le_rfl)
    let hi := min M ((s + 1) * width - 1)
    have hiLe : hi ≤ M := min_le_left _ _
    have hitLe : crossing a b i ≤ hi :=
      le_min (crossing_le a b i) (by have := block.2.2; omega)
    have size : hi - s * width + 1 ≤ 2 ^ fuel := by
      have ht := block.2.1
      have hh := block.2.2
      have cap : hi ≤ (s + 1) * width - 1 := min_le_right _ _
      have expand : (s + 1) * width = s * width + width := Nat.succ_mul _ _
      omega
    have found := bisect_result pos obs M (crossing a b i) answer fuel
      (s * width) hi block.2.1 hitLe hiLe size
    have small := (Nat.mul_le_mul_right width block.1).trans valid
    let tail : Query (Cell m M) Unit := scanRows hM width fuel rows (by omega) s
    have traceEq : (scanRows hM width fuel (rows + 1) atMost q).trace obs =
        (seekBlock pos width q).trace obs ++
          ((bisect pos fuel (s * width) hi).trace obs ++
            (pos (crossing a b i - 1) :: pos (crossing a b i) :: tail.trace obs)) := by
      rw [scanRows, Query.trace_bind]
      change _ ++ ((bisect pos fuel (s * width) hi).bind _).trace obs = _
      rw [Query.trace_bind, found]
      rfl
    dsimp only
    change column hM j (crossing a b j - 1) ∈
      (scanRows hM width fuel (rows + 1) atMost q).trace obs ∧
      column hM j (crossing a b j) ∈ (scanRows hM width fuel (rows + 1) atMost q).trace obs
    rw [traceEq]
    have place {p : Cell m M} (h : p ∈ pos (crossing a b i - 1) ::
        pos (crossing a b i) :: tail.trace obs) :
        p ∈ (seekBlock pos width q).trace obs ++
          ((bisect pos fuel (s * width) hi).trace obs ++
            (pos (crossing a b i - 1) :: pos (crossing a b i) :: tail.trace obs)) :=
      List.mem_append_right _ (List.mem_append_right _ h)
    by_cases eq : j = i
    · rw [eq]
      exact ⟨place (by simp [pos]), place (by simp [pos])⟩
    · have indexNe : j.val ≠ i.val := fun h => eq (Fin.ext h)
      have remaining : m - rows ≤ j.val := by
        have iv : i.val = m - (rows + 1) := rfl
        omega
      have nextUpper (k : Fin m) (krow : m - rows ≤ k.val) : crossing a b k < (s + 1) * width := by
        have ile : i ≤ k := by change m - (rows + 1) ≤ k.val; omega
        exact (crossing_mono ord ile).trans_lt block.2.2
      have later := ih (by omega) s small nextUpper remaining
      exact ⟨place (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ later.1)),
        place (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ later.2))⟩

private def replyMax (r : Reply) : ℕ := max r.1 r.2
private def output (rs : List Reply) : ℕ := ((rs.map replyMax).min?).getD 0

theorem upper {m M : ℕ} (hm : 0 < m) (fit : m ≤ M) :
    ∃ (ask : List Reply → Cell m M) (out : List Reply → ℕ),
      ∀ a b, Ordered a b →
        Optimum a b (out (history ask (fun p => (a p, b p)) (m * (Nat.clog 2 ((M + m - 1) / m) + 4)))) := by
  have hM : 0 < M := by omega
  let width := (M + m - 1) / m
  have cover : M ≤ m * width := by
    have div := Nat.div_add_mod (M + m - 1) m
    have mod := Nat.mod_lt (M + m - 1) hm
    dsimp [width]
    omega
  have positive : 0 < width := by
    apply Nat.pos_of_ne_zero
    intro zero
    simp [zero] at cover
    omega
  let fuel := Nat.clog 2 width
  let q := M / width
  let default : Cell m M := (⟨0, hm⟩, ⟨0, hM⟩)
  let t := scanRows hM width fuel m le_rfl q
  let budget := m * (fuel + 4)
  have qle : q ≤ m := Nat.div_le_of_le_mul (by rwa [Nat.mul_comm])
  have ok : t.Budget budget := by
    apply Query.budget_mono (scan_budget hM width fuel m le_rfl q)
    change m * (fuel + 3) + q ≤ m * (fuel + 4)
    exact (Nat.add_le_add_left qle _).trans_eq (by ring)
  have valid : q * width ≤ M := Nat.div_mul_le_self _ _
  have above : M < (q + 1) * width := (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_self q)
  refine ⟨t.askFrom default, output, ?_⟩
  intro a b ord
  let obs := fun p : Cell m M => (a p, b p)
  let rs := history (t.askFrom default) obs budget
  let vals := rs.map replyMax
  have notEmpty : vals ≠ [] := by
    intro nil
    have length := history_length (t.askFrom default) obs budget
    have eqLen := congrArg List.length nil
    change (rs.map replyMax).length = 0 at eqLen
    rw [List.length_map, length] at eqLen
    exact (Nat.ne_of_gt (Nat.mul_pos hm (by dsimp [fuel]; omega))) eqLen
  change Optimum a b ((vals.min?).getD 0)
  rw [List.min?_eq_some_min notEmpty]
  change Optimum a b (vals.min notEmpty)
  constructor
  · obtain ⟨r, hr, eq⟩ := List.mem_map.mp (List.min_mem notEmpty)
    obtain ⟨p, he⟩ := history_mem _ _ _ hr
    exact ⟨p, eq.symm.trans (congrArg replyMax he)⟩
  · intro p
    obtain ⟨j, side, smaller⟩ := row_candidate ord hM p
    have seen := scan_trace ord hM width fuel positive (Nat.le_pow_clog (by decide) width) m
      le_rfl q valid (fun i _ => (crossing_le a b i).trans_lt above) p.1 (by simp)
    have hc : column hM p.1 j ∈ t.trace obs := by
      rcases side with h | h
      · rw [h]
        exact seen.1
      · rw [h]
        exact seen.2
    have hr : obs (column hM p.1 j) ∈ rs := Query.trace_observed default obs ok hc
    have hv : replyMax (obs (column hM p.1 j)) ∈ vals := List.mem_map_of_mem hr
    exact (List.min_le_of_mem hv).trans smaller

end PEqualNP.Outside.L_lib_2718

namespace PEqualNP.Outside.L_lib_2718

noncomputable section
open scoped Classical

private def Down {m M : ℕ} (D : Cell m M → Prop) : Prop :=
  ∀ x y, x.1 ≤ y.1 → x.2 ≤ y.2 → D y → D x

private def indicator (p : Prop) : ℕ := if p then 1 else 0

private theorem indicator_le_one (p : Prop) : indicator p ≤ 1 := by
  by_cases p <;> simp [indicator, *]

private theorem indicator_mono {p q : Prop} (le : p → q) : indicator p ≤ indicator q := by
  by_cases hp : p
  · simp [indicator, hp, le hp]
  · simp [indicator, hp]

private theorem indicator_inj {p q : Prop} (e : indicator p = indicator q) : p ↔ q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [indicator, hp, hq] at e ⊢

private theorem ordered_down {m M : ℕ} {D E : Cell m M → Prop} (hd : Down D) (he : Down E) :
    Ordered (fun p => indicator (D p)) (fun p => indicator (¬E p)) :=
  fun x y hr hc => ⟨indicator_mono (hd x y hr hc), indicator_mono (mt (he x y hr hc))⟩

private def tails {M : ℕ} (s : Multiset (Fin (M + 1))) (c : ℕ) : ℕ :=
  s.countP fun t => c ≤ t.val

private def height {m M : ℕ} (s : Sym (Fin (M + 1)) m) (j : Fin M) : ℕ :=
  tails s.val (j.val + 1)

private theorem height_bound {m M : ℕ} (s : Sym (Fin (M + 1)) m) (j : Fin M) :
    height s j ≤ m :=
  (Multiset.countP_le_card _ _).trans_eq (Sym.card_coe (s := s))

private theorem tails_anti {M : ℕ} (s : Multiset (Fin (M + 1))) {c d : ℕ} (le : c ≤ d) :
    tails s d ≤ tails s c := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons v s ih =>
    simp only [tails, Multiset.countP_cons] at *
    by_cases h : d ≤ v.val
    · simp [h, le.trans h, ih]
    · simp only [h, ite_false, Nat.add_zero]
      exact ih.trans (Nat.le_add_right _ _)

private def diagram {m M : ℕ} (s : Sym (Fin (M + 1)) m) (p : Cell m M) : Prop :=
  p.1.val < height s p.2

private theorem diagram_down {m M : ℕ} (s : Sym (Fin (M + 1)) m) : Down (diagram s) := by
  intro x y hr hc inside
  exact lt_of_le_of_lt hr (inside.trans_le (tails_anti s.val (Nat.succ_le_succ hc)))

private theorem heights_eq {m M : ℕ} {s t : Sym (Fin (M + 1)) m}
    (same : ∀ p, diagram s p ↔ diagram t p) (j : Fin M) : height s j = height t j := by
  have bound {s t : Sym (Fin (M + 1)) m} (agree : ∀ p, diagram s p → diagram t p) :
      height s j ≤ height t j := by
    by_contra h
    have ht : height t j < height s j := Nat.lt_of_not_ge h
    let p : Cell m M := (⟨height t j, ht.trans_le (height_bound s j)⟩, j)
    exact (Nat.lt_irrefl _) (agree p ht)
  exact le_antisymm (bound (fun p => (same p).mp)) (bound (fun p => (same p).mpr))

private theorem tails_eq {m M : ℕ} {s t : Sym (Fin (M + 1)) m}
    (same : ∀ j, height s j = height t j) (c : ℕ) : tails s.val c = tails t.val c := by
  by_cases zero : c = 0
  · subst c
    have all (u : Sym (Fin (M + 1)) m) : tails u.val 0 = m := by
      exact (Multiset.countP_eq_card.mpr (fun _ _ => Nat.zero_le _)).trans (Sym.card_coe (s := u))
    exact (all s).trans (all t).symm
  by_cases exceeds : M < c
  · have none (u : Sym (Fin (M + 1)) m) : tails u.val c = 0 :=
      Multiset.countP_eq_zero.mpr fun v _ h => by have := v.isLt; omega
    exact (none s).trans (none t).symm
  let j : Fin M := ⟨c - 1, by omega⟩
  have e : j.val + 1 = c := by dsimp [j]; omega
  simpa only [height, e] using same j

private theorem tails_cons_count {M : ℕ} (s : Multiset (Fin (M + 1))) (v : Fin (M + 1)) :
    tails s v.val = s.count v + tails s (v.val + 1) := by
  induction s using Multiset.induction_on with
  | empty => simp [tails]
  | cons a s ih =>
    simp only [tails, Multiset.countP_cons, Multiset.count_cons] at *
    by_cases eq : v = a
    · subst a
      simp only [le_refl, ite_true, Nat.not_succ_le_self, ite_false, Nat.add_zero]
      omega
    · have different : v.val ≠ a.val := fun e => eq (Fin.ext e)
      by_cases above : v.val < a.val
      · simp only [eq, ite_false, Nat.add_zero, Nat.le_of_lt above, Nat.succ_le_of_lt above, ite_true]
        omega
      · have low : ¬v.val ≤ a.val := by omega
        have low' : ¬v.val + 1 ≤ a.val := by omega
        simp only [eq, low, low', ite_false, Nat.add_zero]
        exact ih

private theorem diagrams_injective {m M : ℕ} {s t : Sym (Fin (M + 1)) m}
    (same : ∀ p, diagram s p ↔ diagram t p) : s = t := by
  apply Sym.ext
  apply Multiset.ext'
  intro v
  have one := tails_cons_count (s : Multiset (Fin (M + 1))) v
  have two := tails_cons_count (t : Multiset (Fin (M + 1))) v
  have e := tails_eq (heights_eq same) v.val
  have e' := tails_eq (heights_eq same) (v.val + 1)
  have counts : s.val.count v + tails t.val (v.val + 1) =
      t.val.count v + tails t.val (v.val + 1) := calc
    _ = s.val.count v + tails s.val (v.val + 1) := congrArg (s.val.count v + ·) e'.symm
    _ = tails s.val v.val := one.symm
    _ = tails t.val v.val := e
    _ = _ := two
  exact Nat.add_right_cancel counts

private def diagonal {X : Type} (D : X → Prop) (p : X) : Reply :=
  (indicator (D p), indicator (¬D p))

private def hybrid {X : Type} (D E : X → Prop) (p : X) : Reply :=
  (indicator (D p ∧ E p), indicator (¬(D p ∨ E p)))

private theorem hybrid_transcript {X : Type} (ask : List Reply → X) (D E : X → Prop)
    (k : ℕ) (same : history ask (diagonal D) k = history ask (diagonal E) k) :
    history ask (hybrid D E) k = history ask (diagonal D) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [history_succ, history_succ] at same
    obtain ⟨answers, prior⟩ := List.cons.inj same
    let p := ask (history ask (diagonal D) k)
    have sameAnswer : diagonal D p = diagonal E p := by
      simpa only [p, prior] using answers
    have mem : D p ↔ E p := indicator_inj (congrArg Prod.fst sameAnswer)
    have h : hybrid D E p = diagonal D p := by
      by_cases hp : D p
      · simp [hybrid, diagonal, indicator, hp, mem.mp hp]
      · have he : ¬E p := mt mem.mpr hp
        simp [hybrid, diagonal, indicator, hp, he]
    rw [history_succ, history_succ, ih prior]
    change hybrid D E p :: _ = diagonal D p :: _
    rw [h]

private def code {X : Type} (ask : List Reply → X) (D : X → Prop) (k : ℕ) (i : Fin k) : Bool :=
  ((history ask (diagonal D) k)[i.val]'(by rw [history_length]; exact i.isLt)).1 == 1

private theorem code_recovers {X : Type} (ask : List Reply → X) (D E : X → Prop) (k : ℕ)
    (same : code ask D k = code ask E k) :
    history ask (diagonal D) k = history ask (diagonal E) k := by
  apply List.ext_getElem (by simp only [history_length])
  intro i hi hj
  let ix : Fin k := ⟨i, by simpa only [history_length] using hi⟩
  have e := congrFun same ix
  change (((history ask (diagonal D) k)[i]'hi).1 == 1) =
    (((history ask (diagonal E) k)[i]'hj).1 == 1) at e
  obtain ⟨x, ex⟩ := history_mem ask (diagonal D) k (List.getElem_mem hi)
  obtain ⟨y, ey⟩ := history_mem ask (diagonal E) k (List.getElem_mem hj)
  rw [ex, ey] at e ⊢
  by_cases hx : D x <;> by_cases hy : E y <;> simp [diagonal, indicator, hx, hy] at e ⊢

theorem lower {m M : ℕ} (k : ℕ) (ask : List Reply → Cell m M) (out : List Reply → ℕ)
    (correct : ∀ a b : Cell m M → ℕ, Ordered a b → (∀ p, a p ≤ 1 ∧ b p ≤ 1) →
      Optimum a b (out (history ask (fun p => (a p, b p)) k))) :
    (m + M).choose m ≤ 2 ^ k := by
  let encode := fun s : Sym (Fin (M + 1)) m => code ask (diagram s) k
  have injective : Function.Injective encode := by
    intro s t eq
    let D := diagram s
    let E := diagram t
    have common := code_recovers ask D E k eq
    have same := hybrid_transcript ask D E k common
    have answer : out (history ask (diagonal D) k) = 1 := by
      obtain ⟨p, val⟩ := (correct (fun p => indicator (D p)) (fun p => indicator (¬D p))
        (ordered_down (diagram_down s) (diagram_down s))
        (fun p => ⟨indicator_le_one _, indicator_le_one _⟩)).1
      change out (history ask (diagonal D) k) = max (indicator (D p)) (indicator (¬D p)) at val
      by_cases hp : D p <;> simpa [indicator, hp] using val
    have hd : Down (fun p => D p ∧ E p) := fun x y hr hc h =>
      ⟨diagram_down s x y hr hc h.1, diagram_down t x y hr hc h.2⟩
    have he : Down (fun p => D p ∨ E p) := fun x y hr hc h =>
      h.imp (diagram_down s x y hr hc) (diagram_down t x y hr hc)
    have test := (correct (fun p => indicator (D p ∧ E p)) (fun p => indicator (¬(D p ∨ E p)))
      (ordered_down hd he) (fun p => ⟨indicator_le_one _, indicator_le_one _⟩)).2
    apply diagrams_injective
    intro p
    change D p ↔ E p
    by_contra diff
    have zero : max (indicator (D p ∧ E p)) (indicator (¬(D p ∨ E p))) = 0 := by
      by_cases hp : D p <;> by_cases hq : E p <;> simp [hp, hq, indicator] at diff ⊢
    have impossible := test p
    change out (history ask (hybrid D E) k) ≤ _ at impossible
    rw [same, answer, zero] at impossible
    omega
  have card := Fintype.card_le_of_injective encode injective
  rw [Sym.card_sym_eq_choose] at card
  have sortSize : Fintype.card (Fin (M + 1)) + m - 1 = m + M := by simp; omega
  rw [sortSize] at card
  simpa using card

end
end PEqualNP.Outside.L_lib_2718

theorem PEqualNP.Outside.L_lib_2718 : (∀ m M : Nat, 0 < m → m ≤ M →
  let X := Fin m × Fin M
  let ordered := fun (a b : X → Nat) => ∀ x y : X, x.1 ≤ y.1 → x.2 ≤ y.2 →
    a y ≤ a x ∧ b x ≤ b y
  let run := fun (ask : List (Nat × Nat) → X) (a b : X → Nat) (k : Nat) =>
    Nat.rec ([] : List (Nat × Nat))
      (fun _ t => let p := ask t
                  (a p,b p) :: t) k
  let optimum := fun (a b : X → Nat) (v : Nat) =>
    (∃ p : X, v = max (a p) (b p)) ∧ ∀ p : X, v ≤ max (a p) (b p)
  let bound := m*(Nat.clog 2 ((M+m-1)/m)+4)
  (∃ (ask : List (Nat × Nat) → X) (out : List (Nat × Nat) → Nat),
    ∀ a b : X → Nat, ordered a b → optimum a b (out (run ask a b bound))) ∧
  (∀ (k : Nat) (ask : List (Nat × Nat) → X) (out : List (Nat × Nat) → Nat),
    (∀ a b : X → Nat, ordered a b → (∀ p, a p ≤ 1 ∧ b p ≤ 1) →
      optimum a b (out (run ask a b k))) → (m+M).choose m ≤ 2^k)) := by
  intro m M hm fit
  exact ⟨PEqualNP.Outside.L_lib_2718.upper hm fit, fun k ask out correct =>
    PEqualNP.Outside.L_lib_2718.lower k ask out correct⟩
