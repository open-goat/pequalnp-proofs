import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_898

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def run (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem run_append (gs gs' : List Gate) (w : List Bool) :
    run (gs ++ gs') w = run gs' (run gs w) := by
  simp [run, List.foldl_append]

theorem run_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, run gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [run], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : run (g :: gs) w
        = run gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_run (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := run_prefix gs w
  rw [ht]; simp [hl]

theorem getD_run (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (run gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := run_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

theorem getD_run_ge (gs : List Gate) (w : List Bool) (i : ℕ) (h : w.length + gs.length ≤ i) :
    (run gs w).getD i false = false := by
  rw [List.getD_eq_default]
  rw [length_run]; exact h

theorem run_gate (gs : List Gate) (w : List Bool) (t : ℕ) (ht : t < gs.length)
    (hin : ∀ i ∈ gs[t].inputs, i < w.length + t ∨ w.length + gs.length ≤ i) :
    (run gs w).getD (w.length + t) false
      = gs[t].op.eval (gs[t].inputs.map fun i => (run gs w).getD i false) := by
  have hsplit : gs = gs.take t ++ (gs[t] :: gs.drop (t + 1)) := by
    simp
  obtain ⟨P, hP⟩ : ∃ P, P = run (gs.take t) w := ⟨_, rfl⟩
  have lP : P.length = w.length + t := by
    rw [hP, length_run]; simp; omega
  obtain ⟨v, hv⟩ : ∃ v, v = gs[t].op.eval (gs[t].inputs.map fun i => P.getD i false) := ⟨_, rfl⟩
  have hW : run gs w = run (gs.drop (t + 1)) (P ++ [v]) := by
    conv_lhs => rw [hsplit]
    rw [run_append, ← hP, hv]; rfl
  have lP1 : (P ++ [v]).length = w.length + t + 1 := by simp [lP]
  have key : ∀ i ∈ gs[t].inputs, P.getD i false = (run gs w).getD i false := by
    intro i hi
    rcases hin i hi with h | h
    · rw [hW, getD_run (gs.drop (t + 1)) (P ++ [v]) i (by rw [lP1]; omega),
        List.getD_append P [v] false i (by omega)]
    · rw [getD_run_ge gs w i h, List.getD_eq_default _ _ (by omega)]
  rw [← List.map_congr_left key, ← hv]
  rw [hW, getD_run (gs.drop (t + 1)) (P ++ [v]) _ (by rw [lP1]; omega), ← lP]
  simp

def cellW (n m B r j : ℕ) : ℕ := if r = 0 then B else m + 2 * ((r - 1) * n + j) + 1

def dpGate (n m B t : ℕ) : Gate :=
  if t % 2 = 0 then
    ⟨GateOp.and, [if t / 2 % n = 0 then t / 2 / n else cellW n m B (t / 2 / n) (t / 2 % n - 1),
      t / 2 / n]⟩
  else ⟨GateOp.or, [cellW n m B (t / 2 / n) (t / 2 % n), m + t - 1]⟩

theorem qdiv (n r j : ℕ) (hj : j < n) : (r * n + j) / n = r := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj]; simp

theorem qmod (n r j : ℕ) (hj : j < n) : (r * n + j) % n = j := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem dpGate_and (n m B r j : ℕ) (hj : j < n) :
    dpGate n m B (2 * (r * n + j)) =
      ⟨GateOp.and, [if j = 0 then r else cellW n m B r (j - 1), r]⟩ := by
  have h1 : 2 * (r * n + j) % 2 = 0 := by omega
  have h2 : 2 * (r * n + j) / 2 = r * n + j := by omega
  simp only [dpGate, h1, h2, qdiv n r j hj, qmod n r j hj, ite_true]

theorem dpGate_or (n m B r j : ℕ) (hj : j < n) :
    dpGate n m B (2 * (r * n + j) + 1) =
      ⟨GateOp.or, [cellW n m B r j, m + 2 * (r * n + j)]⟩ := by
  have h1 : (2 * (r * n + j) + 1) % 2 = 1 := by omega
  have h2 : (2 * (r * n + j) + 1) / 2 = r * n + j := by omega
  have h3 : m + (2 * (r * n + j) + 1) - 1 = m + 2 * (r * n + j) := by omega
  simp only [dpGate, h1, h2, qdiv n r j hj, qmod n r j hj, h3]
  simp

def cnt (W : ℕ → Bool) (k : ℕ) : ℕ := ∑ l ∈ Finset.range k, if W l = true then 1 else 0

theorem dp_sem (n m B : ℕ) (W : ℕ → Bool) (hB : W B = false)
    (hgate : ∀ t, t < 2 * (n * n) →
      W (m + t) = (dpGate n m B t).op.eval ((dpGate n m B t).inputs.map W)) :
    ∀ r, r < n → ∀ j, j < n → W (m + 2 * (r * n + j) + 1) = decide (j + 1 ≤ cnt W (r + 1)) := by
  intro r
  induction r with
  | zero =>
    intro hr j hj
    have hlt : ∀ j', j' < n → 2 * (0 * n + j') + 1 < 2 * (n * n) := by
      intro j' hj'; have : 1 * n ≤ n * n := Nat.mul_le_mul_right n (by omega); simp; omega
    have ho := hgate _ (hlt j hj)
    rw [dpGate_or n m B 0 j hj] at ho
    have ha := hgate (2 * (0 * n + j)) (by have := hlt j hj; omega)
    rw [dpGate_and n m B 0 j hj] at ha
    rw [← Nat.add_assoc] at ho
    rw [ho]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
      List.all_cons, List.all_nil, Bool.or_false, Bool.and_true, id] at ho ha ⊢
    rw [ha]
    have hc1 : cnt W (0 + 1) = if W 0 = true then 1 else 0 := by
      rw [cnt, Finset.sum_range_one]
    rw [hc1]
    simp only [cellW, ite_true, hB, Bool.false_or]
    by_cases hj0 : j = 0
    · subst hj0; cases h0 : W 0 <;> simp [h0]
    · simp only [hj0, ite_false, hB, Bool.false_and]
      cases h0 : W 0 <;> simp <;> omega
  | succ r ih =>
    intro hr j hj
    have hlt : ∀ j', j' < n → 2 * ((r + 1) * n + j') + 1 < 2 * (n * n) := by
      intro j' hj'
      have : (r + 2) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
      have : (r + 2) * n = (r + 1) * n + n := by ring
      omega
    have ho := hgate _ (hlt j hj)
    rw [dpGate_or n m B (r + 1) j hj] at ho
    have ha := hgate (2 * ((r + 1) * n + j)) (by have := hlt j hj; omega)
    rw [dpGate_and n m B (r + 1) j hj] at ha
    rw [← Nat.add_assoc] at ho
    rw [ho]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
      List.all_cons, List.all_nil, Bool.or_false, Bool.and_true, id] at ho ha ⊢
    rw [ha]
    have hc : cnt W (r + 1 + 1) = cnt W (r + 1) + if W (r + 1) = true then 1 else 0 := by
      simp only [cnt]; rw [Finset.sum_range_succ]
    have e1 : W (cellW n m B (r + 1) j) = decide (j + 1 ≤ cnt W (r + 1)) := by
      simp only [cellW, Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false]
      exact ih (by omega) j hj
    rw [e1, hc]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [ite_true]
      cases W (r + 1) <;> simp
    · simp only [hj0, ite_false]
      have e2 : W (cellW n m B (r + 1) (j - 1)) = decide (j - 1 + 1 ≤ cnt W (r + 1)) := by
        simp only [cellW, Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false]
        exact ih (by omega) (j - 1) (by omega)
      rw [e2]
      have : j - 1 + 1 = j := by omega
      rw [this]
      cases W (r + 1) <;> simp <;> omega

theorem cell_lt (n m B r j' j : ℕ) (hj' : j' ≤ j) (hj : j < n) :
    cellW n m B r j' < m + 2 * (r * n + j) ∨ cellW n m B r j' = B := by
  unfold cellW
  rcases r with _ | r'
  · right; simp
  · left
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    have : (r' + 1) * n = r' * n + n := by ring
    omega

theorem cell_last (n m B k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ n) :
    cellW n m B n (k - 1) < m + 2 * (n * n) := by
  unfold cellW
  rcases n with _ | n'
  · omega
  · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    have : (n' + 1) * (n' + 1) = n' * (n' + 1) + (n' + 1) := by ring
    omega

theorem dpGate_inputs (n m B t : ℕ) (hm : n ≤ m) (ht : t < 2 * (n * n)) :
    ∀ i ∈ (dpGate n m B t).inputs, i < m + t ∨ i = B := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at ht
    · exact h
  set q := t / 2 with hq
  set r := q / n with hr
  set j := q % n with hjdef
  have hj : j < n := Nat.mod_lt _ hn
  have hqe : q = r * n + j := by rw [hr, hjdef, Nat.mul_comm]; exact (Nat.div_add_mod q n).symm
  have hrn : r < n := by
    by_contra hc
    have : n * n ≤ r * n := Nat.mul_le_mul_right n (by omega)
    omega
  have hcell : ∀ j', j' < n → j' ≤ j → cellW n m B r j' < m + 2 * (r * n + j) ∨ cellW n m B r j' = B :=
    fun j' _ hj' => cell_lt n m B r j' j hj' hj
  rcases Nat.mod_two_eq_zero_or_one t with h2 | h2
  · have ht' : t = 2 * (r * n + j) := by omega
    rw [ht', dpGate_and n m B r j hj]
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with hi | hi
    · subst hi
      by_cases hj0 : j = 0
      · simp only [hj0, ite_true]; left; have : r ≤ r * n := Nat.le_mul_of_pos_right r hn; omega
      · simp only [hj0, ite_false]
        rcases hcell (j - 1) (by omega) (by omega) with h | h
        · left; omega
        · right; exact h
    · subst hi; left; omega
  · have ht' : t = 2 * (r * n + j) + 1 := by omega
    rw [ht', dpGate_or n m B r j hj]
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with hi | hi
    · subst hi
      rcases hcell j hj le_rfl with h | h
      · left; omega
      · right; exact h
    · subst hi; left; omega

theorem dpGate_ok (n m B t : ℕ) :
    (dpGate n m B t).op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      (dpGate n m B t).inputs.length ≤ 2 := by
  unfold dpGate
  split_ifs <;> simp

def gfun (n e w : ℕ) (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : Bool :=
  (decide (e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card) && f x) ||
    decide (e + w + 1 ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card)

theorem card_le_of_le {n : ℕ} (x y : Fin n → Bool) (hxy : ∀ i : Fin n, x i = true → y i = true) :
    (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤
      (Finset.univ.filter (fun i : Fin n => y i = true)).card := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hxy i hi

def circ (n e w : ℕ) (Cf : Circuit) : Circuit :=
  let m := n + Cf.gates.length
  let B := m + 2 * (n * n) + 2
  let o := if Cf.output < m then Cf.output else B
  let eW := if e = 0 then o else if e ≤ n then cellW n m B n (e - 1) else B
  let uW := if e + w + 1 ≤ n then cellW n m B n (e + w) else B
  { gates := Cf.gates ++ (List.ofFn (fun t : Fin (2 * (n * n)) => dpGate n m B t) ++
      [⟨GateOp.and, [eW, o]⟩, ⟨GateOp.or, [m + 2 * (n * n), uW]⟩])
    output := m + 2 * (n * n) + 1 }

theorem circ_eval (n e w : ℕ) (f : (Fin n → Bool) → Bool) (Cf : Circuit)
    (hCf : ∀ x : Fin n → Bool, Cf.eval (List.ofFn x) = f x) (x : Fin n → Bool) :
    (circ n e w Cf).eval (List.ofFn x) = gfun n e w f x := by
  set L := Cf.gates.length with hL
  set m := n + L with hm
  set B := m + 2 * (n * n) + 2 with hBdef
  set o := if Cf.output < m then Cf.output else B with ho
  set eW := if e = 0 then o else if e ≤ n then cellW n m B n (e - 1) else B with heW
  set uW := if e + w + 1 ≤ n then cellW n m B n (e + w) else B with huW
  set dp := List.ofFn (fun t : Fin (2 * (n * n)) => dpGate n m B t) with hdp
  set fin2 : List Gate := [⟨GateOp.and, [eW, o]⟩, ⟨GateOp.or, [m + 2 * (n * n), uW]⟩] with hfin2
  set gs := Cf.gates ++ (dp ++ fin2) with hgs
  have hcirc : circ n e w Cf = ⟨gs, m + 2 * (n * n) + 1⟩ := rfl
  have lgs : gs.length = L + 2 * (n * n) + 2 := by
    simp [hgs, hdp, hfin2, hL]; omega
  set W := run gs (List.ofFn x) with hW
  have lx : (List.ofFn x).length = n := by simp
  set V : ℕ → Bool := fun i => W.getD i false with hV

  have hin : ∀ l : Fin n, V l = x l := by
    intro l
    simp only [hV, hW]
    rw [getD_run _ _ _ (by simp)]
    simp
  have hB : V B = false := by
    simp only [hV, hW]; exact getD_run_ge _ _ _ (by rw [lx, lgs]; omega)

  have hgsW : W = run (dp ++ fin2) (run Cf.gates (List.ofFn x)) := by
    rw [hW, hgs, run_append]
  have lCf : (run Cf.gates (List.ofFn x)).length = m := by rw [length_run, lx]
  have hof : V o = f x := by
    rw [← hCf x]
    simp only [Circuit.eval, Circuit.wires]
    by_cases hc : Cf.output < m
    · simp only [ho, hc, ite_true, hV]
      rw [hgsW, getD_run _ _ _ (by rw [lCf]; exact hc)]
      rfl
    · simp only [ho, hc, ite_false]
      rw [hB]
      symm
      have : run Cf.gates (List.ofFn x) = List.foldl
          (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (List.ofFn x)
          Cf.gates := rfl
      rw [← this]
      exact List.getD_eq_default _ _ (by rw [lCf]; omega)

  have hgate : ∀ t, ∀ (ht : t < gs.length), L ≤ t →
      (∀ i ∈ gs[t].inputs, i < n + t ∨ i = B) →
      V (n + t) = gs[t].op.eval (gs[t].inputs.map V) := by
    intro t ht _ hi
    have := run_gate gs (List.ofFn x) t ht (by
      intro i hi'
      rcases hi i hi' with h | h
      · left; rw [lx]; exact h
      · right; rw [lx, lgs, h]; omega)
    rw [lx] at this
    simp only [hV]
    rw [← hW] at this
    exact this
  have hdpGate : ∀ t, t < 2 * (n * n) →
      V (m + t) = (dpGate n m B t).op.eval ((dpGate n m B t).inputs.map V) := by
    intro t ht
    have hlt : L + t < gs.length := by rw [lgs]; omega
    have hget : gs[L + t] = dpGate n m B t := by
      simp only [hgs]
      rw [List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left, ← hL]
      rw [List.getElem_append_left (by simp [hdp]; omega)]
      simp [hdp]
    have := hgate (L + t) hlt (by omega) (by
      rw [hget]
      intro i hi
      rcases dpGate_inputs n m B t (by omega) ht i hi with h | h
      · left; omega
      · right; exact h)
    rw [hget] at this
    rw [show m + t = n + (L + t) by omega, this]
  have hsem := dp_sem n m B V hB hdpGate

  set c := (Finset.univ.filter (fun i : Fin n => x i = true)).card with hc
  have hcnt : cnt V n = c := by
    rw [hc, Finset.card_filter, cnt]
    rw [← Fin.sum_univ_eq_sum_range (fun l => if V l = true then 1 else 0) n]
    apply Finset.sum_congr rfl
    intro l _
    rw [hin l]
  have hcn : c ≤ n := by
    rw [hc]; exact le_trans (Finset.card_le_univ _) (by simp)
  have hcol : ∀ k, 1 ≤ k → k ≤ n → V (cellW n m B n (k - 1)) = decide (k ≤ c) := by
    intro k hk1 hkn
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [cellW, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [hsem n' (by omega) (k - 1) (by omega), hcnt]
    congr 1
    apply propext; omega
  have hlast : ∀ k, 1 ≤ k → k ≤ n → cellW n m B n (k - 1) < m + 2 * (n * n) :=
    fun k h1 h2 => cell_last n m B k h1 h2
  have heV : (V eW && V o) = (decide (e ≤ c) && f x) := by
    by_cases he0 : e = 0
    · simp only [heW, he0, ite_true, hof]; simp
    · by_cases hen : e ≤ n
      · simp only [heW, he0, hen, ite_false, ite_true]
        rw [hcol e (by omega) hen, hof]
      · simp only [heW, he0, hen, ite_false]
        rw [hB]
        have : ¬ e ≤ c := by omega
        simp [this]
  have huV : V uW = decide (e + w + 1 ≤ c) := by
    by_cases hun : e + w + 1 ≤ n
    · simp only [huW, hun, ite_true]
      have := hcol (e + w + 1) (by omega) hun
      simpa using this
    · simp only [huW, hun, ite_false]
      rw [hB]
      have : ¬ e + w + 1 ≤ c := by omega
      simp [this]
  have ho_in : o < m ∨ o = B := by
    by_cases hc' : Cf.output < m
    · left; simp only [ho, hc', ite_true]
    · right; simp only [ho, hc', ite_false]
  have heW_in : eW < m + 2 * (n * n) ∨ eW = B := by
    by_cases he0 : e = 0
    · simp only [heW, he0, ite_true]
      rcases ho_in with h | h
      · left; omega
      · right; exact h
    · by_cases hen : e ≤ n
      · left; simp only [heW, he0, hen, ite_false, ite_true]; exact hlast e (by omega) hen
      · right; simp only [heW, he0, hen, ite_false]
  have huW_in : uW < m + 2 * (n * n) ∨ uW = B := by
    by_cases hun : e + w + 1 ≤ n
    · left; simp only [huW, hun, ite_true]
      have := hlast (e + w + 1) (by omega) hun
      simpa using this
    · right; simp only [huW, hun, ite_false]
  have hA : V (m + 2 * (n * n)) = (V eW && V o) := by
    have hget : gs[L + 2 * (n * n)]'(by rw [lgs]; omega) = ⟨GateOp.and, [eW, o]⟩ := by
      simp only [hgs]
      rw [List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left, ← hL]
      rw [List.getElem_append_right (by simp [hdp])]
      simp [hdp, hfin2]
    have := hgate (L + 2 * (n * n)) (by rw [lgs]; omega) (by omega) (by
      rw [hget]
      intro i hi
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
      rcases hi with hi | hi
      · subst hi; rcases heW_in with h | h
        · left; omega
        · right; exact h
      · subst hi; rcases ho_in with h | h
        · left; omega
        · right; exact h)
    rw [hget] at this
    rw [show m + 2 * (n * n) = n + (L + 2 * (n * n)) by omega, this]
    simp [GateOp.eval]
  have hO : V (m + 2 * (n * n) + 1) = (V (m + 2 * (n * n)) || V uW) := by
    have hget : gs[L + 2 * (n * n) + 1]'(by rw [lgs]; omega) = ⟨GateOp.or, [m + 2 * (n * n), uW]⟩ := by
      simp only [hgs]
      rw [List.getElem_append_right (by omega)]
      rw [List.getElem_append_right (by simp [hdp]; omega)]
      simp only [hdp, hfin2, List.length_ofFn]
      have : L + 2 * (n * n) + 1 - Cf.gates.length - 2 * (n * n) = 1 := by omega
      simp [this]
    have := hgate (L + 2 * (n * n) + 1) (by rw [lgs]; omega) (by omega) (by
      rw [hget]
      intro i hi
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
      rcases hi with hi | hi
      · subst hi; left; omega
      · subst hi; rcases huW_in with h | h
        · left; omega
        · right; exact h)
    rw [hget] at this
    rw [show m + 2 * (n * n) + 1 = n + (L + 2 * (n * n) + 1) by omega, this]
    simp [GateOp.eval]
  rw [hcirc]
  show W.getD (m + 2 * (n * n) + 1) false = _
  show V (m + 2 * (n * n) + 1) = _
  rw [hO, hA, heV, huV, gfun]

theorem circ_ok (n e w : ℕ) (Cf : Circuit) (h : FanInTwo Cf) : FanInTwo (circ n e w Cf) := by
  intro g hg
  simp only [circ, List.mem_append, List.mem_ofFn, List.mem_cons, List.mem_nil_iff,
    or_false] at hg
  rcases hg with hg | (⟨t, rfl⟩ | hg | hg)
  · exact h g hg
  · exact dpGate_ok _ _ _ _
  · subst hg; simp
  · subst hg; simp

theorem circ_size (n e w : ℕ) (Cf : Circuit) :
    (circ n e w Cf).size = Cf.size + 2 * (n * n) + 2 := by
  simp [circ, Circuit.size]; omega

theorem gfun_mono (n e w : ℕ) (f : (Fin n → Bool) → Bool)
    (hf : ∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) →
      e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
      (Finset.univ.filter (fun i : Fin n => y i = true)).card ≤ e + w →
      f x = true → f y = true)
    (x y : Fin n → Bool) (hxy : ∀ i : Fin n, x i = true → y i = true)
    (hg : gfun n e w f x = true) : gfun n e w f y = true := by
  have hc := card_le_of_le x y hxy
  simp only [gfun, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg ⊢
  rcases hg with ⟨h1, h2⟩ | h3
  · by_cases hy : e + w + 1 ≤ (Finset.univ.filter (fun i : Fin n => y i = true)).card
    · right; exact hy
    · left; exact ⟨by omega, hf x y hxy h1 (by omega) h2⟩
  · right; omega

end PEqualNP.Outside.L_clb_898

theorem PEqualNP.Outside.L_clb_898 : ∀ (n s e w : ℕ) (f : (Fin n → Bool) → Bool),
  (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) →
    e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
    (Finset.univ.filter (fun i : Fin n => y i = true)).card ≤ e + w →
    f x = true → f y = true) →
  PEqualNP.MetaComplexity.HasCircuitSize n f s →
  ∃ g : (Fin n → Bool) → Bool,
    (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) → g x = true → g y = true) ∧
    PEqualNP.MetaComplexity.HasCircuitSize n g (s + 2 * n ^ 2 + 2) ∧
    ∀ x : Fin n → Bool,
      e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
      (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ e + w →
      g x = f x := by
  intro n s e w f hf hs
  obtain ⟨Cf, hok, hsz, hev⟩ := hs
  refine ⟨PEqualNP.Outside.L_clb_898.gfun n e w f,
    PEqualNP.Outside.L_clb_898.gfun_mono n e w f hf, ?_, ?_⟩
  · refine ⟨PEqualNP.Outside.L_clb_898.circ n e w Cf,
      PEqualNP.Outside.L_clb_898.circ_ok n e w Cf hok, ?_,
      PEqualNP.Outside.L_clb_898.circ_eval n e w f Cf hev⟩
    rw [PEqualNP.Outside.L_clb_898.circ_size]
    rw [sq]; omega
  · intro x h1 h2
    have h3 : ¬ e + w + 1 ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card := by omega
    simp [PEqualNP.Outside.L_clb_898.gfun, h1, h3]
