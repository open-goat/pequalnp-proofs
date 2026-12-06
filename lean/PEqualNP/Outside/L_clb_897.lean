import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_897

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

theorem run_gate' (gs : List Gate) (w : List Bool) (t : ℕ) (ht : t < gs.length) :
    (run gs w).getD (w.length + t) false
      = gs[t].op.eval (gs[t].inputs.map fun i =>
          if i < w.length + t then (run gs w).getD i false else false) := by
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
  have key : ∀ i ∈ gs[t].inputs, P.getD i false =
      (if i < w.length + t then (run gs w).getD i false else false) := by
    intro i _
    split_ifs with h
    · rw [hW, getD_run (gs.drop (t + 1)) (P ++ [v]) i (by rw [lP1]; omega),
        List.getD_append P [v] false i (by omega)]
    · rw [List.getD_eq_default _ _ (by omega)]
  rw [← List.map_congr_left key, ← hv]
  rw [hW, getD_run (gs.drop (t + 1)) (P ++ [v]) _ (by rw [lP1]; omega), ← lP]
  simp

theorem run_gate (gs : List Gate) (w : List Bool) (t : ℕ) (ht : t < gs.length)
    (hin : ∀ i ∈ gs[t].inputs, i < w.length + t ∨ w.length + gs.length ≤ i) :
    (run gs w).getD (w.length + t) false
      = gs[t].op.eval (gs[t].inputs.map fun i => (run gs w).getD i false) := by
  rw [run_gate' gs w t ht]
  congr 1
  apply List.map_congr_left
  intro i hi
  split_ifs with h
  · rfl
  · rcases hin i hi with h' | h'
    · omega
    · rw [getD_run_ge gs w i h']

structure Prm where
  n : ℕ
  Pn : Finset ℕ
  Ls : List (Finset ℕ)
  Pl : List ℕ
  Cg : List Gate
  o : ℕ
  z : Bool
  c : ℕ

namespace Prm
variable (R : Prm)

def sc : ℕ := R.Cg.length
def p : ℕ := R.Pl.length
def K : ℕ := 2 * R.sc + R.p + 1
def TH : ℕ := R.n * ((R.n - 1) * (2 * R.c))
def N : ℕ := 1 + R.TH + R.Ls.length * R.K
def D : ℕ := R.n + R.N
def TR : ℕ := R.n

def cellOut (i ρ k : ℕ) : ℕ := R.n + 1 + (2 * ((i * (R.n - 1) + ρ) * R.c + k) + 1)
def prev (i ρ k : ℕ) : ℕ := if ρ = 0 then (if R.z then R.TR else R.D) else R.cellOut i (ρ - 1) k
def left (i ρ k : ℕ) : ℕ := if k = 0 then (if R.z then R.D else R.TR) else R.prev i ρ (k - 1)
def rowIdx (i ρ : ℕ) : ℕ := if ρ < i then ρ else ρ + 1
def uW (i ρ : ℕ) : ℕ := if rowIdx i ρ ∈ R.Pn then (if R.z then R.TR else R.D) else rowIdx i ρ
def negW (i : ℕ) : ℕ := R.left i (R.n - 1) R.c

def bb (β : ℕ) : ℕ := R.n + 1 + R.TH + β * R.K
def S (β : ℕ) : Finset ℕ := R.Ls.getD β ∅
def railP (β tc i : ℕ) : ℕ :=
  if i < R.n then (if i ∈ R.Pn then (if i ∈ R.S β then R.TR else R.D) else i)
  else if i < R.n + tc then R.bb β + 2 * (i - R.n) else R.D
def railN (β tc i : ℕ) : ℕ :=
  if i < R.n then (if i ∈ R.Pn then (if i ∈ R.S β then R.D else R.TR) else R.negW i)
  else if i < R.n + tc then R.bb β + 2 * (i - R.n) + 1 else R.TR
def chainW (β k : ℕ) : ℕ := if k = 0 then R.railP β R.sc R.o else R.bb β + 2 * R.sc + (k - 1)
def lit (β k : ℕ) : ℕ := if R.Pl.getD k 0 ∈ R.S β then R.Pl.getD k 0 else R.TR
def accW (β : ℕ) : ℕ := if β = 0 then R.D else R.bb β - 1

def railGate (β tc : ℕ) (g : Gate) (e : ℕ) : Gate :=
  match g.op with
  | GateOp.and => if e = 0 then ⟨GateOp.and, g.inputs.map (R.railP β tc)⟩
      else ⟨GateOp.or, g.inputs.map (R.railN β tc)⟩
  | GateOp.or => if e = 0 then ⟨GateOp.or, g.inputs.map (R.railP β tc)⟩
      else ⟨GateOp.and, g.inputs.map (R.railN β tc)⟩
  | GateOp.not =>
      match g.inputs with
      | [] => if e = 0 then ⟨GateOp.and, []⟩ else ⟨GateOp.or, []⟩
      | h :: _ => if e = 0 then ⟨GateOp.or, [R.railN β tc h]⟩ else ⟨GateOp.or, [R.railP β tc h]⟩
  | _ => ⟨GateOp.and, []⟩

def dflt : Gate := ⟨GateOp.and, []⟩

def thGate (u : ℕ) : Gate :=
  let k := (u / 2) % R.c
  let ρ := (u / 2 / R.c) % (R.n - 1)
  let i := (u / 2 / R.c) / (R.n - 1)
  if u % 2 = 0 then ⟨GateOp.and, [R.uW i ρ, if R.z then R.prev i ρ k else R.left i ρ k]⟩
  else ⟨GateOp.or, [if R.z then R.left i ρ k else R.prev i ρ k, R.n + u]⟩

def blkGate (v : ℕ) : Gate :=
  let β := v / R.K
  let w := v % R.K
  if w < 2 * R.sc then R.railGate β (w / 2) (R.Cg.getD (w / 2) dflt) (w % 2)
  else if w < 2 * R.sc + R.p then ⟨GateOp.and, [R.chainW β (w - 2 * R.sc), R.lit β (w - 2 * R.sc)]⟩
  else ⟨GateOp.or, [R.accW β, R.chainW β R.p]⟩

def G (t : ℕ) : Gate :=
  if t = 0 then ⟨GateOp.and, []⟩
  else if t - 1 < R.TH then R.thGate (t - 1) else R.blkGate (t - 1 - R.TH)

def circ : Circuit := ⟨(List.range R.N).map R.G, R.n + R.N - 1⟩

theorem dm (X c k : ℕ) (h : k < c) : (X * c + k) / c = X := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h]; simp

theorem mm (X c k : ℕ) (h : k < c) : (X * c + k) % c = k := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

theorem G_th (i ρ k e : ℕ) (hi : i < R.n) (hρ : ρ < R.n - 1) (hk : k < R.c) (he : e < 2) :
    R.G (1 + (2 * ((i * (R.n - 1) + ρ) * R.c + k) + e)) =
      if e = 0 then ⟨GateOp.and, [R.uW i ρ, if R.z then R.prev i ρ k else R.left i ρ k]⟩
      else ⟨GateOp.or, [if R.z then R.left i ρ k else R.prev i ρ k,
        R.n + (2 * ((i * (R.n - 1) + ρ) * R.c + k) + e)]⟩ := by
  have hlt : 2 * ((i * (R.n - 1) + ρ) * R.c + k) + e < R.TH := by
    have h1 : (i * (R.n - 1) + ρ) * R.c + k < (i * (R.n - 1) + ρ + 1) * R.c := by
      rw [Nat.add_mul (i * (R.n - 1) + ρ) 1 R.c]; omega
    have h2 : (i * (R.n - 1) + ρ + 1) * R.c ≤ (i + 1) * (R.n - 1) * R.c := by
      apply Nat.mul_le_mul_right; rw [Nat.add_mul i 1]; omega
    have h3 : (i + 1) * (R.n - 1) * R.c ≤ R.n * (R.n - 1) * R.c := by
      apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; omega
    have h4 : R.TH = 2 * (R.n * (R.n - 1) * R.c) := by unfold TH; ring
    omega
  unfold G
  simp only [Nat.add_sub_cancel_left, show 1 + (2 * ((i * (R.n - 1) + ρ) * R.c + k) + e) ≠ 0 by omega,
    ite_false, hlt, ite_true, thGate]
  have q1 : (2 * ((i * (R.n - 1) + ρ) * R.c + k) + e) / 2 = (i * (R.n - 1) + ρ) * R.c + k := by omega
  have q2 : (2 * ((i * (R.n - 1) + ρ) * R.c + k) + e) % 2 = e := by omega
  rw [q1, q2, dm _ _ _ hk, mm _ _ _ hk, mm _ _ _ hρ, dm _ _ _ hρ]

theorem G_blk (β w : ℕ) (hβ : β < R.Ls.length) (hw : w < R.K) :
    R.G (1 + R.TH + (β * R.K + w)) =
      if w < 2 * R.sc then R.railGate β (w / 2) (R.Cg.getD (w / 2) dflt) (w % 2)
      else if w < 2 * R.sc + R.p then ⟨GateOp.and, [R.chainW β (w - 2 * R.sc), R.lit β (w - 2 * R.sc)]⟩
      else ⟨GateOp.or, [R.accW β, R.chainW β R.p]⟩ := by
  unfold G
  simp only [show 1 + R.TH + (β * R.K + w) ≠ 0 by omega, ite_false,
    show ¬ (1 + R.TH + (β * R.K + w) - 1 < R.TH) by omega,
    show 1 + R.TH + (β * R.K + w) - 1 - R.TH = β * R.K + w by omega, blkGate]
  rw [dm _ _ _ hw, mm _ _ _ hw]

theorem th_decode (u : ℕ) (hu : u < R.TH) : ∃ i ρ k e, i < R.n ∧ ρ < R.n - 1 ∧ k < R.c ∧ e < 2 ∧
    u = 2 * ((i * (R.n - 1) + ρ) * R.c + k) + e := by
  have hc : 0 < R.c := by
    rcases Nat.eq_zero_or_pos R.c with h | h
    · simp [TH, h] at hu
    · exact h
  have hn : 0 < R.n - 1 := by
    rcases Nat.eq_zero_or_pos (R.n - 1) with h | h
    · simp [TH, h] at hu
    · exact h
  have h4 : R.TH = 2 * (R.n * (R.n - 1) * R.c) := by unfold TH; ring
  refine ⟨u / 2 / R.c / (R.n - 1), u / 2 / R.c % (R.n - 1), u / 2 % R.c, u % 2, ?_, Nat.mod_lt _ hn,
    Nat.mod_lt _ hc, Nat.mod_lt _ (by omega), ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hn, Nat.div_lt_iff_lt_mul hc, Nat.div_lt_iff_lt_mul (by omega)]
    rw [h4] at hu; linarith
  · have e1 := Nat.div_add_mod (u / 2 / R.c) (R.n - 1)
    have e2 := Nat.div_add_mod (u / 2) R.c
    have e3 := Nat.div_add_mod u 2
    rw [Nat.mul_comm (u / 2 / R.c / (R.n - 1)), e1, Nat.mul_comm (u / 2 / R.c), e2]
    omega

theorem blk_decode (v : ℕ) (hv : v < R.Ls.length * R.K) : ∃ β w, β < R.Ls.length ∧ w < R.K ∧
    v = β * R.K + w := by
  have hK : 0 < R.K := by unfold K; omega
  refine ⟨v / R.K, v % R.K, ?_, Nat.mod_lt _ hK, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hK]; exact hv
  · have := Nat.div_add_mod v R.K; rw [Nat.mul_comm] at this; omega

theorem prev_lt (i ρ k : ℕ) (hk : k < R.c) :
    R.prev i ρ k = R.TR ∨ R.prev i ρ k = R.D ∨
      R.prev i ρ k < R.n + 1 + 2 * ((i * (R.n - 1) + ρ) * R.c) := by
  unfold prev
  by_cases h : ρ = 0
  · simp only [h, ite_true]; cases R.z <;> simp
  · simp only [h, ite_false]
    right; right
    unfold cellOut
    obtain ⟨ρ', rfl⟩ : ∃ ρ', ρ = ρ' + 1 := ⟨ρ - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have : (i * (R.n - 1) + (ρ' + 1)) * R.c = (i * (R.n - 1) + ρ') * R.c + R.c := by ring
    omega

theorem left_lt (i ρ k : ℕ) (hk : k ≤ R.c) :
    R.left i ρ k = R.TR ∨ R.left i ρ k = R.D ∨
      R.left i ρ k < R.n + 1 + 2 * ((i * (R.n - 1) + ρ) * R.c) := by
  unfold left
  by_cases h : k = 0
  · simp only [h, ite_true]; cases R.z <;> simp
  · simp only [h, ite_false]; exact R.prev_lt i ρ (k - 1) (by omega)

theorem negW_lt (i : ℕ) (hi : i < R.n) :
    R.negW i = R.TR ∨ R.negW i = R.D ∨ R.negW i < R.n + 1 + R.TH := by
  rcases R.left_lt i (R.n - 1) R.c le_rfl with h | h | h
  · left; exact h
  · right; left; exact h
  · right; right; unfold negW
    have : (i * (R.n - 1) + (R.n - 1)) * R.c ≤ R.n * (R.n - 1) * R.c := by
      apply Nat.mul_le_mul_right
      have : i * (R.n - 1) + (R.n - 1) = (i + 1) * (R.n - 1) := by ring
      rw [this]; apply Nat.mul_le_mul_right; omega
    have h4 : R.TH = 2 * (R.n * (R.n - 1) * R.c) := by unfold TH; ring
    omega

theorem TR_lt : R.TR < R.D := by unfold TR D N; omega

theorem railP_ok (β tc i : ℕ) :
    R.railP β tc i = R.TR ∨ R.railP β tc i = R.D ∨ R.railP β tc i < R.n ∨
      (R.bb β ≤ R.railP β tc i ∧ R.railP β tc i < R.bb β + 2 * tc) := by
  unfold railP
  split_ifs <;> first | (left; rfl) | (right; left; rfl) | (right; right; left; omega) |
    (right; right; right; omega)

theorem railN_ok (β tc i : ℕ) :
    R.railN β tc i = R.TR ∨ R.railN β tc i = R.D ∨ R.railN β tc i < R.n + 1 + R.TH ∨
      (R.bb β ≤ R.railN β tc i ∧ R.railN β tc i < R.bb β + 2 * tc) := by
  unfold railN
  split_ifs with h1 h2 h3 h4
  · right; left; rfl
  · left; rfl
  · rcases R.negW_lt i h1 with h | h | h
    · left; exact h
    · right; left; exact h
    · right; right; left; exact h
  · right; right; right; omega
  · left; rfl

theorem bb_ge (β : ℕ) : R.n + 1 + R.TH ≤ R.bb β := by unfold bb; omega

theorem inputs_ok (hPl : ∀ k, R.Pl.getD k 0 < R.n) (t : ℕ) (ht : t < R.N) :
    ∀ i ∈ (R.G t).inputs, i < R.n + t ∨ R.D ≤ i := by
  have hTRD := R.TR_lt
  have hTR : R.TR = R.n := rfl
  by_cases h0 : t = 0
  · subst h0; simp [G]
  by_cases h1 : t - 1 < R.TH
  · obtain ⟨i, ρ, k, e, hi, hρ, hk, he, hu⟩ := R.th_decode (t - 1) h1
    have ht' : t = 1 + (2 * ((i * (R.n - 1) + ρ) * R.c + k) + e) := by omega
    rw [ht', R.G_th i ρ k e hi hρ hk he]
    have hp := R.prev_lt i ρ k hk
    have hl := R.left_lt i ρ k (by omega)
    have hU : R.uW i ρ = R.TR ∨ R.uW i ρ = R.D ∨ R.uW i ρ < R.n := by
      unfold uW rowIdx; split_ifs <;> first | (left; rfl) | (right; left; rfl) | (right; right; omega)
    intro j hj
    split_ifs at hj with he0 hz <;>
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj <;>
      rcases hj with rfl | rfl <;> omega
  · have hv : t - 1 - R.TH < R.Ls.length * R.K := by unfold N at ht; omega
    obtain ⟨β, w, hβ, hw, hvw⟩ := R.blk_decode _ hv
    have ht' : t = 1 + R.TH + (β * R.K + w) := by omega
    have hbbt : R.n + t = R.bb β + w := by unfold bb; omega
    have hbbge := R.bb_ge β
    have hK : R.K = 2 * R.sc + R.p + 1 := rfl
    rw [ht', R.G_blk β w hβ hw, ← ht']
    intro j hj
    split_ifs at hj with hw1 hw2
    ·
      have hP : ∀ i, j = R.railP β (w / 2) i → j < R.n + t ∨ R.D ≤ j := by
        intro i hji; rcases R.railP_ok β (w / 2) i with h | h | h | h <;> omega
      have hN : ∀ i, j = R.railN β (w / 2) i → j < R.n + t ∨ R.D ≤ j := by
        intro i hji; rcases R.railN_ok β (w / 2) i with h | h | h | h <;> omega
      unfold railGate at hj
      generalize R.Cg.getD (w / 2) dflt = g at hj
      rcases g with ⟨op, ins⟩
      cases op <;> simp only at hj
      · split_ifs at hj <;> simp only [List.mem_map] at hj <;> obtain ⟨i, _, rfl⟩ := hj
        · exact hP i rfl
        · exact hN i rfl
      · split_ifs at hj <;> simp only [List.mem_map] at hj <;> obtain ⟨i, _, rfl⟩ := hj
        · exact hP i rfl
        · exact hN i rfl
      · rcases ins with _ | ⟨h, _⟩ <;> simp only at hj
        · split_ifs at hj <;> simp at hj
        · split_ifs at hj <;> simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj <;> subst hj
          · exact hN h rfl
          · exact hP h rfl
      · simp at hj
      · simp at hj
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
      rcases hj with rfl | rfl
      · unfold chainW
        split_ifs
        · rcases R.railP_ok β R.sc R.o with h | h | h | h <;> omega
        · left; omega
      · unfold lit; split_ifs
        · have := hPl (w - 2 * R.sc); omega
        · omega
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
      rcases hj with rfl | rfl
      · unfold accW; split_ifs
        · right; exact le_rfl
        · left; omega
      · unfold chainW
        split_ifs
        · rcases R.railP_ok β R.sc R.o with h | h | h | h <;> omega
        · left; omega

theorem G_mono (hC : ∀ g ∈ R.Cg, g.inputs.length ≤ 2) (t : ℕ) :
    (R.G t).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ (R.G t).inputs.length ≤ 2 := by
  unfold G
  split_ifs
  · simp
  · unfold thGate; split_ifs <;> simp
  · unfold blkGate
    dsimp only
    split_ifs with h1 h2
    · have hg : (R.Cg.getD ((t - 1 - R.TH) % R.K / 2) dflt).inputs.length ≤ 2 := by
        rw [List.getD_eq_getElem?_getD]
        cases hh : R.Cg[(t - 1 - R.TH) % R.K / 2]? with
        | none => simp [dflt]
        | some g => simp only [Option.getD_some]; exact hC g (List.mem_of_getElem? hh)
      unfold railGate
      generalize R.Cg.getD ((t - 1 - R.TH) % R.K / 2) dflt = g at hg
      rcases g with ⟨op, ins⟩
      cases op <;> simp only at hg ⊢
      · split_ifs <;> simp [hg]
      · split_ifs <;> simp [hg]
      · rcases ins with _ | ⟨h, _⟩ <;> simp only <;> split_ifs <;> simp
      · simp
      · simp
    · simp
    · simp

theorem th_lt (i ρ k e : ℕ) (hi : i < R.n) (hρ : ρ < R.n - 1) (hk : k < R.c) (he : e < 2) :
    2 * ((i * (R.n - 1) + ρ) * R.c + k) + e < R.TH := by
  have h1 : (i * (R.n - 1) + ρ) * R.c + k < (i * (R.n - 1) + ρ + 1) * R.c := by
    rw [Nat.add_mul (i * (R.n - 1) + ρ) 1 R.c]; omega
  have h2 : (i * (R.n - 1) + ρ + 1) * R.c ≤ (i + 1) * (R.n - 1) * R.c := by
    apply Nat.mul_le_mul_right; rw [Nat.add_mul i 1]; omega
  have h3 : (i + 1) * (R.n - 1) * R.c ≤ R.n * (R.n - 1) * R.c := by
    apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; omega
  have h4 : R.TH = 2 * (R.n * (R.n - 1) * R.c) := by unfold TH; ring
  omega

def cntT (U : ℕ → Bool) (m : ℕ) : ℕ := ∑ l ∈ Finset.range m, if U l = true then 1 else 0
def cntF (U : ℕ → Bool) (m : ℕ) : ℕ := ∑ l ∈ Finset.range m, if U l = true then 0 else 1

theorem left_sem (W : ℕ → Bool) (hD : W R.D = false) (hT : W R.TR = true) (i ρ : ℕ)
    (hp : ∀ k < R.c, W (R.prev i ρ k) = if R.z then decide (cntF (fun r => W (R.uW i r)) ρ ≤ k)
      else decide (k + 1 ≤ cntT (fun r => W (R.uW i r)) ρ)) :
    ∀ k ≤ R.c, W (R.left i ρ k) = if R.z then decide (cntF (fun r => W (R.uW i r)) ρ < k)
      else decide (k ≤ cntT (fun r => W (R.uW i r)) ρ) := by
  intro k hk
  unfold left
  by_cases h0 : k = 0
  · subst h0; cases R.z <;> simp [hD, hT]
  · simp only [h0, ite_false]
    rw [hp (k - 1) (by omega)]
    cases R.z <;> simp <;> omega

theorem prev_sem (W : ℕ → Bool) (hD : W R.D = false) (hT : W R.TR = true)
    (hg : ∀ t < R.N, W (R.n + t) = (R.G t).op.eval ((R.G t).inputs.map W)) (i : ℕ) (hi : i < R.n) :
    ∀ ρ ≤ R.n - 1, ∀ k < R.c, W (R.prev i ρ k) = if R.z then decide (cntF (fun r => W (R.uW i r)) ρ ≤ k)
      else decide (k + 1 ≤ cntT (fun r => W (R.uW i r)) ρ) := by
  intro ρ
  induction ρ with
  | zero =>
    intro _ k _
    unfold prev; cases R.z <;> simp [hD, hT, cntT, cntF]
  | succ ρ ih =>
    intro hρ k hk
    have hl := R.left_sem W hD hT i ρ (ih (by omega))
    have hp := ih (by omega)
    have hN : ∀ e < 2, 1 + (2 * ((i * (R.n - 1) + ρ) * R.c + k) + e) < R.N := by
      intro e he; have := R.th_lt i ρ k e hi (by omega) hk he; unfold N; omega
    have hO := hg _ (hN 1 (by omega))
    rw [R.G_th i ρ k 1 hi (by omega) hk (by omega)] at hO
    have hA := hg _ (hN 0 (by omega))
    rw [R.G_th i ρ k 0 hi (by omega) hk (by omega)] at hA
    simp only [one_ne_zero, ite_false, ite_true, GateOp.eval, List.map_cons, List.map_nil,
      List.any_cons, List.any_nil, List.all_cons, List.all_nil, Bool.or_false, Bool.and_true, id] at hO hA
    have e1 : R.n + (2 * ((i * (R.n - 1) + ρ) * R.c + k) + 1)
        = R.n + (1 + (2 * ((i * (R.n - 1) + ρ) * R.c + k) + 0)) := by omega
    rw [e1, hA] at hO
    have e2 : R.prev i (ρ + 1) k = R.n + (1 + (2 * ((i * (R.n - 1) + ρ) * R.c + k) + 1)) := by
      unfold prev cellOut; simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]; omega
    rw [e2, hO]
    have cT : cntT (fun r => W (R.uW i r)) (ρ + 1) = cntT (fun r => W (R.uW i r)) ρ +
        if W (R.uW i ρ) = true then 1 else 0 := by simp only [cntT]; rw [Finset.sum_range_succ]
    have cF : cntF (fun r => W (R.uW i r)) (ρ + 1) = cntF (fun r => W (R.uW i r)) ρ +
        if W (R.uW i ρ) = true then 0 else 1 := by simp only [cntF]; rw [Finset.sum_range_succ]
    rw [cT, cF]
    have hlk := hl k (by omega)
    have hpk := hp k hk
    cases hz : R.z <;> simp only [hz, Bool.false_eq_true, ite_false, ite_true] at hlk hpk ⊢ <;>
      rw [hlk, hpk] <;> cases W (R.uW i ρ) <;> simp <;> omega

theorem negW_sem (W : ℕ → Bool) (hD : W R.D = false) (hT : W R.TR = true)
    (hg : ∀ t < R.N, W (R.n + t) = (R.G t).op.eval ((R.G t).inputs.map W)) (i : ℕ) (hi : i < R.n) :
    W (R.negW i) = if R.z then decide (cntF (fun r => W (R.uW i r)) (R.n - 1) < R.c)
      else decide (R.c ≤ cntT (fun r => W (R.uW i r)) (R.n - 1)) :=
  R.left_sem W hD hT i (R.n - 1) (R.prev_sem W hD hT hg i hi (R.n - 1) le_rfl) R.c le_rfl

theorem any_not (f : ℕ → Bool) (l : List ℕ) :
    (l.map fun i => !f i).any id = !((l.map f).all id) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.any_cons, List.all_cons, ih, id]; cases f a <;> rfl

theorem all_not (f : ℕ → Bool) (l : List ℕ) :
    (l.map fun i => !f i).all id = !((l.map f).any id) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.any_cons, List.all_cons, ih, id]; cases f a <;> rfl

theorem bbw (β w : ℕ) : R.n + (1 + R.TH + (β * R.K + w)) = R.bb β + w := by unfold bb; omega

theorem rail_sem (W : ℕ → Bool) (hD : W R.D = false) (hT : W R.TR = true)
    (hg : ∀ t < R.N, W (R.n + t) = (R.G t).op.eval ((R.G t).inputs.map W))
    (hCop : ∀ g ∈ R.Cg, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (β : ℕ) (hβ : β < R.Ls.length) (yl : List Bool) (hyl : yl.length = R.n)
    (hY : ∀ j < R.n, W (R.railP β 0 j) = yl.getD j false ∧ W (R.railN β 0 j) = !yl.getD j false) :
    ∀ tc ≤ R.sc, ∀ i,
      W (R.railP β tc i) = (if i < R.n + tc then (run R.Cg yl).getD i false else false) ∧
      W (R.railN β tc i) = !(if i < R.n + tc then (run R.Cg yl).getD i false else false) := by
  intro tc
  induction tc using Nat.strong_induction_on with
  | _ tc ih =>
  intro htc i
  by_cases hi : i < R.n
  · have h1 : R.railP β tc i = R.railP β 0 i := by unfold railP; simp [hi]
    have h2 : R.railN β tc i = R.railN β 0 i := by unfold railN; simp [hi]
    rw [h1, h2, if_pos (by omega), getD_run _ _ _ (by omega)]
    exact hY i hi
  by_cases hit : i < R.n + tc
  ·
    obtain ⟨tc', rfl⟩ : ∃ tc', i = R.n + tc' := ⟨i - R.n, by omega⟩
    have htc' : tc' < tc := by omega
    have hrP : R.railP β tc (R.n + tc') = R.bb β + 2 * tc' := by unfold railP; simp [hi, hit]
    have hrN : R.railN β tc (R.n + tc') = R.bb β + 2 * tc' + 1 := by unfold railN; simp [hi, hit]
    rw [hrP, hrN, if_pos hit]
    have ih' := ih tc' htc' (by omega)
    have hK : R.K = 2 * R.sc + R.p + 1 := rfl
    have hN : ∀ e < 2, 1 + R.TH + (β * R.K + (2 * tc' + e)) < R.N := by
      intro e he
      have : (β + 1) * R.K ≤ R.Ls.length * R.K := Nat.mul_le_mul_right _ (by omega)
      have : (β + 1) * R.K = β * R.K + R.K := by ring
      unfold N; omega
    have hgate : ∀ e < 2, W (R.bb β + (2 * tc' + e)) =
        (R.railGate β tc' (R.Cg[tc']'(by unfold sc at htc; omega)) e).op.eval
          ((R.railGate β tc' (R.Cg[tc']'(by unfold sc at htc; omega)) e).inputs.map W) := by
      intro e he
      rw [← R.bbw, hg _ (hN e he), R.G_blk β _ hβ (by omega)]
      have q1 : (2 * tc' + e) / 2 = tc' := by omega
      have q2 : (2 * tc' + e) % 2 = e := by omega
      rw [if_pos (by omega), q1, q2, List.getD_eq_getElem _ _ (by unfold sc at htc; omega)]
    have hC := run_gate' R.Cg yl tc' (by unfold sc at htc; omega)
    rw [hyl] at hC
    rw [hC]
    have hrail := fun j => ih' j
    have hop := hCop _ (List.getElem_mem (by unfold sc at htc; omega : tc' < R.Cg.length))
    have g0 := hgate 0 (by omega)
    have g1 := hgate 1 (by omega)
    simp only [Nat.add_zero] at g0
    rw [show R.bb β + 2 * tc' + 1 = R.bb β + (2 * tc' + 1) by omega, g1, g0]
    generalize R.Cg[tc']'(by unfold sc at htc; omega) = g at hop
    rcases g with ⟨op, ins⟩
    have hP : ins.map (fun j => W (R.railP β tc' j)) =
        ins.map (fun j => if j < R.n + tc' then (run R.Cg yl).getD j false else false) :=
      List.map_congr_left (fun j _ => (hrail j).1)
    have hN' : ins.map (fun j => W (R.railN β tc' j)) =
        ins.map (fun j => !(if j < R.n + tc' then (run R.Cg yl).getD j false else false)) :=
      List.map_congr_left (fun j _ => (hrail j).2)
    cases op
    · simp only [railGate, ite_true, one_ne_zero, ite_false, List.map_map, GateOp.eval]
      rw [Function.comp_def, Function.comp_def, hP, hN', any_not]; simp
    · simp only [railGate, ite_true, one_ne_zero, ite_false, List.map_map, GateOp.eval]
      rw [Function.comp_def, Function.comp_def, hP, hN', all_not]; simp
    · rcases ins with _ | ⟨h, _⟩
      · simp [railGate, GateOp.eval]
      · simp only [railGate, ite_true, one_ne_zero, ite_false, GateOp.eval, List.map_cons,
          List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id, List.headD_cons]
        rw [(hrail h).1, (hrail h).2]; simp
    · simp at hop
    · simp at hop
  · have hrP : R.railP β tc i = R.D := by unfold railP; simp [hi, hit]
    have hrN : R.railN β tc i = R.TR := by unfold railN; simp [hi, hit]
    rw [hrP, hrN, if_neg hit, hD, hT]; simp

theorem chain_sem (W : ℕ → Bool) (hT : W R.TR = true)
    (hg : ∀ t < R.N, W (R.n + t) = (R.G t).op.eval ((R.G t).inputs.map W))
    (β : ℕ) (hβ : β < R.Ls.length) :
    ∀ k ≤ R.p, W (R.chainW β k) = (W (R.railP β R.sc R.o) && (List.range k).all
      (fun k' => !decide (R.Pl.getD k' 0 ∈ R.S β) || W (R.Pl.getD k' 0))) := by
  intro k
  induction k with
  | zero => intro _; simp [chainW]
  | succ k ih =>
    intro hk
    have hK : R.K = 2 * R.sc + R.p + 1 := rfl
    have hN : 1 + R.TH + (β * R.K + (2 * R.sc + k)) < R.N := by
      have : (β + 1) * R.K ≤ R.Ls.length * R.K := Nat.mul_le_mul_right _ (by omega)
      have : (β + 1) * R.K = β * R.K + R.K := by ring
      unfold N; omega
    have h := hg _ hN
    rw [R.bbw, R.G_blk β _ hβ (by omega), if_neg (by omega), if_pos (by omega)] at h
    have e1 : R.chainW β (k + 1) = R.bb β + (2 * R.sc + k) := by
      unfold chainW; simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]; omega
    rw [e1, h]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
      Bool.and_true, id, Nat.add_sub_cancel_left]
    rw [ih (by omega), List.range_succ, List.all_append]
    unfold lit
    by_cases hm : R.Pl.getD k 0 ∈ R.S β
    · rw [if_pos hm]
      simp only [List.all_cons, List.all_nil, hm, decide_true, Bool.not_true, Bool.false_or,
        Bool.and_assoc, Bool.and_true]
    · rw [if_neg hm, hT]
      simp only [List.all_cons, List.all_nil, hm, decide_false, Bool.not_false, Bool.true_or,
        Bool.and_true]

theorem acc_sem (W : ℕ → Bool) (hD : W R.D = false)
    (hg : ∀ t < R.N, W (R.n + t) = (R.G t).op.eval ((R.G t).inputs.map W)) :
    ∀ β ≤ R.Ls.length, W (R.accW β) = (List.range β).any (fun b => W (R.chainW b R.p)) := by
  intro β
  induction β with
  | zero => intro _; simp [accW, hD]
  | succ β ih =>
    intro hβ
    have hK : R.K = 2 * R.sc + R.p + 1 := rfl
    have hN : 1 + R.TH + (β * R.K + (2 * R.sc + R.p)) < R.N := by
      have : (β + 1) * R.K ≤ R.Ls.length * R.K := Nat.mul_le_mul_right _ (by omega)
      have : (β + 1) * R.K = β * R.K + R.K := by ring
      unfold N; omega
    have h := hg _ hN
    rw [R.bbw, R.G_blk β _ (by omega) (by omega), if_neg (by omega), if_neg (by omega)] at h
    have e1 : R.accW (β + 1) = R.bb β + (2 * R.sc + R.p) := by
      unfold accW bb; simp only [Nat.succ_ne_zero, ite_false]
      have : (β + 1) * R.K = β * R.K + R.K := by ring
      omega
    rw [e1, h]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
      Bool.or_false, id]
    rw [ih (by omega), List.range_succ, List.any_append]
    simp

theorem skip_sum (g : ℕ → ℕ) (j n : ℕ) (hj : j < n) :
    (∑ r ∈ Finset.range (n - 1), g (rowIdx j r)) + g j = ∑ m ∈ Finset.range n, g m := by
  obtain ⟨m, rfl⟩ : ∃ m, n = j + m + 1 := ⟨n - j - 1, by omega⟩
  rw [show j + m + 1 - 1 = j + m by omega, Finset.sum_range_add,
    show j + m + 1 = j + (m + 1) by ring, Finset.sum_range_add, Finset.sum_range_succ']
  have h1 : ∑ r ∈ Finset.range j, g (rowIdx j r) = ∑ r ∈ Finset.range j, g r := by
    apply Finset.sum_congr rfl; intro r hr; simp only [Finset.mem_range] at hr; simp [rowIdx, hr]
  have h2 : ∑ r ∈ Finset.range m, g (rowIdx j (j + r)) = ∑ r ∈ Finset.range m, g (j + (r + 1)) := by
    apply Finset.sum_congr rfl; intro r _; simp only [rowIdx]; rw [if_neg (by omega)]; congr 1
  rw [h1, h2]
  simp only [Nat.add_zero]
  omega

theorem neg_slice (W : ℕ → Bool) (hD : W R.D = false) (hT : W R.TR = true)
    (hg : ∀ t < R.N, W (R.n + t) = (R.G t).op.eval ((R.G t).inputs.map W))
    (q a : ℕ) (hc : R.c = if R.z then q - a else a)
    (hq : ∑ m ∈ Finset.range R.n, (if m ∈ R.Pn then 0 else 1) = q)
    (ha : ∑ m ∈ Finset.range R.n, (if m ∈ R.Pn then 0 else if W m = true then 1 else 0) = a)
    (j : ℕ) (hj : j < R.n) (hjP : j ∉ R.Pn) : W (R.negW j) = !W j := by
  rw [R.negW_sem W hD hT hg j hj]
  set g1 : ℕ → ℕ := fun m => if m ∈ R.Pn then 0 else if W m = true then 1 else 0 with hg1
  set g0 : ℕ → ℕ := fun m => if m ∈ R.Pn then 0 else if W m = true then 0 else 1 with hg0
  have hsum : (∑ m ∈ Finset.range R.n, g1 m) + (∑ m ∈ Finset.range R.n, g0 m) = q := by
    rw [← Finset.sum_add_distrib, ← hq]
    apply Finset.sum_congr rfl; intro m _
    simp only [hg1, hg0]; split_ifs <;> simp_all
  have s1 := skip_sum g1 j R.n hj
  have s0 := skip_sum g0 j R.n hj
  have hx1 : g1 j = if W j = true then 1 else 0 := by simp [hg1, hjP]
  have hx0 : g0 j = if W j = true then 0 else 1 := by simp [hg0, hjP]
  have hrow : ∀ r ∈ Finset.range (R.n - 1), rowIdx j r < R.n := by
    intro r hr; simp only [Finset.mem_range] at hr; unfold rowIdx; split_ifs <;> omega
  cases hz : R.z
  · simp only [hz, Bool.false_eq_true, ite_false] at hc ⊢
    have e : cntT (fun r => W (R.uW j r)) (R.n - 1) = ∑ r ∈ Finset.range (R.n - 1), g1 (rowIdx j r) := by
      unfold cntT; apply Finset.sum_congr rfl; intro r _
      simp only [uW, hz, hg1, Bool.false_eq_true, ite_false]
      split_ifs <;> simp_all
    rw [e, hc]
    rw [hx1] at s1
    have ha' : ∑ m ∈ Finset.range R.n, g1 m = a := ha
    rw [ha'] at s1
    cases hw : W j <;> simp only [hw, Bool.false_eq_true, ite_true, ite_false] at s1 <;>
      simp only [Bool.not_false, Bool.not_true, decide_eq_true_eq, decide_eq_false_iff_not] <;> omega
  · simp only [hz, ite_true] at hc ⊢
    have e : cntF (fun r => W (R.uW j r)) (R.n - 1) = ∑ r ∈ Finset.range (R.n - 1), g0 (rowIdx j r) := by
      unfold cntF; apply Finset.sum_congr rfl; intro r _
      simp only [uW, hz, hg0, ite_true]
      split_ifs <;> simp_all
    rw [e, hc]
    rw [hx0] at s0
    have ha' : ∑ m ∈ Finset.range R.n, g1 m = a := ha
    have h0 : ∑ m ∈ Finset.range R.n, g0 m = q - a := by omega
    rw [h0] at s0
    cases hw : W j <;> simp only [hw, Bool.false_eq_true, ite_true, ite_false] at s0 <;>
      simp only [Bool.not_false, Bool.not_true, decide_eq_true_eq, decide_eq_false_iff_not] <;> omega

theorem final_eval (f : (Fin R.n → Bool) → Bool)
    (hmono : ∀ x y : Fin R.n → Bool, (∀ i : Fin R.n, x i = true → y i = true) → f x = true → f y = true)
    (C : Circuit) (hCg : R.Cg = C.gates) (hCo : R.o = C.output)
    (hCop : ∀ g ∈ R.Cg, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hCe : ∀ x : Fin R.n → Bool, C.eval (List.ofFn x) = f x)
    (hn : 0 < R.n) (hLs : ∀ S, S ∈ R.Ls ↔ S ⊆ R.Pn) (hPl : ∀ m, m ∈ R.Pl ↔ m ∈ R.Pn)
    (hPn : ∀ m ∈ R.Pn, m < R.n) (hLpos : 0 < R.Ls.length)
    (q a : ℕ) (hc : R.c = if R.z then q - a else a)
    (hq : ∑ m ∈ Finset.range R.n, (if m ∈ R.Pn then 0 else 1) = q)
    (x : Fin R.n → Bool)
    (ha : ∑ m ∈ Finset.range R.n,
      (if m ∈ R.Pn then 0 else if (List.ofFn x).getD m false = true then 1 else 0) = a) :
    R.circ.eval (List.ofFn x) = f x := by
  have hPl' : ∀ k, R.Pl.getD k 0 < R.n := by
    intro k
    rw [List.getD_eq_getElem?_getD]
    cases h : R.Pl[k]? with
    | none => simpa using hn
    | some m => exact hPn m ((hPl m).1 (List.mem_of_getElem? h))
  set xs := List.ofFn x with hxs
  have hlen : xs.length = R.n := by simp [hxs]
  set gs := (List.range R.N).map R.G with hgs
  have hgl : gs.length = R.N := by simp [hgs]
  set W : ℕ → Bool := fun k => (run gs xs).getD k false with hW
  have hg : ∀ t < R.N, W (R.n + t) = (R.G t).op.eval ((R.G t).inputs.map W) := by
    intro t ht
    have hl : t < gs.length := by rw [hgl]; exact ht
    have e : gs[t] = R.G t := by simp [hgs]
    have := run_gate gs xs t hl (by
      rw [e, hlen, hgl]; intro i hi
      rcases R.inputs_ok hPl' t ht i hi with h | h
      · left; exact h
      · right; unfold D at h; exact h)
    rw [e, hlen] at this; exact this
  have hD : W R.D = false := getD_run_ge gs xs _ (by rw [hlen, hgl]; rfl)
  have hT : W R.TR = true := by
    have := hg 0 (by unfold N; omega)
    simp only [Nat.add_zero] at this
    rw [show R.TR = R.n from rfl, this]; simp [G, GateOp.eval]
  have hx : ∀ m (hm : m < R.n), W m = x ⟨m, hm⟩ := by
    intro m hm
    simp only [hW]; rw [getD_run gs xs m (by omega), hxs, List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  have hxs' : ∀ m, m < R.n → xs.getD m false = W m := by
    intro m hm; simp only [hW]; rw [getD_run gs xs m (by omega)]
  have ha' : ∑ m ∈ Finset.range R.n, (if m ∈ R.Pn then 0 else if W m = true then 1 else 0) = a := by
    rw [← ha]; apply Finset.sum_congr rfl; intro m hm; simp only [Finset.mem_range] at hm
    rw [hxs' m hm]

  have hout : R.circ.eval xs = W (R.accW R.Ls.length) := by
    have e : R.accW R.Ls.length = R.n + R.N - 1 := by
      unfold accW bb N; rw [if_neg (by omega)]; omega
    rw [e]; rfl
  rw [hout, R.acc_sem W hD hg _ le_rfl]

  let y : ℕ → Fin R.n → Bool := fun b i => if i.val ∈ R.Pn then decide (i.val ∈ R.S b) else x i
  have hblock : ∀ b < R.Ls.length, W (R.chainW b R.p) = (f (y b) && (List.range R.p).all
      (fun k' => !decide (R.Pl.getD k' 0 ∈ R.S b) || W (R.Pl.getD k' 0))) := by
    intro b hb
    rw [R.chain_sem W hT hg b hb R.p le_rfl]
    congr 1
    have hyl : (List.ofFn (y b)).length = R.n := by simp
    have hY : ∀ j < R.n, W (R.railP b 0 j) = (List.ofFn (y b)).getD j false ∧
        W (R.railN b 0 j) = !(List.ofFn (y b)).getD j false := by
      intro j hj
      have ey : (List.ofFn (y b)).getD j false = y b ⟨j, hj⟩ := by
        rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp
      rw [ey]
      simp only [y, railP, railN, hj, ite_true]
      by_cases hjP : j ∈ R.Pn
      · simp only [hjP, ite_true]
        by_cases hjS : j ∈ R.S b
        · simp [hjS, hT, hD]
        · simp [hjS, hT, hD]
      · simp only [hjP, ite_false]
        rw [R.neg_slice W hD hT hg q a hc hq ha' j hj hjP, hx j hj]; simp
    have hr := (R.rail_sem W hD hT hg hCop b hb (List.ofFn (y b)) hyl hY R.sc le_rfl R.o).1
    rw [hr, ← hCe (y b)]
    unfold Circuit.eval Circuit.wires
    rw [← hCo, ← hCg]
    change _ = (run R.Cg (List.ofFn (y b))).getD R.o false
    split_ifs with h
    · rfl
    · rw [getD_run_ge _ _ _ (by rw [hyl]; unfold sc at h; omega)]

  apply Bool.eq_iff_iff.2
  rw [List.any_eq_true]
  constructor
  · rintro ⟨b, hb, h⟩
    rw [List.mem_range] at hb
    rw [hblock b hb, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hf, hall⟩ := h
    apply hmono (y b) x _ hf
    intro i hi
    simp only [y] at hi
    split_ifs at hi with hiP
    · have hiS : i.val ∈ R.S b := by simpa using hi
      obtain ⟨k', hk', hk'e⟩ := List.mem_iff_getElem.1 ((hPl i.val).2 hiP)
      have := hall k' (List.mem_range.2 hk')
      rw [List.getD_eq_getElem _ _ hk', hk'e] at this
      simp only [hiS, decide_true, Bool.not_true, Bool.false_or] at this
      rw [← hx i.val i.isLt]; exact this
    · exact hi
  · intro hf
    set Sx := R.Pn.filter (fun m => W m = true) with hSx
    obtain ⟨b, hb, hbS⟩ := List.mem_iff_getElem.1 ((hLs Sx).2 (Finset.filter_subset _ _))
    have hSb : R.S b = Sx := by unfold S; rw [List.getD_eq_getElem _ _ hb, hbS]
    refine ⟨b, List.mem_range.2 hb, ?_⟩
    rw [hblock b hb, Bool.and_eq_true, List.all_eq_true]
    have hyx : y b = x := by
      funext i
      simp only [y, hSb, hSx, Finset.mem_filter]
      split_ifs with hiP
      · rw [hx i.val i.isLt]; simp [hiP]
      · rfl
    refine ⟨by rw [hyx]; exact hf, ?_⟩
    intro k' _
    rw [hSb]
    by_cases hm : R.Pl.getD k' 0 ∈ Sx
    · rw [hSx, Finset.mem_filter] at hm; rw [hm.2, Bool.or_true]
    · rw [decide_eq_false hm, Bool.not_false, Bool.true_or]

end Prm
end PEqualNP.Outside.L_clb_897

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_clb_897 in
theorem PEqualNP.Outside.L_clb_897 : ∀ (n s a : ℕ) (f : (Fin n → Bool) → Bool) (P : Finset (Fin n)),
  (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) → f x = true → f y = true) →
  PEqualNP.MetaComplexity.HasCircuitSize n f s →
  ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 M ∧
    M.size ≤ 2 ^ P.card * (2 * s + P.card + 1) + n ^ 3 ∧
    ∀ x : Fin n → Bool,
      (Finset.univ.filter (fun i : Fin n => i ∉ P ∧ x i = true)).card = a →
      M.eval (List.ofFn x) = f x := by
  intro n s a f P hmono hC
  obtain ⟨C, hCf, hCs, hCe⟩ := hC
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hP : P.card = 0 := by rw [Finset.eq_empty_of_isEmpty P]; rfl
    have hx0 : ∀ x : Fin 0 → Bool, x = Fin.elim0 := fun x => funext (fun i => i.elim0)
    by_cases hf : f Fin.elim0 = true
    · refine ⟨⟨[⟨GateOp.and, []⟩], 0⟩, ?_, ?_, ?_⟩
      · intro g hg; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg; subst hg; simp
      · simp [Circuit.size, hP]
      · intro x _; rw [hx0 x, hf]; rfl
    · refine ⟨⟨[], 0⟩, ?_, ?_, ?_⟩
      · intro g hg; simp at hg
      · simp [Circuit.size]
      · intro x _; rw [hx0 x]; simp only [Bool.not_eq_true] at hf; rw [hf]; rfl
  · set Pn : Finset ℕ := P.map Fin.valEmbedding with hPn
    set q := n - P.card with hq
    set R : Prm := ⟨n, Pn, Pn.powerset.toList, Pn.toList, C.gates, C.output, decide (q - a < a),
      if decide (q - a < a) then q - a else a⟩ with hR
    have hCin : ∀ g ∈ R.Cg, g.inputs.length ≤ 2 := fun g hg => (hCf g hg).2
    have hCop : ∀ g ∈ R.Cg, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
      fun g hg => (hCf g hg).1
    have hPnc : Pn.card = P.card := by simp [hPn]
    have hPq : P.card ≤ n := by simpa using Finset.card_le_univ P
    have hLl : R.Ls.length = 2 ^ P.card := by
      show (Pn.powerset.toList).length = _; rw [Finset.length_toList, Finset.card_powerset, hPnc]
    have hpl : R.p = P.card := by
      show (Pn.toList).length = _; rw [Finset.length_toList, hPnc]
    have hPnlt : ∀ m ∈ Pn, m < n := by
      intro m hm; rw [hPn, Finset.mem_map] at hm; obtain ⟨i, _, rfl⟩ := hm; exact i.isLt
    refine ⟨R.circ, ?_, ?_, ?_⟩
    · intro g hg
      simp only [Prm.circ, List.mem_map] at hg
      obtain ⟨t, _, rfl⟩ := hg
      exact R.G_mono hCin t
    · have hsz : R.circ.size = R.N := by simp [Prm.circ, Circuit.size]
      rw [hsz]
      have hc2 : 2 * R.c ≤ n := by
        show 2 * (if decide (q - a < a) then q - a else a) ≤ n
        split_ifs with h <;> simp at h <;> omega
      have hTH : 1 + R.TH ≤ n ^ 3 := by
        show 1 + n * ((n - 1) * (2 * R.c)) ≤ n ^ 3
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have h1 : (m + 1 - 1) * (2 * R.c) ≤ m * (m + 1) := by
          rw [Nat.add_sub_cancel]; exact Nat.mul_le_mul_left _ hc2
        have h2 : (m + 1) * ((m + 1 - 1) * (2 * R.c)) ≤ (m + 1) * (m * (m + 1)) :=
          Nat.mul_le_mul_left _ h1
        have h3 : (m + 1) ^ 3 = (m + 1) * (m * (m + 1)) + (m + 1) * (m + 1) := by ring
        have h4 : 1 ≤ (m + 1) * (m + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
        omega
      have hK : R.Ls.length * R.K ≤ 2 ^ P.card * (2 * s + P.card + 1) := by
        rw [hLl]; apply Nat.mul_le_mul_left
        show 2 * C.gates.length + R.p + 1 ≤ _
        rw [hpl]; have : C.gates.length ≤ s := hCs; omega
      unfold Prm.N; omega
    · intro x hx
      have hqs : ∑ m ∈ Finset.range R.n, (if m ∈ R.Pn then 0 else 1) = q := by
        show ∑ m ∈ Finset.range n, (if m ∈ Pn then 0 else 1) = n - P.card
        have e1 : ∑ m ∈ Finset.range n, (if m ∈ Pn then 1 else 0) = Pn.card := by
          rw [Finset.sum_boole]; simp only [Nat.cast_id]; congr 1
          ext m; simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · exact fun h => h.2
          · exact fun h => ⟨hPnlt m h, h⟩
        have e2 : ∑ m ∈ Finset.range n, (if m ∈ Pn then 0 else 1) +
            ∑ m ∈ Finset.range n, (if m ∈ Pn then 1 else 0) = n := by
          rw [← Finset.sum_add_distrib]
          have : ∀ m ∈ Finset.range n, ((if m ∈ Pn then 0 else 1) + (if m ∈ Pn then 1 else 0)) = 1 := by
            intro m _; split_ifs <;> rfl
          rw [Finset.sum_congr rfl this]; simp
        omega
      have has : ∑ m ∈ Finset.range R.n,
          (if m ∈ R.Pn then 0 else if (List.ofFn x).getD m false = true then 1 else 0) = a := by
        rw [← hx, Finset.card_filter]
        show _ = ∑ i : Fin n, (if i ∉ P ∧ x i = true then 1 else 0)
        show ∑ m ∈ Finset.range n, (if m ∈ Pn then 0 else
          if (List.ofFn x).getD m false = true then 1 else 0) = _
        rw [← Fin.sum_univ_eq_sum_range (fun m => if m ∈ Pn then 0 else
          if (List.ofFn x).getD m false = true then 1 else 0)]
        · apply Finset.sum_congr rfl
          intro i _
          have h1 : (i.val ∈ Pn) ↔ i ∈ P := by
            rw [hPn, Finset.mem_map]
            constructor
            · rintro ⟨j, hj, hji⟩; rw [Fin.valEmbedding_apply] at hji
              rw [← Fin.ext hji]; exact hj
            · intro h; exact ⟨i, h, rfl⟩
          have h2 : (List.ofFn x).getD i.val false = x i := by
            rw [List.getD_eq_getElem _ _ (by simp)]; simp
          rw [h2]
          by_cases hi : i ∈ P
          · simp [h1.2 hi, hi]
          · have : i.val ∉ Pn := fun h => hi (h1.1 h)
            simp [this, hi]
      exact R.final_eval f hmono C rfl rfl hCop hCe hn
        (fun S => by show S ∈ Pn.powerset.toList ↔ _; rw [Finset.mem_toList, Finset.mem_powerset])
        (fun m => by show m ∈ Pn.toList ↔ _; rw [Finset.mem_toList])
        hPnlt (by rw [hLl]; positivity) q a rfl hqs x has
