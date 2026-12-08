import PEqualNP.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace PEqualNP.Outside.L_clb_889

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def evalGates (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

lemma evalGates_nil (w : List Bool) : evalGates [] w = w := rfl

lemma evalGates_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    evalGates (g :: gs) w =
      evalGates gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl

lemma evalGates_append (gs1 gs2 : List Gate) (w : List Bool) :
    evalGates (gs1 ++ gs2) w = evalGates gs2 (evalGates gs1 w) := by
  unfold evalGates
  exact List.foldl_append

lemma evalGates_length (gs : List Gate) (w : List Bool) :
    (evalGates gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [evalGates]
  | cons g gs ih =>
    rw [evalGates_cons, ih]
    simp
    omega

lemma evalGates_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (evalGates gs w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [evalGates_cons, ih _ (by simp; omega)]
    simp only [List.getD, List.getElem?_append_left hi]

lemma getD_append_self (w : List Bool) (b : Bool) :
    (w ++ [b]).getD w.length false = b := by
  simp [List.getD]

def IsMono2Gates (gs : List Gate) : Prop :=
  ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

lemma isMono2Gates_append {gs1 gs2 : List Gate}
    (h1 : IsMono2Gates gs1) (h2 : IsMono2Gates gs2) : IsMono2Gates (gs1 ++ gs2) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact h1 g h
  · exact h2 g h

lemma evalGates_mono (gs : List Gate)
    (hmono : IsMono2Gates gs)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length)
    (hle : ∀ i, w1.getD i false = true → w2.getD i false = true) :
    ∀ i, (evalGates gs w1).getD i false = true → (evalGates gs w2).getD i false = true := by
  induction gs generalizing w1 w2 with
  | nil => exact hle
  | cons g gs ih =>
    rw [evalGates_cons, evalGates_cons]
    have hg : g.op = GateOp.and ∨ g.op = GateOp.or := (hmono g (List.mem_cons_self ..)).1
    have hstep : g.op.eval (g.inputs.map fun i => w1.getD i false) = true →
        g.op.eval (g.inputs.map fun i => w2.getD i false) = true := by
      rcases hg with h | h <;> rw [h]
      · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq, forall_exists_index,
          and_imp, forall_apply_eq_imp_iff₂]
        intro hall i hi
        exact hle i (hall i hi)
      · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
        rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩
        exact ⟨true, ⟨i, hi, hle i h1⟩, rfl⟩
    apply ih (fun g' hg' => hmono g' (List.mem_cons_of_mem _ hg'))
    · simp [hlen]
    · intro i hi
      by_cases hilt : i < w1.length
      · have h1 : (w1 ++ [g.op.eval (g.inputs.map fun i => w1.getD i false)]).getD i false = w1.getD i false := by
          simp only [List.getD, List.getElem?_append_left hilt]
        have h2 : (w2 ++ [g.op.eval (g.inputs.map fun i => w2.getD i false)]).getD i false = w2.getD i false := by
          simp only [List.getD, List.getElem?_append_left (hlen ▸ hilt)]
        rw [h1] at hi
        rw [h2]
        exact hle i hi
      · by_cases hieq : i = w1.length
        · subst hieq
          rw [getD_append_self] at hi
          rw [hlen, getD_append_self]
          exact hstep hi
        · have hge1 : (w1 ++ [g.op.eval (g.inputs.map fun i => w1.getD i false)]).length ≤ i := by
            simp; omega
          have h1 : (w1 ++ [g.op.eval (g.inputs.map fun i => w1.getD i false)]).getD i false = false := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge1]
            rfl
          rw [h1] at hi
          exact absurd hi (by decide)

lemma circuit_eval_mono (D : Circuit) (hD : Monotone2 D) (x1 x2 : List Bool)
    (hlen : x1.length = x2.length)
    (hle : ∀ i, x1.getD i false = true → x2.getD i false = true) :
    D.eval x1 = true → D.eval x2 = true := by
  exact evalGates_mono D.gates hD x1 x2 hlen hle D.output

lemma circuit_eval_ofFn_mono {N : ℕ} (D : Circuit) (hD : Monotone2 D)
    (a1 b1 a2 b2 : Fin N → Bool)
    (ha : ∀ i, a1 i = true → a2 i = true)
    (hb : ∀ i, b1 i = true → b2 i = true) :
    D.eval (List.ofFn a1 ++ List.ofFn b1) = true →
    D.eval (List.ofFn a2 ++ List.ofFn b2) = true := by
  apply circuit_eval_mono D hD _ _ (by simp)
  intro k hk
  by_cases hkN : k < N
  · have h1 : (List.ofFn a1 ++ List.ofFn b1).getD k false = a1 ⟨k, hkN⟩ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hkN]), List.getElem?_ofFn]
      simp [hkN]
    have h2 : (List.ofFn a2 ++ List.ofFn b2).getD k false = a2 ⟨k, hkN⟩ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hkN]), List.getElem?_ofFn]
      simp [hkN]
    rw [h1] at hk; rw [h2]; exact ha _ hk
  · by_cases hk2 : k < 2 * N
    · have hk' : k - N < N := by omega
      have h1 : (List.ofFn a1 ++ List.ofFn b1).getD k false = b1 ⟨k - N, hk'⟩ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega), List.length_ofFn, List.getElem?_ofFn]
        simp [hk']
      have h2 : (List.ofFn a2 ++ List.ofFn b2).getD k false = b2 ⟨k - N, hk'⟩ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega), List.length_ofFn, List.getElem?_ofFn]
        simp [hk']
      rw [h1] at hk; rw [h2]; exact hb _ hk
    · have hge : (List.ofFn a1 ++ List.ofFn b1).length ≤ k := by simp; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge] at hk
      exact absurd hk (by decide)

def remapGate (n off : ℕ) (imap : ℕ → ℕ) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map fun i => if i < n then imap i else off + (i - n)⟩

def remapGates (n off : ℕ) (imap : ℕ → ℕ) (gs : List Gate) : List Gate :=
  gs.map (remapGate n off imap)

def remapOut (n off w_false : ℕ) (imap : ℕ → ℕ) (D : Circuit) : ℕ :=
  if D.output < n then imap D.output
  else if D.output < n + D.gates.length then off + (D.output - n)
  else w_false

lemma remapGates_length (n off : ℕ) (imap : ℕ → ℕ) (gs : List Gate) :
    (remapGates n off imap gs).length = gs.length := by
  simp [remapGates]

lemma remapGates_mono2 (n off : ℕ) (imap : ℕ → ℕ) (gs : List Gate) (h : IsMono2Gates gs) :
    IsMono2Gates (remapGates n off imap gs) := by
  intro g hg
  rcases List.mem_map.mp hg with ⟨g0, hg0, rfl⟩
  obtain ⟨hop, hlen⟩ := h g0 hg0
  exact ⟨hop, by simp [remapGate, hlen]⟩

lemma remapOut_lt (n off w_false : ℕ) (imap : ℕ → ℕ) (D : Circuit)
    (hmap : ∀ i < n, imap i < off) (hf : w_false < off) :
    remapOut n off w_false imap D < off + D.gates.length := by
  unfold remapOut
  split_ifs with h1 h2
  · exact Nat.lt_of_lt_of_le (hmap D.output h1) (Nat.le_add_right ..)
  · omega
  · exact Nat.lt_of_lt_of_le hf (Nat.le_add_right ..)

lemma evalGates_remap (n off : ℕ) (imap : ℕ → ℕ) (gs : List Gate) (w inp : List Bool)
    (hw : w.length = off) (hinp : inp.length = n)
    (hmap : ∀ i < n, imap i < off)
    (hagree : ∀ i < n, w.getD (imap i) false = inp.getD i false) :
    ∀ k < gs.length,
      (evalGates (remapGates n off imap gs) w).getD (off + k) false =
        (evalGates gs inp).getD (n + k) false := by
  suffices h : ∀ (gs : List Gate) (w1 inp1 : List Bool),
      w1.length = off + (inp1.length - n) →
      n ≤ inp1.length →
      (∀ i < n, w1.getD (imap i) false = inp1.getD i false) →
      (∀ j < inp1.length - n, w1.getD (off + j) false = inp1.getD (n + j) false) →
      ∀ k < (inp1.length - n) + gs.length,
        (evalGates (remapGates n off imap gs) w1).getD (off + k) false =
          (evalGates gs inp1).getD (n + k) false by
    intro k hk
    exact h gs w inp (by omega) (by omega) hagree (by intro j hj; omega) k (by omega)
  intro gs
  induction gs with
  | nil =>
    intro w1 inp1 _ _ _ hprev k hk
    simpa [remapGates, evalGates] using hprev k (by simpa using hk)
  | cons g gs ih =>
    intro w1 inp1 hw1 hle hagr hprev k hk
    simp only [remapGates, List.map_cons, evalGates_cons]
    have hev : (remapGate n off imap g).op.eval ((remapGate n off imap g).inputs.map fun i => w1.getD i false) =
        g.op.eval (g.inputs.map fun i => inp1.getD i false) := by
      congr 1
      simp only [remapGate, List.map_map]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply]
      by_cases hi : i < n
      · rw [if_pos hi]; exact hagr i hi
      · rw [if_neg hi]
        by_cases hi2 : i < inp1.length
        · have hj : i - n < inp1.length - n := by omega
          have := hprev (i - n) hj
          rwa [Nat.add_sub_of_le (by omega)] at this
        · have h1 : w1.length ≤ off + (i - n) := by omega
          have h2 : inp1.length ≤ i := by omega
          simp [List.getD, List.getElem?_eq_none h1, List.getElem?_eq_none h2]
    rw [hev]
    apply ih
    · rw [List.length_append, List.length_singleton, hw1, List.length_append, List.length_singleton]
      omega
    · simp only [List.length_cons] at hk
      simp; omega
    · intro i hi
      have hlt1 : imap i < w1.length := Nat.lt_of_lt_of_le (hmap i hi) (by omega)
      have hlt2 : i < inp1.length := Nat.lt_of_lt_of_le hi hle
      simp only [List.getD, List.getElem?_append_left hlt1, List.getElem?_append_left hlt2]
      exact hagr i hi
    · intro j hj
      by_cases hlt : j < inp1.length - n
      · have hlt1 : off + j < w1.length := by omega
        have hlt2 : n + j < inp1.length := by omega
        simp only [List.getD, List.getElem?_append_left hlt1, List.getElem?_append_left hlt2]
        exact hprev j hlt
      · have hjeq : j = inp1.length - n := by simp at hj; omega
        have heq1 : off + j = w1.length := by omega
        have heq2 : n + j = inp1.length := by omega
        rw [heq1, heq2, getD_append_self, getD_append_self]
    · simp only [List.length_cons] at hk
      simp; omega

lemma evalGates_remap_out (n off w_false : ℕ) (imap : ℕ → ℕ) (D : Circuit) (w inp : List Bool)
    (hw : w.length = off) (hinp : inp.length = n)
    (hmap : ∀ i < n, imap i < off) (hf_lt : w_false < off)
    (hf_val : w.getD w_false false = false)
    (hagree : ∀ i < n, w.getD (imap i) false = inp.getD i false) :
    (evalGates (remapGates n off imap D.gates) w).getD (remapOut n off w_false imap D) false =
      D.eval inp := by
  unfold remapOut Circuit.eval Circuit.wires
  change (evalGates (remapGates n off imap D.gates) w).getD _ false = (evalGates D.gates inp).getD D.output false
  split_ifs with h1 h2
  · rw [evalGates_getD_lt _ _ _ (by rw [hw]; exact hmap D.output h1)]
    rw [evalGates_getD_lt _ _ _ (by omega)]
    exact hagree D.output h1
  · have hk : D.output - n < D.gates.length := by omega
    have h := evalGates_remap n off imap D.gates w inp hw hinp hmap hagree (D.output - n) hk
    rwa [Nat.add_sub_of_le (by omega)] at h
  · rw [evalGates_getD_lt _ _ _ (by rw [hw]; exact hf_lt), hf_val]
    have hge : (evalGates D.gates inp).length ≤ D.output := by
      rw [evalGates_length, hinp]; omega
    simp [List.getD, List.getElem?_eq_none hge]

def threshStepAux (base u : ℕ) : List ℕ → List Gate × List ℕ
  | [] => ([], [])
  | [_] => ([], [])
  | prev :: cur :: rest =>
    let g1 : Gate := ⟨GateOp.and, [prev, u]⟩
    let g2 : Gate := ⟨GateOp.or, [cur, base]⟩
    let (gs, ws) := threshStepAux (base + 2) u (cur :: rest)
    (g1 :: g2 :: gs, (base + 1) :: ws)

def threshStep (base u : ℕ) (dp : List ℕ) : List Gate × List ℕ :=
  match dp with
  | [] => ([], [])
  | d0 :: rest =>
    let (gs, ws) := threshStepAux base u (d0 :: rest)
    (gs, d0 :: ws)

lemma threshStepAux_spec (base u : ℕ) (dp : List ℕ) :
    (threshStepAux base u dp).1.length = 2 * (dp.length - 1) ∧
    (threshStepAux base u dp).2.length = dp.length - 1 ∧
    IsMono2Gates (threshStepAux base u dp).1 ∧
    (∀ i ∈ (threshStepAux base u dp).2, i < base + 2 * (dp.length - 1)) := by
  induction dp generalizing base with
  | nil => simp [threshStepAux, IsMono2Gates]
  | cons a rest ih =>
    cases rest with
    | nil => simp [threshStepAux, IsMono2Gates]
    | cons b tl =>
      have h := ih (base + 2)
      simp only [threshStepAux, List.length_cons] at h ⊢
      refine ⟨by omega, by omega, ?_, ?_⟩
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨Or.inl rfl, by simp⟩
        · rcases List.mem_cons.mp hg with rfl | hg
          · exact ⟨Or.inr rfl, by simp⟩
          · exact h.2.2.1 g hg
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · omega
        · have := h.2.2.2 i hi; omega

lemma threshStepAux_eval (base u : ℕ) (dp : List ℕ) (w : List Bool)
    (hw : w.length = base) (hu : u < base) (hdp : ∀ i ∈ dp, i < base) :
    ∀ c < dp.length - 1,
      (evalGates (threshStepAux base u dp).1 w).getD ((threshStepAux base u dp).2.getD c 0) false =
        (w.getD (dp.getD (c + 1) 0) false || (w.getD (dp.getD c 0) false && w.getD u false)) := by
  induction dp generalizing base w with
  | nil => intro c hc; simp at hc
  | cons a rest ih =>
    cases rest with
    | nil => intro c hc; simp at hc
    | cons b tl =>
      intro c hc
      simp only [threshStepAux]
      let g1 : Gate := ⟨GateOp.and, [a, u]⟩
      let g2 : Gate := ⟨GateOp.or, [b, base]⟩
      let w1 := w ++ [w.getD a false && w.getD u false]
      let w2 := w1 ++ [w.getD b false || (w.getD a false && w.getD u false)]
      have hw2_eq : evalGates (g1 :: g2 :: (threshStepAux (base + 2) u (b :: tl)).1) w =
          evalGates (threshStepAux (base + 2) u (b :: tl)).1 w2 := by
        rw [evalGates_cons, evalGates_cons]
        have h1 : g1.op.eval (g1.inputs.map fun i => w.getD i false) = (w.getD a false && w.getD u false) := by
          simp [g1, GateOp.eval]
        have h2 : g2.op.eval (g2.inputs.map fun i => w1.getD i false) =
            (w.getD b false || (w.getD a false && w.getD u false)) := by
          have hb : b < w.length := hw ▸ hdp b (by simp)
          have hwb : w1.getD b false = w.getD b false := by
            simp only [w1, List.getD, List.getElem?_append_left hb]
          have hwbase : w1.getD base false = (w.getD a false && w.getD u false) := by
            rw [← hw]
            exact getD_append_self w (w.getD a false && w.getD u false)
          simp only [g2, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
          rw [hwb, hwbase]
        simp only [h1]
        change evalGates _ (w1 ++ [g2.op.eval (g2.inputs.map fun i => w1.getD i false)]) = _
        rw [h2]
      rw [hw2_eq]
      have hw2_len : w2.length = base + 2 := by simp [w2, w1, hw]
      cases c with
      | zero =>
        simp only [List.getD_cons_zero]
        have hlt : base + 1 < w2.length := by omega
        rw [evalGates_getD_lt _ _ _ hlt]
        have : w1.length = base + 1 := by simp [w1, hw]
        simpa [w2, this] using getD_append_self w1 (w.getD b false || (w.getD a false && w.getD u false))
      | succ c' =>
        simp only [List.getD_cons_succ]
        have hlt_c : c' < (b :: tl).length - 1 := by simp at hc ⊢; omega
        have hih := ih (base + 2) w2 hw2_len (by omega)
          (fun i hi => Nat.lt_trans (hdp i (List.mem_cons_of_mem _ hi)) (by omega)) c' hlt_c
        rw [hih]
        have hkeep : ∀ i < base, w2.getD i false = w.getD i false := by
          intro i hi
          have hi0 : i < w.length := by rw [hw]; exact hi
          have hi1 : i < w1.length := by simp [w1, hw]; omega
          dsimp only [w2, w1]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi1, List.getElem?_append_left hi0, List.getD_eq_getElem?_getD]
        have hget_lt : ∀ m < (b :: tl).length, (b :: tl).getD m 0 < base := by
          intro m hm
          have hmem : (b :: tl).getD m 0 ∈ b :: tl := by
            simp only [List.getD, List.getElem?_eq_getElem hm, Option.getD_some]
            exact List.getElem_mem hm
          exact hdp _ (List.mem_cons_of_mem _ hmem)
        rw [hkeep _ (hget_lt (c' + 1) (by simp at hc ⊢; omega)),
            hkeep _ (hget_lt c' (by simp at hc ⊢; omega)),
            hkeep _ hu]
        simp only [List.getD_cons_succ]

def buildThreshLoop (base : ℕ) : List ℕ → List ℕ → List Gate × List ℕ
  | [], dp => ([], dp)
  | u :: us, dp =>
    let (g1, dp1) := threshStep base u dp
    let (g2, dp2) := buildThreshLoop (base + g1.length) us dp1
    (g1 ++ g2, dp2)

def buildThresh (base w_true w_false k : ℕ) (inWires : List ℕ) : List Gate × ℕ :=
  let (gs, dp) := buildThreshLoop base inWires (w_true :: List.replicate k w_false)
  (gs, dp.getD k w_false)

lemma buildThreshLoop_spec (base k : ℕ) (inWires dp : List ℕ)
    (hdp_len : dp.length = k + 1) (hdp_lt : ∀ i ∈ dp, i < base) :
    (buildThreshLoop base inWires dp).1.length = 2 * k * inWires.length ∧
    (buildThreshLoop base inWires dp).2.length = k + 1 ∧
    IsMono2Gates (buildThreshLoop base inWires dp).1 ∧
    (∀ i ∈ (buildThreshLoop base inWires dp).2, i < base + 2 * k * inWires.length) := by
  induction inWires generalizing base dp with
  | nil =>
    refine ⟨by simp [buildThreshLoop], by simp [buildThreshLoop, hdp_len],
      fun g hg => by simp [buildThreshLoop] at hg,
      fun i hi => by simpa [buildThreshLoop] using hdp_lt i hi⟩
  | cons u us ih =>
    cases dp with
    | nil => simp at hdp_len
    | cons d0 rest =>
      have hs := threshStepAux_spec base u (d0 :: rest)
      have hlen1 : (threshStep base u (d0 :: rest)).1.length = 2 * k := by
        simp [threshStep, hs.1, hdp_len]
      have hlen2 : (threshStep base u (d0 :: rest)).2.length = k + 1 := by
        simp [threshStep, hs.2.1, hdp_len]
      have hlt2 : ∀ i ∈ (threshStep base u (d0 :: rest)).2, i < base + (threshStep base u (d0 :: rest)).1.length := by
        intro i hi
        simp only [threshStep, List.mem_cons] at hi
        rcases hi with rfl | hi
        · have := hdp_lt i (List.mem_cons_self ..); omega
        · rw [hlen1]; have := hs.2.2.2 i hi; simp only [List.length_cons] at hdp_len this; omega
      have hrec := ih (base + (threshStep base u (d0 :: rest)).1.length)
        (threshStep base u (d0 :: rest)).2 hlen2 hlt2
      simp only [buildThreshLoop, List.length_append, List.length_cons]
      refine ⟨by rw [hrec.1, hlen1]; ring, hrec.2.1,
        isMono2Gates_append (by simpa [threshStep] using hs.2.2.1) hrec.2.2.1, ?_⟩
      intro i hi
      have := hrec.2.2.2 i hi
      rw [hlen1] at this
      have : base + 2 * k + 2 * k * us.length = base + 2 * k * (us.length + 1) := by ring
      omega

lemma buildThreshLoop_eval (base k : ℕ) (inWires dp : List ℕ) (w : List Bool)
    (hw : w.length = base) (hdp_len : dp.length = k + 1)
    (hdp_lt : ∀ i ∈ dp, i < base) (hin_lt : ∀ u ∈ inWires, u < base)
    (hdp_val : ∀ c ≤ k, w.getD (dp.getD c 0) false = decide (c ≤ 0)) :
    ∀ c ≤ k,
      (evalGates (buildThreshLoop base inWires dp).1 w).getD ((buildThreshLoop base inWires dp).2.getD c 0) false =
        decide (c ≤ (inWires.filter fun u => w.getD u false).length) := by
  suffices h : ∀ (inWires : List ℕ) (base : ℕ) (dp : List ℕ) (w : List Bool) (acc : ℕ),
      w.length = base → dp.length = k + 1 →
      (∀ i ∈ dp, i < base) → (∀ u ∈ inWires, u < base) →
      (∀ c ≤ k, w.getD (dp.getD c 0) false = decide (c ≤ acc)) →
      ∀ c ≤ k,
        (evalGates (buildThreshLoop base inWires dp).1 w).getD ((buildThreshLoop base inWires dp).2.getD c 0) false =
          decide (c ≤ acc + (inWires.filter fun u => w.getD u false).length) by
    intro c hc
    simpa using h inWires base dp w 0 hw hdp_len hdp_lt hin_lt hdp_val c hc
  intro inWires
  induction inWires with
  | nil =>
    intro base dp w acc _ _ _ _ hval c hc
    simpa [buildThreshLoop, evalGates] using hval c hc
  | cons u us ih =>
    intro base dp w acc hw hdp_len hdp_lt hin_lt hval c hc
    cases dp with
    | nil => simp at hdp_len
    | cons d0 rest =>
      simp only [buildThreshLoop, evalGates_append]
      have hs := threshStepAux_spec base u (d0 :: rest)
      let g1 := (threshStep base u (d0 :: rest)).1
      let dp1 := (threshStep base u (d0 :: rest)).2
      let w1 := evalGates g1 w
      have hw1_len : w1.length = base + g1.length := by
        rw [evalGates_length, hw]
      have hdp1_len : dp1.length = k + 1 := by
        simp [dp1, threshStep, hs.2.1, hdp_len]
      have hdp1_lt : ∀ i ∈ dp1, i < base + g1.length := by
        intro i hi
        simp only [dp1, threshStep, List.mem_cons] at hi
        rcases hi with rfl | hi
        · have := hdp_lt i (List.mem_cons_self ..); omega
        · have := hs.2.2.2 i hi; simp only [g1, threshStep, hs.1]; exact this
      have hus_lt : ∀ v ∈ us, v < base + g1.length := fun v hv =>
        Nat.lt_of_lt_of_le (hin_lt v (List.mem_cons_of_mem _ hv)) (Nat.le_add_right ..)
      have hfilt : (us.filter fun v => w1.getD v false) = (us.filter fun v => w.getD v false) := by
        apply List.filter_congr
        intro v hv
        rw [evalGates_getD_lt _ _ _ (by rw [hw]; exact hin_lt v (List.mem_cons_of_mem _ hv))]
      let acc1 := acc + if w.getD u false then 1 else 0
      have hval1 : ∀ c' ≤ k, w1.getD (dp1.getD c' 0) false = decide (c' ≤ acc1) := by
        intro c' hc'
        cases c' with
        | zero =>
          simp only [dp1, threshStep, List.getD_cons_zero]
          rw [evalGates_getD_lt _ _ _ (by rw [hw]; exact hdp_lt d0 (List.mem_cons_self ..))]
          have h0 := hval 0 (Nat.zero_le k)
          simp only [List.getD_cons_zero] at h0
          rw [h0]
          simp
        | succ m =>
          simp only [dp1, threshStep, List.getD_cons_succ]
          have hm : m < (d0 :: rest).length - 1 := by omega
          have hev := threshStepAux_eval base u (d0 :: rest) w hw (hin_lt u (List.mem_cons_self ..)) hdp_lt m hm
          dsimp only [w1, g1, threshStep]
          rw [hev, hval (m + 1) hc', hval m (by omega)]
          cases hwu : w.getD u false
          · simp only [Bool.and_false, Bool.or_false, acc1, hwu, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          · simp only [Bool.and_true, acc1, hwu, ↓reduceIte]
            by_cases h1 : m + 1 ≤ acc
            · have h2 : m ≤ acc := by omega
              have h3 : m + 1 ≤ acc + 1 := by omega
              simp [h1, h2, h3]
            · by_cases h2 : m ≤ acc
              · have h3 : m + 1 ≤ acc + 1 := by omega
                simp [h1, h2, h3]
              · have h3 : ¬ (m + 1 ≤ acc + 1) := by omega
                simp [h1, h2, h3]
      have hres := ih (base + g1.length) dp1 w1 acc1 hw1_len hdp1_len hdp1_lt hus_lt hval1 c hc
      rw [hres, hfilt]
      dsimp only [acc1]
      by_cases hwu : w.getD u false = true
      · congr 1; congr 1
        simp only [List.filter_cons, hwu, ↓reduceIte, List.length_cons]
        omega
      · have hwuf : w.getD u false = false := Bool.eq_false_iff.mpr hwu
        congr 1; congr 1
        simp only [List.filter_cons, hwuf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

lemma buildThresh_spec (base w_true w_false k : ℕ) (inWires : List ℕ)
    (ht : w_true < base) (hf : w_false < base) :
    (buildThresh base w_true w_false k inWires).1.length = 2 * k * inWires.length ∧
    IsMono2Gates (buildThresh base w_true w_false k inWires).1 ∧
    (buildThresh base w_true w_false k inWires).2 < base + 2 * k * inWires.length := by
  have hdp_len : (w_true :: List.replicate k w_false).length = k + 1 := by simp
  have hdp_lt : ∀ i ∈ (w_true :: List.replicate k w_false), i < base := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ht
    · rw [List.mem_replicate.mp hi |>.2]; exact hf
  have h := buildThreshLoop_spec base k inWires (w_true :: List.replicate k w_false) hdp_len hdp_lt
  refine ⟨h.1, h.2.2.1, ?_⟩
  unfold buildThresh
  have hmem : (buildThreshLoop base inWires (w_true :: List.replicate k w_false)).2.getD k w_false ∈
      (buildThreshLoop base inWires (w_true :: List.replicate k w_false)).2 := by
    have hk : k < (buildThreshLoop base inWires (w_true :: List.replicate k w_false)).2.length := by
      rw [h.2.1]; omega
    simp only [List.getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact List.getElem_mem hk
  exact h.2.2.2 _ hmem

lemma buildThresh_eval (base w_true w_false k : ℕ) (inWires : List ℕ) (w : List Bool)
    (hw : w.length = base) (ht_lt : w_true < base) (hf_lt : w_false < base)
    (ht_val : w.getD w_true false = true) (hf_val : w.getD w_false false = false)
    (hin_lt : ∀ u ∈ inWires, u < base) :
    (evalGates (buildThresh base w_true w_false k inWires).1 w).getD
        (buildThresh base w_true w_false k inWires).2 false =
      decide (k ≤ (inWires.filter fun u => w.getD u false).length) := by
  have hdp_len : (w_true :: List.replicate k w_false).length = k + 1 := by simp
  have hdp_lt : ∀ i ∈ (w_true :: List.replicate k w_false), i < base := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ht_lt
    · rw [List.mem_replicate.mp hi |>.2]; exact hf_lt
  have hdp_val : ∀ c ≤ k, w.getD ((w_true :: List.replicate k w_false).getD c 0) false = decide (c ≤ 0) := by
    intro c hc
    cases c with
    | zero =>
      simp only [List.getD_cons_zero, ht_val]
      rfl
    | succ m =>
      have hm : m < k := by omega
      simp only [List.getD_cons_succ]
      have hrep : (List.replicate k w_false).getD m 0 = w_false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
        simp [hm]
      rw [hrep, hf_val]
      simp
  have hspec := buildThreshLoop_spec base k inWires (w_true :: List.replicate k w_false) hdp_len hdp_lt
  have hev := buildThreshLoop_eval base k inWires (w_true :: List.replicate k w_false) w hw hdp_len hdp_lt hin_lt hdp_val k (le_refl k)
  dsimp only [buildThresh]
  have hget : (buildThreshLoop base inWires (w_true :: List.replicate k w_false)).2.getD k w_false =
      (buildThreshLoop base inWires (w_true :: List.replicate k w_false)).2.getD k 0 := by
    have hk : k < (buildThreshLoop base inWires (w_true :: List.replicate k w_false)).2.length := by
      rw [hspec.2.1]; omega
    simp [List.getD, List.getElem?_eq_getElem hk]
  rw [hget]
  exact hev

def buildMany {α : Type} (base : ℕ) (step : ℕ → α → List Gate × ℕ) : List α → List Gate × List ℕ
  | [] => ([], [])
  | a :: as =>
    let (g1, out1) := step base a
    let (g2, outs) := buildMany (base + g1.length) step as
    (g1 ++ g2, out1 :: outs)

lemma buildMany_spec {α : Type} (base : ℕ) (step : ℕ → α → List Gate × ℕ) (L : List α) (bound : ℕ)
    (hstep : ∀ b a, base ≤ b → a ∈ L → (step b a).1.length ≤ bound ∧ IsMono2Gates (step b a).1 ∧ (step b a).2 < b + (step b a).1.length) :
    (buildMany base step L).1.length ≤ bound * L.length ∧
    (buildMany base step L).2.length = L.length ∧
    IsMono2Gates (buildMany base step L).1 ∧
    (∀ o ∈ (buildMany base step L).2, o < base + (buildMany base step L).1.length) := by
  induction L generalizing base with
  | nil => simp [buildMany, IsMono2Gates]
  | cons a as ih =>
    have h1 := hstep base a (le_refl base) (List.mem_cons_self ..)
    have h2 := ih (base + (step base a).1.length) (fun b x hb hx => hstep b x (by omega) (List.mem_cons_of_mem _ hx))
    simp only [buildMany, List.length_append, List.length_cons]
    refine ⟨?_, by omega, isMono2Gates_append h1.2.1 h2.2.2.1, ?_⟩
    · have : bound * (as.length + 1) = bound + bound * as.length := by ring
      omega
    · intro o ho
      rcases List.mem_cons.mp ho with rfl | ho
      · omega
      · have := h2.2.2.2 o ho; omega

lemma buildMany_eval {α : Type} (base : ℕ) (step : ℕ → α → List Gate × ℕ) (L : List α)
    (w : List Bool) (P : α → Bool)
    (hw : w.length = base)
    (hstep : ∀ b a w1, a ∈ L → w1.length = b → base ≤ b →
      (∀ i < base, w1.getD i false = w.getD i false) →
      (step b a).2 < b + (step b a).1.length ∧
      (evalGates (step b a).1 w1).getD (step b a).2 false = P a) :
    ∀ (idx : ℕ) (hidx : idx < L.length),
      (evalGates (buildMany base step L).1 w).getD ((buildMany base step L).2.getD idx 0) false =
        P L[idx] := by
  suffices h : ∀ (L : List α) (b : ℕ) (w1 : List Bool),
      w1.length = b → base ≤ b →
      (∀ i < base, w1.getD i false = w.getD i false) →
      (∀ b' a w', a ∈ L → w'.length = b' → base ≤ b' →
        (∀ i < base, w'.getD i false = w.getD i false) →
        (step b' a).2 < b' + (step b' a).1.length ∧
        (evalGates (step b' a).1 w').getD (step b' a).2 false = P a) →
      ∀ (idx : ℕ) (hidx : idx < L.length),
        (evalGates (buildMany b step L).1 w1).getD ((buildMany b step L).2.getD idx 0) false =
          P L[idx] by
    exact h L base w hw (le_refl base) (fun _ _ => rfl) hstep
  intro L
  induction L with
  | nil => intro b w1 _ _ _ _ idx hidx; simp at hidx
  | cons a as ih =>
    intro b w1 hw1 hle hkeep hst idx hidx
    simp only [buildMany, evalGates_append]
    have ha := hst b a w1 (List.mem_cons_self ..) hw1 hle hkeep
    let g1 := (step b a).1
    let w2 := evalGates g1 w1
    have hw2_len : w2.length = b + g1.length := by rw [evalGates_length, hw1]
    cases idx with
    | zero =>
      simp only [List.getD_cons_zero, List.getElem_cons_zero]
      rw [evalGates_getD_lt _ _ _ (by rw [hw2_len]; exact ha.1)]
      exact ha.2
    | succ idx' =>
      simp only [List.getD_cons_succ, List.getElem_cons_succ]
      have hkeep2 : ∀ i < base, w2.getD i false = w.getD i false := by
        intro i hi
        rw [evalGates_getD_lt _ _ _ (by omega)]
        exact hkeep i hi
      exact ih (b + g1.length) w2 hw2_len (by omega) hkeep2
        (fun b' x w' hx => hst b' x w' (List.mem_cons_of_mem _ hx)) idx' (by simp at hidx; omega)

def pairsList (N : ℕ) : List (ℕ × ℕ) :=
  (List.range N).flatMap fun a => (List.range N).filterMap fun b => if a < b then some (a, b) else none

lemma pairsList_mem (N a b : ℕ) : (a, b) ∈ pairsList N ↔ a < b ∧ b < N := by
  simp only [pairsList, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨a', ha', b', hb', h⟩
    split_ifs at h with hlt
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hlt, hb'⟩
  · rintro ⟨hab, hbN⟩
    exact ⟨a, by omega, b, hbN, by simp [hab]⟩

lemma pairsList_length (N : ℕ) : 2 * (pairsList N).length = N * (N - 1) := by
  have hnodup : (pairsList N).Nodup := by
    unfold pairsList
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => ?_, ?_⟩
    · apply List.Nodup.filterMap _ (List.nodup_range)
      intro x y z hx hy
      split_ifs at hx hy <;> simp_all
      have h := hx.trans hy.symm
      exact (Prod.mk.inj h).2
    · apply List.Pairwise.imp (fun {a1 a2} hne => ?_) List.nodup_range
      intro p hp1 hp2
      simp only [List.mem_filterMap, List.mem_range] at hp1 hp2
      rcases hp1 with ⟨b1, _, h1⟩
      rcases hp2 with ⟨b2, _, h2⟩
      split_ifs at h1 h2
      simp only [Option.some.injEq] at h1 h2
      have h := h1.trans h2.symm
      exact hne (Prod.mk.inj h).1
  have hcard : (pairsList N).toFinset.card = (pairsList N).length := List.toFinset_card_of_nodup hnodup
  rw [← hcard]
  have heq : (pairsList N).toFinset = (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 < p.2) := by
    ext ⟨a, b⟩
    simp only [List.mem_toFinset, pairsList_mem, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  rw [heq]
  have hsplit : ((Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 < p.2)).card +
      ((Finset.range N ×ˢ Finset.range N).filter (fun p => p.2 < p.1)).card +
      ((Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 = p.2)).card = N * N := by
    have h1 : ((Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 < p.2)).card +
        ((Finset.range N ×ˢ Finset.range N).filter (fun p => ¬ (p.1 < p.2))).card = N * N := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_product, Finset.card_range]
    have h2 : ((Finset.range N ×ˢ Finset.range N).filter (fun p => ¬ (p.1 < p.2))).card =
        ((Finset.range N ×ˢ Finset.range N).filter (fun p => p.2 < p.1)).card +
        ((Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 = p.2)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext ⟨a, b⟩; simp; omega
      · rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp at h1 h2; omega
    omega
  have hsym : ((Finset.range N ×ˢ Finset.range N).filter (fun p => p.2 < p.1)).card =
      ((Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 < p.2)).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨a, b⟩ h; simp at h ⊢; exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
    · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ heq; simp at heq; exact Prod.ext heq.2 heq.1
    · intro ⟨a, b⟩ h; refine ⟨(b, a), ?_, rfl⟩; simp at h ⊢; exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
  have hdiag : ((Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 = p.2)).card = N := by
    have : (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 = p.2) =
        (Finset.range N).image (fun a => (a, a)) := by
      ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
      · rintro ⟨c, hc, rfl, rfl⟩; exact ⟨⟨hc, hc⟩, rfl⟩
    rw [this, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_range]
  rw [hsym, hdiag] at hsplit
  cases N with
  | zero => simp at hsplit ⊢
  | succ m =>
    have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    simp only [Nat.add_sub_cancel]
    omega

lemma filter_range_other_len (N a b : ℕ) (hab : a < b) (hb : b < N) :
    ((List.range N).filter fun r => r != a && r != b).length = N - 2 := by
  have hnodup : ((List.range N).filter fun r => r != a && r != b).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnodup]
  have heq : ((List.range N).filter fun r => r != a && r != b).toFinset =
      ((Finset.range N).erase a).erase b := by
    ext r
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq,
      Finset.mem_erase, Finset.mem_range]
    tauto
  rw [heq, Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_range]
  · omega
  · exact Finset.mem_range.mpr (by omega)
  · exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hb⟩

lemma filter_range_other_count (N a b : ℕ) (x : Fin N → Bool) :
    (((List.range N).filter fun r => r != a && r != b).filter fun u => (List.ofFn x).getD u false).length =
      (Finset.univ.filter fun r : Fin N => r.val ≠ a ∧ r.val ≠ b ∧ x r = true).card := by
  have hnodup : (((List.range N).filter fun r => r != a && r != b).filter fun u => (List.ofFn x).getD u false).Nodup :=
    List.Nodup.filter _ (List.Nodup.filter _ List.nodup_range)
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij (fun u hu => ⟨u, by
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hu
    exact hu.1.1⟩) ?_ ?_ ?_
  · intro u hu
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq] at hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hu.1.2.1, hu.1.2.2, ?_⟩
    have hget : (List.ofFn x).getD u false = x ⟨u, hu.1.1⟩ := by
      simp [List.getD, List.getElem?_ofFn, hu.1.1]
    rw [← hget]
    exact hu.2
  · intro u1 _ u2 _ heq
    exact congrArg Fin.val heq
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    refine ⟨r.val, ?_, by ext; rfl⟩
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq]
    have hget : (List.ofFn x).getD r.val false = x r := by
      simp [List.getD, List.getElem?_ofFn, r.isLt]
    exact ⟨⟨r.isLt, hr.1, hr.2.1⟩, by rw [hget]; exact hr.2.2⟩

lemma list_idx_lookup {α : Type} [DecidableEq α] (L : List α) (a : α) (ha : a ∈ L) :
    ∃ idx < L.length, L.getD idx a = a := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | htl
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨idx, hlt, heq⟩ := ih htl
      exact ⟨idx + 1, by simp; omega, by simpa using heq⟩

lemma main_case (N j s : ℕ) (D : Circuit) (f : (Fin N → Bool) → Bool)
    (hN2 : 2 ≤ N) (hjN : j < N)
    (hf_mono : ∀ x y : Fin N → Bool, (∀ i : Fin N, x i = true → y i = true) → f x = true → f y = true)
    (hD_mono : Monotone2 D) (hD_size : D.size ≤ 2 * s)
    (hD_eval : ∀ y : Fin N → Bool, D.eval (List.ofFn y ++ List.ofFn (fun i : Fin N => !y i)) = f y) :
    ∃ M : Circuit, Monotone2 M ∧ M.size ≤ N * (4 * s + 2) + N ^ 4 + 2 * N ^ 2 ∧
      (∀ x : Fin N → Bool,
        (Finset.univ.filter (fun i : Fin N => x i = true)).card = j ∨
        (Finset.univ.filter (fun i : Fin N => x i = true)).card = j + 1 →
        M.eval (List.ofFn x) = f x) ∧
      (∀ x : Fin N → Bool, j + 2 ≤ (Finset.univ.filter (fun i : Fin N => x i = true)).card →
        f x = true → M.eval (List.ofFn x) = true) ∧
      (∀ x : Fin N → Bool, (Finset.univ.filter (fun i : Fin N => x i = true)).card < j →
        M.eval (List.ofFn x) = true → f x = true) := by

  let gConst : List Gate := [⟨GateOp.and, []⟩, ⟨GateOp.or, []⟩]
  let wTrue := N
  let wFalse := N + 1
  let base1 := N + 2
  have hgConst_mono : IsMono2Gates gConst := by
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨Or.inl rfl, by decide⟩
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨Or.inr rfl, by decide⟩
      · simp at hg

  let pairs := pairsList N
  let pairStep : ℕ → ℕ × ℕ → List Gate × ℕ := fun b p =>
    if 1 ≤ j ∧ j ≤ N - 2 then
      buildThresh b wTrue wFalse j ((List.range N).filter fun r => r != p.1 && r != p.2)
    else if j = 0 then ([], wTrue) else ([], wFalse)
  let pRes := buildMany base1 pairStep pairs
  let gPairs := pRes.1
  let pOuts := pRes.2
  let base2 := base1 + gPairs.length
  have hpSpec := buildMany_spec base1 pairStep pairs (if 1 ≤ j ∧ j ≤ N - 2 then 2 * (N - 2) * (N - 2) else 0) (by
    intro b p hbase hp
    rcases p with ⟨pa, pb⟩
    have ⟨hab, hbN⟩ := (pairsList_mem N pa pb).mp hp
    dsimp only [pairStep]
    split_ifs with h1 h2
    · have hts := buildThresh_spec b wTrue wFalse j ((List.range N).filter fun r => r != pa && r != pb)
        (by dsimp only [wTrue, base1] at hbase ⊢; omega) (by dsimp only [wFalse, base1] at hbase ⊢; omega)
      have hfl := filter_range_other_len N pa pb hab hbN
      rw [hfl] at hts
      refine ⟨?_, hts.2.1, ?_⟩
      · rw [hts.1]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1.2)
      · rw [hts.1]; exact hts.2.2
    · exact ⟨le_refl 0, fun _ h => by simp at h, by dsimp only [wTrue, base1] at hbase ⊢; simp; omega⟩
    · exact ⟨le_refl 0, fun _ h => by simp at h, by dsimp only [wFalse, base1] at hbase ⊢; simp; omega⟩)

  let tWire : ℕ → ℕ → ℕ := fun g i =>
    let p := (min g i, max g i)
    match pairs.findIdx? (fun q => q == p) with
    | some idx => pOuts.getD idx wFalse
    | none => wFalse
  have htWire_lt : ∀ g i, tWire g i < base2 := by
    intro g i
    dsimp only [tWire]
    cases hf : pairs.findIdx? (fun q => q == (min g i, max g i)) with
    | none => dsimp only [base2, base1, wFalse]; omega
    | some idx =>
      dsimp only
      by_cases hlt : idx < pOuts.length
      · have hmem : pOuts.getD idx wFalse ∈ pOuts := by
          simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact List.getElem_mem hlt
        exact hpSpec.2.2.2 _ hmem
      · have hnone : pOuts.getD idx wFalse = wFalse := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : pOuts.length ≤ idx)]; rfl
        rw [hnone]; dsimp only [base2, base1, wFalse]; omega

  let copyStep : ℕ → ℕ → List Gate × ℕ := fun b g =>
    let imap0 : ℕ → ℕ := fun k =>
      if k < N then (if k = g then wFalse else k)
      else (if k - N = g then wTrue else tWire g (k - N))
    let imap1 : ℕ → ℕ := fun k =>
      if k < N then (if k = g then wTrue else k)
      else (if k - N = g then wFalse else tWire g (k - N))
    let gs0 := remapGates (2 * N) b imap0 D.gates
    let out0 := remapOut (2 * N) b wFalse imap0 D
    let b1 := b + gs0.length
    let gs1 := remapGates (2 * N) b1 imap1 D.gates
    let out1 := remapOut (2 * N) b1 wFalse imap1 D
    let b2 := b1 + gs1.length
    let gAnd : Gate := ⟨GateOp.and, [g, out1]⟩
    let gOr : Gate := ⟨GateOp.or, [out0, b2]⟩
    (gs0 ++ gs1 ++ [gAnd, gOr], b2 + 1)
  let cRes := buildMany base2 copyStep (List.range N)
  let gCopies := cRes.1
  let mWires := cRes.2
  let base3 := base2 + gCopies.length
  have hcSpec := buildMany_spec base2 copyStep (List.range N) (2 * D.gates.length + 2) (by
    intro b g _ hg
    have hgN : g < N := List.mem_range.mp hg
    dsimp only [copyStep]
    refine ⟨by simp [remapGates_length]; omega, ?_, by simp [remapGates_length]; omega⟩
    refine isMono2Gates_append (isMono2Gates_append (remapGates_mono2 _ _ _ _ hD_mono) (remapGates_mono2 _ _ _ _ hD_mono)) ?_
    intro gt hgt
    rcases List.mem_cons.mp hgt with rfl | hgt
    · exact ⟨Or.inl rfl, by simp⟩
    · rcases List.mem_cons.mp hgt with rfl | hgt
      · exact ⟨Or.inr rfl, by simp⟩
      · simp at hgt)

  let fRes := buildThresh base3 wTrue wFalse (N - j) mWires
  let gFinal := fRes.1
  let outFinal := fRes.2
  let M : Circuit := ⟨gConst ++ gPairs ++ gCopies ++ gFinal, outFinal⟩
  have hfSpec := buildThresh_spec base3 wTrue wFalse (N - j) mWires
    (by simp [base3, base2, base1, wTrue]; omega) (by simp [base3, base2, base1, wFalse]; omega)

  have hM_mono : Monotone2 M := by
    exact isMono2Gates_append (isMono2Gates_append (isMono2Gates_append hgConst_mono hpSpec.2.2.1) hcSpec.2.2.1) hfSpec.2.1

  have hM_size : M.size ≤ N * (4 * s + 2) + N ^ 4 + 2 * N ^ 2 := by
    change (gConst ++ gPairs ++ gCopies ++ gFinal).length ≤ _
    simp only [List.length_append]
    have hlenC : gConst.length = 2 := rfl
    have hlenP : gPairs.length + 2 ≤ N ^ 4 := by
      have h1 := hpSpec.1
      split_ifs at h1 with hcond
      · have hpl := pairsList_length N
        have hN3 : 3 ≤ N := by omega
        have hmul : 2 * gPairs.length ≤ 2 * (N * (N - 1) * (N - 2) * (N - 2)) := by
          calc 2 * gPairs.length
              ≤ 2 * (2 * (N - 2) * (N - 2) * pairs.length) := Nat.mul_le_mul_left 2 h1
            _ = 2 * (N - 2) * (N - 2) * (2 * pairs.length) := by ring
            _ = 2 * (N - 2) * (N - 2) * (N * (N - 1)) := by rw [hpl]
            _ = 2 * (N * (N - 1) * (N - 2) * (N - 2)) := by ring
        have hgP : gPairs.length ≤ N * (N - 1) * (N - 2) * (N - 2) := by omega
        have hpoly : N * (N - 1) * (N - 2) * (N - 2) + 2 ≤ N ^ 4 := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN3
          have : (3 + k) * (3 + k - 1) * (3 + k - 2) * (3 + k - 2) =
              (3 + k) * (2 + k) * (1 + k) * (1 + k) := by
            have h1' : 3 + k - 1 = 2 + k := by omega
            have h2' : 3 + k - 2 = 1 + k := by omega
            rw [h1', h2']
          rw [this]
          have : (3 + k) ^ 4 = (3 + k) * (2 + k) * (1 + k) * (1 + k) +
              (5 * k ^ 3 + 37 * k ^ 2 + 91 * k + 75) := by ring
          omega
        omega
      · have hgp0 : gPairs.length = 0 := by simpa using h1
        have h2pow : 2 ≤ N ^ 4 := by
          calc 2 ≤ 2 ^ 4 := by decide
            _ ≤ N ^ 4 := Nat.pow_le_pow_left hN2 4
        omega
    have hlenCp : gCopies.length ≤ N * (4 * s + 2) := by
      have h1 := hcSpec.1
      rw [List.length_range] at h1
      have hD2 : 2 * D.gates.length + 2 ≤ 4 * s + 2 := by
        change D.gates.length ≤ 2 * s at hD_size
        omega
      calc gCopies.length ≤ (2 * D.gates.length + 2) * N := h1
        _ = N * (2 * D.gates.length + 2) := Nat.mul_comm ..
        _ ≤ N * (4 * s + 2) := Nat.mul_le_mul_left N hD2
    have hlenF : gFinal.length ≤ 2 * N ^ 2 := by
      rw [hfSpec.1, hcSpec.2.1, List.length_range]
      calc 2 * (N - j) * N ≤ 2 * N * N := Nat.mul_le_mul_right N (Nat.mul_le_mul_left 2 (Nat.sub_le N j))
        _ = 2 * N ^ 2 := by ring
    omega

  have hEvalM : ∀ x : Fin N → Bool,
      let w0 := List.ofFn x
      let w1 := evalGates gConst w0
      let w2 := evalGates gPairs w1
      let w3 := evalGates gCopies w2
      let w4 := evalGates gFinal w3

      M.eval w0 = decide (N - j ≤ (Finset.univ.filter fun g : Fin N =>
        let tval : Fin N → Bool := fun i =>
          decide (j ≤ (Finset.univ.filter fun r : Fin N => r.val ≠ g.val ∧ r.val ≠ i.val ∧ x r = true).card)
        let inp0 : List Bool := List.ofFn (fun i : Fin N => if i = g then false else x i) ++
          List.ofFn (fun i : Fin N => if i = g then true else tval i)
        let inp1 : List Bool := List.ofFn (fun i : Fin N => if i = g then true else x i) ++
          List.ofFn (fun i : Fin N => if i = g then false else tval i)
        (D.eval inp0 || (x g && D.eval inp1)) = true).card) := by
    intro x
    let w0 := List.ofFn x
    let w1 := evalGates gConst w0
    let w2 := evalGates gPairs w1
    let w3 := evalGates gCopies w2
    let w4 := evalGates gFinal w3
    have hw0_len : w0.length = N := List.length_ofFn
    have hw1_len : w1.length = base1 := by simp [w1, evalGates_length, hw0_len, gConst, base1]
    have hw2_len : w2.length = base2 := by simp [w2, evalGates_length, hw1_len, base2]
    have hw3_len : w3.length = base3 := by simp [w3, evalGates_length, hw2_len, base3]
    have hw1_inp : ∀ (i : ℕ) (hi : i < N), w1.getD i false = x ⟨i, hi⟩ := by
      intro i hi
      rw [evalGates_getD_lt _ _ _ (by omega)]
      simp [w0, List.getD, List.getElem?_ofFn, hi]
    have hw1_t : w1.getD wTrue false = true := by
      simp [w1, gConst, evalGates, GateOp.eval, wTrue, List.getD, hw0_len]
    have hw1_f : w1.getD wFalse false = false := by
      simp [w1, gConst, evalGates, GateOp.eval, wFalse, List.getD, hw0_len]

    have hw2_keep : ∀ i < base1, w2.getD i false = w1.getD i false :=
      fun i hi => evalGates_getD_lt _ _ _ (by omega)
    have hw2_pairs : ∀ idx < pairs.length,
        w2.getD (pOuts.getD idx 0) false =
          decide (j ≤ (Finset.univ.filter fun r : Fin N =>
            r.val ≠ (pairs.getD idx (0, 0)).1 ∧ r.val ≠ (pairs.getD idx (0, 0)).2 ∧ x r = true).card) := by
      have hbm := buildMany_eval base1 pairStep pairs w1
        (fun p => decide (j ≤ (Finset.univ.filter fun r : Fin N => r.val ≠ p.1 ∧ r.val ≠ p.2 ∧ x r = true).card))
        hw1_len (by
          intro b p w' hp hw' hle hkp
          rcases p with ⟨pa, pb⟩
          have ⟨hab, hbN⟩ := (pairsList_mem N pa pb).mp hp
          dsimp only [pairStep]
          split_ifs with h1 h2
          · have hts := buildThresh_spec b wTrue wFalse j ((List.range N).filter fun r => r != pa && r != pb)
              (by dsimp only [wTrue, base1] at hle ⊢; omega) (by dsimp only [wFalse, base1] at hle ⊢; omega)
            have hev := buildThresh_eval b wTrue wFalse j ((List.range N).filter fun r => r != pa && r != pb) w'
              hw' (by dsimp only [wTrue, base1] at hle ⊢; omega) (by dsimp only [wFalse, base1] at hle ⊢; omega)
              (by rw [hkp wTrue (by dsimp only [wTrue, base1]; omega), hw1_t])
              (by rw [hkp wFalse (by dsimp only [wFalse, base1]; omega), hw1_f])
              (by intro u hu; have := List.mem_range.mp (List.mem_filter.mp hu).1; dsimp only [base1] at hle; omega)
            refine ⟨by rw [hts.1]; exact hts.2.2, ?_⟩
            rw [hev]
            have hfc : (((List.range N).filter fun r => r != pa && r != pb).filter fun u => w'.getD u false) =
                (((List.range N).filter fun r => r != pa && r != pb).filter fun u => w0.getD u false) := by
              apply List.filter_congr
              intro u hu
              have huN : u < N := List.mem_range.mp (List.mem_filter.mp hu).1
              rw [hkp u (by dsimp only [base1]; omega), evalGates_getD_lt _ _ _ (by omega)]
            rw [hfc, filter_range_other_count]
          · subst h2
            refine ⟨by dsimp only [wTrue, base1] at hle ⊢; simp; omega, ?_⟩
            rw [evalGates_nil, hkp wTrue (by dsimp only [wTrue, base1]; omega), hw1_t]
            simp
          · have hjgt : N - 2 < j := by omega
            have hcard_le : (Finset.univ.filter fun r : Fin N => r.val ≠ pa ∧ r.val ≠ pb ∧ x r = true).card ≤ N - 2 := by
              have hsub : (Finset.univ.filter fun r : Fin N => r.val ≠ pa ∧ r.val ≠ pb ∧ x r = true) ⊆
                  ((Finset.univ.erase ⟨pa, by omega⟩).erase ⟨pb, hbN⟩) := by
                intro r hr
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
                simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff]
                exact ⟨hr.2.1, hr.1⟩
              have hc := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_fin] at hc
              · omega
              · exact Finset.mem_univ _
              · exact Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff]; omega, Finset.mem_univ _⟩
            have hdec : decide (j ≤ (Finset.univ.filter fun r : Fin N => r.val ≠ pa ∧ r.val ≠ pb ∧ x r = true).card) = false :=
              decide_eq_false (by omega)
            refine ⟨by dsimp only [wFalse, base1] at hle ⊢; simp; omega, ?_⟩
            rw [evalGates_nil, hkp wFalse (by dsimp only [wFalse, base1]; omega), hw1_f, hdec])
      intro idx hidx
      have hres := hbm idx hidx
      have hget : pairs[idx] = pairs.getD idx (0, 0) := by
        simp [List.getD, List.getElem?_eq_getElem hidx]
      rw [← hget]
      exact hres

    have hw2_tWire : ∀ (g i : Fin N), g ≠ i →
        w2.getD (tWire g.val i.val) false =
          decide (j ≤ (Finset.univ.filter fun r : Fin N => r.val ≠ g.val ∧ r.val ≠ i.val ∧ x r = true).card) := by
      intro g i hgi
      have hne : g.val ≠ i.val := fun h => hgi (Fin.ext h)
      have hmem : (min g.val i.val, max g.val i.val) ∈ pairs := by
        rw [pairsList_mem]
        constructor <;> omega
      dsimp only [tWire]
      cases hf : pairs.findIdx? (fun q => q == (min g.val i.val, max g.val i.val)) with
      | none =>
        exfalso
        have hnone := List.findIdx?_eq_none_iff.mp hf (min g.val i.val, max g.val i.val) hmem
        simp at hnone
      | some idx =>
        dsimp only
        have hsat := List.findIdx?_eq_some_iff_getElem.mp hf
        have hlt : idx < pairs.length := hsat.1
        have hp_eq : pairs.getD idx (0, 0) = (min g.val i.val, max g.val i.val) := by
          simp only [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact beq_iff_eq.mp hsat.2.1
        have hget_out : pOuts.getD idx wFalse = pOuts.getD idx 0 := by
          have : idx < pOuts.length := by rw [hpSpec.2.1]; exact hlt
          simp [List.getD, List.getElem?_eq_getElem this]
        rw [hget_out, hw2_pairs idx hlt, hp_eq]
        congr 1; congr 1; congr 1
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> (rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, h3⟩)

    let Mfun : Fin N → Bool := fun g =>
      let tval : Fin N → Bool := fun i =>
        decide (j ≤ (Finset.univ.filter fun r : Fin N => r.val ≠ g.val ∧ r.val ≠ i.val ∧ x r = true).card)
      let inp0 : List Bool := List.ofFn (fun i : Fin N => if i = g then false else x i) ++
        List.ofFn (fun i : Fin N => if i = g then true else tval i)
      let inp1 : List Bool := List.ofFn (fun i : Fin N => if i = g then true else x i) ++
        List.ofFn (fun i : Fin N => if i = g then false else tval i)
      D.eval inp0 || (x g && D.eval inp1)
    have hw3_copies : ∀ g : Fin N, w3.getD (mWires.getD g.val 0) false = Mfun g := by
      have hbm := buildMany_eval base2 copyStep (List.range N) w2
        (fun g => if h : g < N then Mfun ⟨g, h⟩ else false)
        hw2_len (by
          intro b g w' hg hw' hle hkp
          have hgN : g < N := List.mem_range.mp hg
          let gf : Fin N := ⟨g, hgN⟩
          let tval : Fin N → Bool := fun i =>
            decide (j ≤ (Finset.univ.filter fun r : Fin N => r.val ≠ g ∧ r.val ≠ i.val ∧ x r = true).card)
          let inp0 : List Bool := List.ofFn (fun i : Fin N => if i = gf then false else x i) ++
            List.ofFn (fun i : Fin N => if i = gf then true else tval i)
          let inp1 : List Bool := List.ofFn (fun i : Fin N => if i = gf then true else x i) ++
            List.ofFn (fun i : Fin N => if i = gf then false else tval i)
          let imap0 : ℕ → ℕ := fun k =>
            if k < N then (if k = g then wFalse else k)
            else (if k - N = g then wTrue else tWire g (k - N))
          let imap1 : ℕ → ℕ := fun k =>
            if k < N then (if k = g then wTrue else k)
            else (if k - N = g then wFalse else tWire g (k - N))
          have himap0_lt : ∀ k < 2 * N, imap0 k < b := by
            intro k hk
            dsimp only [imap0]
            split_ifs
            · omega
            · omega
            · omega
            · exact Nat.lt_of_lt_of_le (htWire_lt g (k - N)) hle
          have himap1_lt : ∀ k < 2 * N, imap1 k < b := by
            intro k hk
            dsimp only [imap1]
            split_ifs
            · omega
            · omega
            · omega
            · exact Nat.lt_of_lt_of_le (htWire_lt g (k - N)) hle
          have hagr0 : ∀ k < 2 * N, w'.getD (imap0 k) false = inp0.getD k false := by
            intro k hk
            dsimp only [imap0, inp0]
            by_cases hkN : k < N
            · rw [if_pos hkN]
              have hleft : (List.ofFn (fun i : Fin N => if i = gf then false else x i) ++
                  List.ofFn (fun i : Fin N => if i = gf then true else tval i)).getD k false =
                  if (⟨k, hkN⟩ : Fin N) = gf then false else x ⟨k, hkN⟩ := by
                rw [List.getD, List.getElem?_append_left (by simp [hkN]), List.getElem?_ofFn]
                simp [hkN]
              rw [hleft]
              by_cases hkg : k = g
              · subst hkg
                rw [if_pos rfl, if_pos (by ext; rfl), hkp wFalse (by omega), hw2_keep wFalse (by omega), hw1_f]
              · rw [if_neg hkg, if_neg (by intro h; exact hkg (congrArg Fin.val h)),
                    hkp k (by omega), hw2_keep k (by omega), hw1_inp k hkN]
            · rw [if_neg hkN]
              have hk2 : k - N < N := by omega
              have hright : (List.ofFn (fun i : Fin N => if i = gf then false else x i) ++
                  List.ofFn (fun i : Fin N => if i = gf then true else tval i)).getD k false =
                  if (⟨k - N, hk2⟩ : Fin N) = gf then true else tval ⟨k - N, hk2⟩ := by
                rw [List.getD, List.getElem?_append_right (by simp; omega)]
                simp [List.getElem?_ofFn, hk2]
              rw [hright]
              by_cases hkg : k - N = g
              · rw [if_pos hkg, if_pos (by ext; exact hkg), hkp wTrue (by omega), hw2_keep wTrue (by omega), hw1_t]
              · rw [if_neg hkg, if_neg (by intro h; exact hkg (congrArg Fin.val h)),
                    hkp _ (htWire_lt g (k - N))]
                exact hw2_tWire gf ⟨k - N, hk2⟩ (fun h => hkg (congrArg Fin.val h).symm)
          have hagr1 : ∀ k < 2 * N, w'.getD (imap1 k) false = inp1.getD k false := by
            intro k hk
            dsimp only [imap1, inp1]
            by_cases hkN : k < N
            · rw [if_pos hkN]
              have hleft : (List.ofFn (fun i : Fin N => if i = gf then true else x i) ++
                  List.ofFn (fun i : Fin N => if i = gf then false else tval i)).getD k false =
                  if (⟨k, hkN⟩ : Fin N) = gf then true else x ⟨k, hkN⟩ := by
                rw [List.getD, List.getElem?_append_left (by simp [hkN]), List.getElem?_ofFn]
                simp [hkN]
              rw [hleft]
              by_cases hkg : k = g
              · subst hkg
                rw [if_pos rfl, if_pos (by ext; rfl), hkp wTrue (by omega), hw2_keep wTrue (by omega), hw1_t]
              · rw [if_neg hkg, if_neg (by intro h; exact hkg (congrArg Fin.val h)),
                    hkp k (by omega), hw2_keep k (by omega), hw1_inp k hkN]
            · rw [if_neg hkN]
              have hk2 : k - N < N := by omega
              have hright : (List.ofFn (fun i : Fin N => if i = gf then true else x i) ++
                  List.ofFn (fun i : Fin N => if i = gf then false else tval i)).getD k false =
                  if (⟨k - N, hk2⟩ : Fin N) = gf then false else tval ⟨k - N, hk2⟩ := by
                rw [List.getD, List.getElem?_append_right (by simp; omega)]
                simp [List.getElem?_ofFn, hk2]
              rw [hright]
              by_cases hkg : k - N = g
              · rw [if_pos hkg, if_pos (by ext; exact hkg), hkp wFalse (by omega), hw2_keep wFalse (by omega), hw1_f]
              · rw [if_neg hkg, if_neg (by intro h; exact hkg (congrArg Fin.val h)),
                    hkp _ (htWire_lt g (k - N))]
                exact hw2_tWire gf ⟨k - N, hk2⟩ (fun h => hkg (congrArg Fin.val h).symm)
          dsimp only [copyStep]
          refine ⟨by simp [remapGates_length]; omega, ?_⟩
          rw [dif_pos hgN]
          let gs0 := remapGates (2 * N) b imap0 D.gates
          let out0 := remapOut (2 * N) b wFalse imap0 D
          let b1 := b + gs0.length
          let gs1 := remapGates (2 * N) b1 imap1 D.gates
          let out1 := remapOut (2 * N) b1 wFalse imap1 D
          let b2 := b1 + gs1.length
          let wa := evalGates gs0 w'
          let wb := evalGates gs1 wa
          have hwa_len : wa.length = b1 := by rw [evalGates_length, hw']
          have hwb_len : wb.length = b2 := by rw [evalGates_length, hwa_len]
          have hout0_lt : out0 < b1 := by
            dsimp only [b1, gs0]
            rw [remapGates_length]
            exact remapOut_lt (2 * N) b wFalse imap0 D himap0_lt (by omega)
          have hout1_lt : out1 < b2 := by
            dsimp only [b2, gs1]
            rw [remapGates_length]
            exact remapOut_lt (2 * N) b1 wFalse imap1 D
              (fun k hk => Nat.lt_of_lt_of_le (himap1_lt k hk) (Nat.le_add_right ..)) (by omega)
          have hout0_val : wa.getD out0 false = D.eval inp0 :=
            evalGates_remap_out (2 * N) b wFalse imap0 D w' inp0 hw' (by simp [inp0]; omega)
              himap0_lt (by omega) (by rw [hkp wFalse (by omega), hw2_keep wFalse (by omega), hw1_f]) hagr0
          have hout1_val : wb.getD out1 false = D.eval inp1 :=
            evalGates_remap_out (2 * N) b1 wFalse imap1 D wa inp1 hwa_len (by simp [inp1]; omega)
              (fun k hk => Nat.lt_of_lt_of_le (himap1_lt k hk) (Nat.le_add_right ..)) (by omega)
              (by rw [evalGates_getD_lt _ _ _ (by omega), hkp wFalse (by omega), hw2_keep wFalse (by omega), hw1_f])
              (fun k hk => by rw [evalGates_getD_lt _ _ _ (by rw [hw']; exact himap1_lt k hk)]; exact hagr1 k hk)
          have hwb_out0 : wb.getD out0 false = D.eval inp0 := by
            rw [evalGates_getD_lt _ _ _ (by rw [hwa_len]; exact hout0_lt), hout0_val]
          have hwb_g : wb.getD g false = x gf := by
            rw [evalGates_getD_lt _ _ _ (by omega), evalGates_getD_lt _ _ _ (by omega),
                hkp g (by omega), hw2_keep g (by omega), hw1_inp g hgN]
          rw [evalGates_append, evalGates_append]
          change (evalGates [⟨GateOp.and, [g, out1]⟩, ⟨GateOp.or, [out0, b2]⟩] wb).getD (b2 + 1) false = _
          rw [evalGates_cons, evalGates_cons, evalGates_nil]
          have hand_v : GateOp.and.eval ([g, out1].map fun i => wb.getD i false) = (x gf && D.eval inp1) := by
            simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
            rw [hwb_g, hout1_val]
          rw [hand_v]
          have hor_v : GateOp.or.eval ([out0, b2].map fun i => (wb ++ [x gf && D.eval inp1]).getD i false) =
              (D.eval inp0 || (x gf && D.eval inp1)) := by
            have h1 : (wb ++ [x gf && D.eval inp1]).getD out0 false = D.eval inp0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
              exact hwb_out0
            have h2 : (wb ++ [x gf && D.eval inp1]).getD b2 false = (x gf && D.eval inp1) := by
              rw [← hwb_len]
              exact getD_append_self wb (x gf && D.eval inp1)
            simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
            rw [h1, h2]
          rw [hor_v]
          have hlen_c : (wb ++ [x gf && D.eval inp1]).length = b2 + 1 := by simp [hwb_len]
          rw [← hlen_c]
          exact getD_append_self (wb ++ [x gf && D.eval inp1]) (D.eval inp0 || (x gf && D.eval inp1))
      )
      intro g
      have hres := hbm g.val (by simp [g.isLt])
      have hget : (List.range N)[g.val]'(by simp [g.isLt]) = g.val := by simp
      rw [hget, dif_pos g.isLt] at hres
      exact hres

    change (evalGates (gConst ++ gPairs ++ gCopies ++ gFinal) w0).getD outFinal false = _
    rw [evalGates_append, evalGates_append, evalGates_append]
    change (evalGates gFinal w3).getD outFinal false = _
    have hfev := buildThresh_eval base3 wTrue wFalse (N - j) mWires w3 hw3_len
      (by simp [base3, base2, base1, wTrue]; omega)
      (by simp [base3, base2, base1, wFalse]; omega)
      (by rw [evalGates_getD_lt _ _ _ (by omega), hw2_keep wTrue (by omega), hw1_t])
      (by rw [evalGates_getD_lt _ _ _ (by omega), hw2_keep wFalse (by omega), hw1_f])
      hcSpec.2.2.2
    rw [hfev]
    congr 1; congr 1

    have hmlen : mWires.length = N := by rw [hcSpec.2.1, List.length_range]
    have hmap_eq : mWires.map (fun u => w3.getD u false) = List.ofFn Mfun := by
      apply List.ext_getElem (by simp [hmlen])
      intro i hi1 hi2
      have hi_m : i < mWires.length := by simp at hi1; exact hi1
      simp only [List.getElem_map, List.getElem_ofFn]
      have hget : mWires.getD i 0 = mWires[i]'hi_m := by
        simp [List.getD, List.getElem?_eq_getElem hi_m]
      rw [← hget]
      exact hw3_copies ⟨i, by simp at hi2; exact hi2⟩
    have hfl1 : (mWires.filter fun u => w3.getD u false).length = ((List.ofFn Mfun).filter id).length := by
      rw [← hmap_eq, List.filter_map, List.length_map]
      congr 1
    rw [hfl1]
    have hfl2 : ((List.ofFn Mfun).filter id).length = (Finset.univ.filter fun g : Fin N => Mfun g = true).card := by
      have hcnt : ((List.ofFn Mfun).filter id).length = (List.ofFn Mfun).count true := by
        rw [List.count_eq_length_filter]
        congr 1
      rw [hcnt]
      have : (Finset.univ.filter fun g : Fin N => Mfun g = true).card =
          ((List.finRange N).filter fun g => Mfun g).length := by
        rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_finRange N))]
        congr 1; ext g; simp
      rw [this, List.ofFn_eq_map, List.count_eq_length_filter, List.filter_map, List.length_map]
      congr 1
    exact hfl2

  have hMg_props : ∀ (x : Fin N → Bool) (g : Fin N),
      let tval : Fin N → Bool := fun i =>
        decide (j ≤ (Finset.univ.filter fun r : Fin N => r.val ≠ g.val ∧ r.val ≠ i.val ∧ x r = true).card)
      let inp0 : List Bool := List.ofFn (fun i : Fin N => if i = g then false else x i) ++
        List.ofFn (fun i : Fin N => if i = g then true else tval i)
      let inp1 : List Bool := List.ofFn (fun i : Fin N => if i = g then true else x i) ++
        List.ofFn (fun i : Fin N => if i = g then false else tval i)
      let mg := D.eval inp0 || (x g && D.eval inp1)
      let wg := (Finset.univ.filter fun r : Fin N => r ≠ g ∧ x r = true).card
      (wg = j → mg = f x) ∧
      (j < wg → f x = true → mg = true) ∧
      (wg < j → mg = true → f x = true) := by
    intro x g
    dsimp only
    let x0 : Fin N → Bool := fun i => if i = g then false else x i
    let x1 : Fin N → Bool := fun i => if i = g then true else x i
    let tval : Fin N → Bool := fun i =>
      decide (j ≤ (Finset.univ.filter fun r : Fin N => r.val ≠ g.val ∧ r.val ≠ i.val ∧ x r = true).card)
    let inp0 : List Bool := List.ofFn x0 ++ List.ofFn (fun i : Fin N => if i = g then true else tval i)
    let inp1 : List Bool := List.ofFn x1 ++ List.ofFn (fun i : Fin N => if i = g then false else tval i)
    let wg := (Finset.univ.filter fun r : Fin N => r ≠ g ∧ x r = true).card
    have hcard_rel : ∀ i : Fin N, i ≠ g →
        (Finset.univ.filter fun r : Fin N => r.val ≠ g.val ∧ r.val ≠ i.val ∧ x r = true).card =
          wg - if x i = true then 1 else 0 := by
      intro i hig
      have hset : (Finset.univ.filter fun r : Fin N => r.val ≠ g.val ∧ r.val ≠ i.val ∧ x r = true) =
          (Finset.univ.filter fun r : Fin N => r ≠ g ∧ x r = true).erase i := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, Fin.ext_iff]
        tauto
      rw [hset]
      by_cases hxi : x i = true
      · rw [if_pos hxi, Finset.card_erase_of_mem]
        simp [hig, hxi]
      · rw [if_neg hxi, Nat.sub_zero, Finset.erase_eq_of_notMem]
        intro hmem; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem; exact hxi hmem.2
    have hx0_le : ∀ i : Fin N, x0 i = true → x i = true := by
      intro i hi; dsimp only [x0] at hi; by_cases h : i = g
      · rw [if_pos h] at hi; exact absurd hi (by decide)
      · rw [if_neg h] at hi; exact hi
    have hfx0_le : f x0 = true → f x = true := hf_mono x0 x hx0_le
    have hx_eq_x0 : x g = false → x0 = x := by
      intro hxg; funext i; dsimp only [x0]; by_cases h : i = g
      · rw [if_pos h, h, hxg]
      · rw [if_neg h]
    have hx_eq_x1 : x g = true → x1 = x := by
      intro hxg; funext i; dsimp only [x1]; by_cases h : i = g
      · rw [if_pos h, h, hxg]
      · rw [if_neg h]
    refine ⟨?_, ?_, ?_⟩
    · intro hwg
      have hwg' : wg = j := hwg
      have ht_exact : ∀ i : Fin N, i ≠ g → tval i = !x i := by
        intro i hig
        dsimp only [tval]
        rw [hcard_rel i hig]
        cases hxi : x i
        · simp [hwg']
        · have hpos : 0 < wg := Finset.card_pos.mpr ⟨i, by simp [hig, hxi]⟩
          simp [hwg']; omega
      have hinp0_eq : inp0 = List.ofFn x0 ++ List.ofFn (fun i : Fin N => !x0 i) := by
        dsimp only [inp0]
        congr 1; congr 1; funext i
        dsimp only [x0]; by_cases h : i = g
        · rw [if_pos h, if_pos h]; rfl
        · rw [if_neg h, if_neg h]; exact ht_exact i h
      have hinp1_eq : inp1 = List.ofFn x1 ++ List.ofFn (fun i : Fin N => !x1 i) := by
        dsimp only [inp1]
        congr 1; congr 1; funext i
        dsimp only [x1]; by_cases h : i = g
        · rw [if_pos h, if_pos h]; rfl
        · rw [if_neg h, if_neg h]; exact ht_exact i h
      have hgoal : (D.eval inp0 || (x g && D.eval inp1)) = f x := by
        rw [hinp0_eq, hD_eval x0, hinp1_eq, hD_eval x1]
        cases hxg : x g
        · simp [hx_eq_x0 hxg]
        · rw [hx_eq_x1 hxg]
          cases hfx : f x
          · cases hfx0 : f x0
            · rfl
            · exact absurd (hfx0_le hfx0) (by rw [hfx]; decide)
          · simp
      dsimp only [inp0, inp1, x0, x1, tval] at hgoal
      exact hgoal
    · intro hwg hfx
      have hwg' : j < wg := hwg
      have ht_ge : ∀ i : Fin N, i ≠ g → tval i = true := by
        intro i hig
        dsimp only [tval]
        rw [hcard_rel i hig]
        cases hxi : x i <;> simp [hxi] <;> omega
      have hge0 : D.eval (List.ofFn x0 ++ List.ofFn (fun i : Fin N => !x0 i)) = true → D.eval inp0 = true :=
        circuit_eval_ofFn_mono D hD_mono _ _ _ _ (fun _ h => h) (fun i hi => by
          by_cases h : i = g
          · rw [if_pos h]
          · rw [if_neg h]; exact ht_ge i h)
      have hge1 : D.eval (List.ofFn x1 ++ List.ofFn (fun i : Fin N => !x1 i)) = true → D.eval inp1 = true :=
        circuit_eval_ofFn_mono D hD_mono _ _ _ _ (fun _ h => h) (fun i hi => by
          by_cases h : i = g
          · simp [x1, h] at hi
          · rw [if_neg h]; exact ht_ge i h)
      change D.eval inp0 || (x g && D.eval inp1) = true
      cases hxg : x g
      · have h0 : D.eval inp0 = true := hge0 (by rw [hD_eval x0, hx_eq_x0 hxg]; exact hfx)
        simp [h0]
      · have h1 : D.eval inp1 = true := hge1 (by rw [hD_eval x1, hx_eq_x1 hxg]; exact hfx)
        simp [h1]
    · intro hwg hmg
      have hwg' : wg < j := hwg
      have ht_le : ∀ i : Fin N, i ≠ g → tval i = false := by
        intro i hig
        dsimp only [tval]
        rw [hcard_rel i hig]
        cases hxi : x i <;> simp [hxi] <;> omega
      have hle0 : D.eval inp0 = true → D.eval (List.ofFn x0 ++ List.ofFn (fun i : Fin N => !x0 i)) = true :=
        circuit_eval_ofFn_mono D hD_mono _ _ _ _ (fun _ h => h) (fun i hi => by
          by_cases h : i = g
          · simp [x0, h]
          · rw [if_neg h, ht_le i h] at hi; exact absurd hi (by decide))
      have hle1 : D.eval inp1 = true → D.eval (List.ofFn x1 ++ List.ofFn (fun i : Fin N => !x1 i)) = true :=
        circuit_eval_ofFn_mono D hD_mono _ _ _ _ (fun _ h => h) (fun i hi => by
          by_cases h : i = g
          · rw [if_pos h] at hi; exact absurd hi (by decide)
          · rw [if_neg h, ht_le i h] at hi; exact absurd hi (by decide))
      have hmg' : D.eval inp0 = true ∨ (x g = true ∧ D.eval inp1 = true) := by
        have h1 : (D.eval inp0 || (x g && D.eval inp1)) = true := hmg
        simpa [Bool.or_eq_true, Bool.and_eq_true] using h1
      rcases hmg' with h0 | ⟨hxg, h1⟩
      · exact hfx0_le (by rw [← hD_eval x0]; exact hle0 h0)
      · rw [← hx_eq_x1 hxg, ← hD_eval x1]
        exact hle1 h1

  have hwg_eq : ∀ (x : Fin N → Bool) (g : Fin N),
      (Finset.univ.filter fun r : Fin N => r ≠ g ∧ x r = true).card =
        (Finset.univ.filter fun r : Fin N => x r = true).card - if x g = true then 1 else 0 := by
    intro x g
    have hset : (Finset.univ.filter fun r : Fin N => r ≠ g ∧ x r = true) =
        (Finset.univ.filter fun r : Fin N => x r = true).erase g := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    rw [hset]
    by_cases hxg : x g = true
    · rw [if_pos hxg, Finset.card_erase_of_mem]; simp [hxg]
    · rw [if_neg hxg, Nat.sub_zero, Finset.erase_eq_of_notMem]; simp [hxg]
  refine ⟨M, hM_mono, hM_size, ?_, ?_, ?_⟩
  ·
    intro x hx
    rw [hEvalM x]
    rcases hx with hwj | hwj1
    · cases hfx : f x
      · have hempty : (Finset.univ.filter fun g : Fin N =>
            let tval : Fin N → Bool := fun i =>
              decide (j ≤ (Finset.univ.filter fun r : Fin N => r.val ≠ g.val ∧ r.val ≠ i.val ∧ x r = true).card)
            let inp0 : List Bool := List.ofFn (fun i : Fin N => if i = g then false else x i) ++
              List.ofFn (fun i : Fin N => if i = g then true else tval i)
            let inp1 : List Bool := List.ofFn (fun i : Fin N => if i = g then true else x i) ++
              List.ofFn (fun i : Fin N => if i = g then false else tval i)
            (D.eval inp0 || (x g && D.eval inp1)) = true) = ∅ := by
          ext g
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro hmg
          obtain ⟨hex, _, hstr⟩ := hMg_props x g
          have hwg := hwg_eq x g
          rw [hwj] at hwg
          cases hxg : x g
          · rw [hxg] at hwg; simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at hwg
            rw [hex hwg, hfx] at hmg; exact absurd hmg (by decide)
          · rw [hxg] at hwg; simp only [↓reduceIte] at hwg
            by_cases hj0 : j = 0
            · exfalso
              have hmem : g ∈ Finset.univ.filter (fun i : Fin N => x i = true) := by simp [hxg]
              have hpos := Finset.card_pos.mpr ⟨g, hmem⟩
              omega
            · have hlt : (Finset.univ.filter fun r : Fin N => r ≠ g ∧ x r = true).card < j := by omega
              have := hstr hlt hmg
              rw [hfx] at this; exact absurd this (by decide)
        rw [hempty, Finset.card_empty]
        exact decide_eq_false (by omega)
      · have hsub : (Finset.univ.filter fun g : Fin N => x g = false) ⊆
            (Finset.univ.filter fun g : Fin N =>
              let tval : Fin N → Bool := fun i =>
                decide (j ≤ (Finset.univ.filter fun r : Fin N => r.val ≠ g.val ∧ r.val ≠ i.val ∧ x r = true).card)
              let inp0 : List Bool := List.ofFn (fun i : Fin N => if i = g then false else x i) ++
                List.ofFn (fun i : Fin N => if i = g then true else tval i)
              let inp1 : List Bool := List.ofFn (fun i : Fin N => if i = g then true else x i) ++
                List.ofFn (fun i : Fin N => if i = g then false else tval i)
              (D.eval inp0 || (x g && D.eval inp1)) = true) := by
          intro g hg
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
          obtain ⟨hex, _, _⟩ := hMg_props x g
          have hwg := hwg_eq x g
          rw [hwj, hg] at hwg
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at hwg
          rw [hex hwg, hfx]
        have hcard_f : (Finset.univ.filter fun g : Fin N => x g = false).card = N - j := by
          have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N))) (p := fun g => x g = true)
          rw [Finset.card_fin, hwj] at hadd
          have heq : (Finset.univ.filter fun g : Fin N => x g = false) =
              (Finset.univ.filter fun g : Fin N => ¬ x g = true) := by
            ext g; simp
          rw [heq]; omega
        have hle := Finset.card_le_card hsub
        rw [hcard_f] at hle
        exact decide_eq_true hle
    · cases hfx : f x
      · have hsub : (Finset.univ.filter fun g : Fin N =>
            let tval : Fin N → Bool := fun i =>
              decide (j ≤ (Finset.univ.filter fun r : Fin N => r.val ≠ g.val ∧ r.val ≠ i.val ∧ x r = true).card)
            let inp0 : List Bool := List.ofFn (fun i : Fin N => if i = g then false else x i) ++
              List.ofFn (fun i : Fin N => if i = g then true else tval i)
            let inp1 : List Bool := List.ofFn (fun i : Fin N => if i = g then true else x i) ++
              List.ofFn (fun i : Fin N => if i = g then false else tval i)
            (D.eval inp0 || (x g && D.eval inp1)) = true) ⊆
            (Finset.univ.filter fun g : Fin N => x g = false) := by
          intro g hg
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
          cases hxg : x g
          · rfl
          · exfalso
            obtain ⟨hex, _, _⟩ := hMg_props x g
            have hwg := hwg_eq x g
            rw [hwj1, hxg] at hwg
            simp only [↓reduceIte, Nat.add_sub_cancel] at hwg
            rw [hex hwg, hfx] at hg
            exact absurd hg (by decide)
        have hcard_f : (Finset.univ.filter fun g : Fin N => x g = false).card = N - (j + 1) := by
          have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N))) (p := fun g => x g = true)
          rw [Finset.card_fin, hwj1] at hadd
          have heq : (Finset.univ.filter fun g : Fin N => x g = false) =
              (Finset.univ.filter fun g : Fin N => ¬ x g = true) := by
            ext g; simp
          rw [heq]; omega
        have hle := Finset.card_le_card hsub
        rw [hcard_f] at hle
        exact decide_eq_false (by omega)
      · have hall : (Finset.univ.filter fun g : Fin N =>
            let tval : Fin N → Bool := fun i =>
              decide (j ≤ (Finset.univ.filter fun r : Fin N => r.val ≠ g.val ∧ r.val ≠ i.val ∧ x r = true).card)
            let inp0 : List Bool := List.ofFn (fun i : Fin N => if i = g then false else x i) ++
              List.ofFn (fun i : Fin N => if i = g then true else tval i)
            let inp1 : List Bool := List.ofFn (fun i : Fin N => if i = g then true else x i) ++
              List.ofFn (fun i : Fin N => if i = g then false else tval i)
            (D.eval inp0 || (x g && D.eval inp1)) = true) = Finset.univ := by
          ext g
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          obtain ⟨hex, hgen, _⟩ := hMg_props x g
          have hwg := hwg_eq x g
          rw [hwj1] at hwg
          cases hxg : x g
          · rw [hxg] at hwg; simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at hwg
            have h1 := hgen (by omega) hfx
            simpa [hxg] using h1
          · rw [hxg] at hwg; simp only [↓reduceIte, Nat.add_sub_cancel] at hwg
            have h1 := hex hwg
            rw [hfx] at h1
            simpa [hxg] using h1
        rw [hall, Finset.card_fin]
        simp
  ·
    intro x hge hfx
    rw [hEvalM x]
    have hall : (Finset.univ.filter fun g : Fin N =>
        let tval : Fin N → Bool := fun i =>
          decide (j ≤ (Finset.univ.filter fun r : Fin N => r.val ≠ g.val ∧ r.val ≠ i.val ∧ x r = true).card)
        let inp0 : List Bool := List.ofFn (fun i : Fin N => if i = g then false else x i) ++
          List.ofFn (fun i : Fin N => if i = g then true else tval i)
        let inp1 : List Bool := List.ofFn (fun i : Fin N => if i = g then true else x i) ++
          List.ofFn (fun i : Fin N => if i = g then false else tval i)
        (D.eval inp0 || (x g && D.eval inp1)) = true) = Finset.univ := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      obtain ⟨_, hgen, _⟩ := hMg_props x g
      have hwg := hwg_eq x g
      have hgt : j < (Finset.univ.filter fun r : Fin N => r ≠ g ∧ x r = true).card := by
        cases hxg : x g
        · rw [hxg] at hwg; simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at hwg; omega
        · rw [hxg] at hwg; simp only [↓reduceIte] at hwg; omega
      exact hgen hgt hfx
    rw [hall, Finset.card_fin]
    simp
  ·
    intro x hlt hMx
    rw [hEvalM x] at hMx
    simp only [decide_eq_true_eq] at hMx
    have hpos : 0 < (Finset.univ.filter fun g : Fin N =>
        let tval : Fin N → Bool := fun i =>
          decide (j ≤ (Finset.univ.filter fun r : Fin N => r.val ≠ g.val ∧ r.val ≠ i.val ∧ x r = true).card)
        let inp0 : List Bool := List.ofFn (fun i : Fin N => if i = g then false else x i) ++
          List.ofFn (fun i : Fin N => if i = g then true else tval i)
        let inp1 : List Bool := List.ofFn (fun i : Fin N => if i = g then true else x i) ++
          List.ofFn (fun i : Fin N => if i = g then false else tval i)
        (D.eval inp0 || (x g && D.eval inp1)) = true).card := Nat.lt_of_lt_of_le (by omega) hMx
    obtain ⟨g, hg⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    obtain ⟨_, _, hstr⟩ := hMg_props x g
    have hwg := hwg_eq x g
    have hltg : (Finset.univ.filter fun r : Fin N => r ≠ g ∧ x r = true).card < j := by
      cases hxg : x g
      · rw [hxg] at hwg; simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at hwg; omega
      · rw [hxg] at hwg; simp only [↓reduceIte] at hwg; omega
    exact hstr hltg hg

def buildAndAll (N : ℕ) : List Gate :=
  match N with
  | 0 => []
  | 1 => []
  | k + 2 =>
    (List.range (k + 1)).map fun i =>
      ⟨GateOp.and, [if i = 0 then 0 else N + i - 1, i + 1]⟩

lemma buildAndAll_eval (N : ℕ) (hN : 1 ≤ N) (x : Fin N → Bool) :
    let C : Circuit := ⟨buildAndAll N, if N = 1 then 0 else 2 * N - 2⟩
    Monotone2 C ∧ C.size ≤ N ∧
      C.eval (List.ofFn x) = decide (∀ i : Fin N, x i = true) := by
  cases N with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      refine ⟨fun g hg => by simp [buildAndAll] at hg, by simp [Circuit.size, buildAndAll], ?_⟩
      simp [Circuit.eval, Circuit.wires, buildAndAll, List.getD, Fin.forall_fin_one]
    | succ k =>
      refine ⟨?_, by simp [Circuit.size, buildAndAll], ?_⟩
      · intro g hg
        simp only [buildAndAll, List.mem_map, List.mem_range] at hg
        rcases hg with ⟨i, _, rfl⟩
        exact ⟨Or.inl rfl, by simp⟩
      · have hchain : ∀ t ≤ k + 1,
            (evalGates ((List.range t).map fun i =>
              ⟨GateOp.and, [if i = 0 then 0 else (k + 2) + i - 1, i + 1]⟩) (List.ofFn x)).getD
                (if t = 0 then 0 else (k + 2) + t - 1) false =
              decide (∀ i : Fin (k + 2), i.val ≤ t → x i = true) := by
          intro t ht
          induction t with
          | zero =>
            simp only [List.range_zero, List.map_nil, evalGates_nil, ↓reduceIte]
            have h0 : (List.ofFn x).getD 0 false = x ⟨0, by omega⟩ := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp
            rw [h0]
            cases hx0 : x ⟨0, by omega⟩
            · symm; rw [decide_eq_false_iff_not]; intro hall
              have := hall ⟨0, by omega⟩ (le_refl 0); rw [hx0] at this; exact absurd this (by decide)
            · symm; rw [decide_eq_true_eq]; intro i hi
              have : i = ⟨0, by omega⟩ := Fin.ext (Nat.le_zero.mp hi)
              rw [this]; exact hx0
          | succ t' ih =>
            rw [List.range_succ, List.map_append, List.map_singleton, evalGates_append, evalGates_cons, evalGates_nil]
            let prev := evalGates ((List.range t').map fun i =>
              ⟨GateOp.and, [if i = 0 then 0 else (k + 2) + i - 1, i + 1]⟩) (List.ofFn x)
            have hplen : prev.length = (k + 2) + t' := by
              rw [evalGates_length, List.length_ofFn, List.length_map, List.length_range]
            have heq_idx : (if t' + 1 = 0 then 0 else (k + 2) + (t' + 1) - 1) = prev.length := by
              simp [hplen]
            rw [heq_idx, getD_append_self]
            have hgate : GateOp.and.eval ([if t' = 0 then 0 else (k + 2) + t' - 1, t' + 1].map fun i => prev.getD i false) =
                (prev.getD (if t' = 0 then 0 else (k + 2) + t' - 1) false && prev.getD (t' + 1) false) := by
              simp [GateOp.eval]
            rw [hgate, ih (by omega)]
            have hget_t : prev.getD (t' + 1) false = x ⟨t' + 1, by omega⟩ := by
              rw [evalGates_getD_lt _ _ _ (by simp; omega)]
              rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
              simp [show t' + 1 < k + 2 by omega]
            rw [hget_t]
            by_cases h1 : ∀ i : Fin (k + 2), i.val ≤ t' → x i = true
            · by_cases h2 : x ⟨t' + 1, by omega⟩ = true
              · rw [decide_eq_true h1, h2]; simp only [Bool.true_and]
                symm; rw [decide_eq_true_eq]; intro i hi
                by_cases hilt : i.val ≤ t'
                · exact h1 i hilt
                · have : i = ⟨t' + 1, by omega⟩ := Fin.ext (by simp; omega)
                  rw [this]; exact h2
              · rw [decide_eq_true h1, Bool.eq_false_iff.mpr h2]; simp only [Bool.true_and]
                symm; rw [decide_eq_false_iff_not]; intro hall
                exact h2 (hall ⟨t' + 1, by omega⟩ (le_refl _))
            · rw [decide_eq_false h1]; simp only [Bool.false_and]
              symm; rw [decide_eq_false_iff_not]; intro hall
              exact h1 (fun i hi => hall i (by omega))
        have hres := hchain (k + 1) (le_refl _)
        have hidx : (if k + 2 = 1 then 0 else 2 * (k + 2) - 2) =
            (if k + 1 = 0 then 0 else (k + 2) + (k + 1) - 1) := by simp; omega
        change (evalGates (buildAndAll (k + 2)) (List.ofFn x)).getD (if k + 2 = 1 then 0 else 2 * (k + 2) - 2) false = _
        rw [hidx]
        have hfin : (∀ i : Fin (k + 2), i.val ≤ k + 1 → x i = true) ↔ (∀ i : Fin (k + 2), x i = true) :=
          ⟨fun h i => h i (by omega), fun h i _ => h i⟩
        rw [show buildAndAll (k + 2) = (List.range (k + 1)).map fun i =>
            ⟨GateOp.and, [if i = 0 then 0 else (k + 2) + i - 1, i + 1]⟩ from rfl]
        rw [hres]
        exact decide_eq_decide.mpr hfin

end PEqualNP.Outside.L_clb_889

theorem PEqualNP.Outside.L_clb_889 : (∀ (N j s : ℕ) (D : PEqualNP.CircuitLowerBounds.Circuit) (f : (Fin N → Bool) → Bool), 1 ≤ N → (∀ x y : Fin N → Bool, (∀ i : Fin N, x i = true → y i = true) → f x = true → f y = true) → PEqualNP.MetaComplexity.Monotone2 D → D.size ≤ 2 * s → (∀ y : Fin N → Bool, D.eval (List.ofFn y ++ List.ofFn (fun i : Fin N => !y i)) = f y) → ∃ M : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ N * (4 * s + 2) + N ^ 4 + 2 * N ^ 2 ∧ (∀ x : Fin N → Bool, (Finset.univ.filter (fun i : Fin N => x i = true)).card = j ∨ (Finset.univ.filter (fun i : Fin N => x i = true)).card = j + 1 → M.eval (List.ofFn x) = f x) ∧ (∀ x : Fin N → Bool, j + 2 ≤ (Finset.univ.filter (fun i : Fin N => x i = true)).card → f x = true → M.eval (List.ofFn x) = true) ∧ (∀ x : Fin N → Bool, (Finset.univ.filter (fun i : Fin N => x i = true)).card < j → M.eval (List.ofFn x) = true → f x = true)) := by
  intro N j s D f hN1 hf_mono hD_mono hD_size hD_eval
  by_cases hjgt : N < j
  ·
    refine ⟨⟨[], N⟩, fun g hg => by simp at hg, by simp [PEqualNP.CircuitLowerBounds.Circuit.size], ?_, ?_, ?_⟩
    · intro x hx
      have hle : (Finset.univ.filter (fun i : Fin N => x i = true)).card ≤ N := by
        calc _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le ..
          _ = N := Finset.card_fin N
      omega
    · intro x hge
      have hle : (Finset.univ.filter (fun i : Fin N => x i = true)).card ≤ N := by
        calc _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le ..
          _ = N := Finset.card_fin N
      omega
    · intro x _ hM
      have : (⟨[], N⟩ : PEqualNP.CircuitLowerBounds.Circuit).eval (List.ofFn x) = false := by
        simp [PEqualNP.CircuitLowerBounds.Circuit.eval, PEqualNP.CircuitLowerBounds.Circuit.wires, List.getD]
      rw [this] at hM; exact absurd hM (by decide)
  · by_cases hjeq : j = N
    · subst j
      by_cases hfall : f (fun _ => true) = true
      ·
        let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨PEqualNP.Outside.L_clb_889.buildAndAll N, if N = 1 then 0 else 2 * N - 2⟩
        have hC := PEqualNP.Outside.L_clb_889.buildAndAll_eval N hN1
        refine ⟨C, (hC (fun _ => true)).1, ?_, ?_, ?_, ?_⟩
        · have hsz := (hC (fun _ => true)).2.1
          have h1 : N ≤ 2 * N ^ 2 := by nlinarith
          have h2 : 2 * N ^ 2 ≤ N * (4 * s + 2) + N ^ 4 + 2 * N ^ 2 := Nat.le_add_left ..
          exact le_trans hsz (le_trans h1 h2)
        · intro x hx
          rw [(hC x).2.2]
          have hle : (Finset.univ.filter (fun i : Fin N => x i = true)).card ≤ N := by
            calc _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le ..
              _ = N := Finset.card_fin N
          have heqN : (Finset.univ.filter (fun i : Fin N => x i = true)).card = N := by omega
          have hall : ∀ i : Fin N, x i = true := by
            have h1 := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [Finset.card_fin, heqN])
            intro i
            have hi : i ∈ Finset.univ.filter (fun i : Fin N => x i = true) := by rw [h1]; exact Finset.mem_univ i
            exact (Finset.mem_filter.mp hi).2
          have hxeq : x = fun _ => true := funext hall
          rw [hxeq, hfall]; simp
        · intro x hge
          have hle : (Finset.univ.filter (fun i : Fin N => x i = true)).card ≤ N := by
            calc _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le ..
              _ = N := Finset.card_fin N
          omega
        · intro x hlt hCx
          rw [(hC x).2.2] at hCx
          simp only [decide_eq_true_eq] at hCx
          have : (Finset.univ.filter (fun i : Fin N => x i = true)).card = N := by
            have : (Finset.univ.filter (fun i : Fin N => x i = true)) = Finset.univ := by
              ext i; simp [hCx i]
            rw [this, Finset.card_fin]
          omega
      ·
        refine ⟨⟨[], N⟩, fun g hg => by simp at hg, by simp [PEqualNP.CircuitLowerBounds.Circuit.size], ?_, ?_, ?_⟩
        · intro x hx
          have hle : (Finset.univ.filter (fun i : Fin N => x i = true)).card ≤ N := by
            calc _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le ..
              _ = N := Finset.card_fin N
          have heqN : (Finset.univ.filter (fun i : Fin N => x i = true)).card = N := by omega
          have hall : ∀ i : Fin N, x i = true := by
            have h1 := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [Finset.card_fin, heqN])
            intro i
            have hi : i ∈ Finset.univ.filter (fun i : Fin N => x i = true) := by rw [h1]; exact Finset.mem_univ i
            exact (Finset.mem_filter.mp hi).2
          have hxeq : x = fun _ => true := funext hall
          have h0 : (⟨[], N⟩ : PEqualNP.CircuitLowerBounds.Circuit).eval (List.ofFn x) = false := by
            simp [PEqualNP.CircuitLowerBounds.Circuit.eval, PEqualNP.CircuitLowerBounds.Circuit.wires, List.getD]
          rw [h0, hxeq, Bool.eq_false_iff.mpr hfall]
        · intro x hge
          have hle : (Finset.univ.filter (fun i : Fin N => x i = true)).card ≤ N := by
            calc _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le ..
              _ = N := Finset.card_fin N
          omega
        · intro x _ hM
          have : (⟨[], N⟩ : PEqualNP.CircuitLowerBounds.Circuit).eval (List.ofFn x) = false := by
            simp [PEqualNP.CircuitLowerBounds.Circuit.eval, PEqualNP.CircuitLowerBounds.Circuit.wires, List.getD]
          rw [this] at hM; exact absurd hM (by decide)
    · by_cases hN2 : 2 ≤ N
      · exact PEqualNP.Outside.L_clb_889.main_case N j s D f hN2 (by omega) hf_mono hD_mono hD_size hD_eval
      ·
        have hN_eq : N = 1 := by omega
        subst hN_eq
        by_cases hf0 : f (fun _ => false) = true
        · refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, []⟩], 1⟩, ?_, ?_, ?_, ?_, ?_⟩
          · intro g hg
            rcases List.mem_cons.mp hg with rfl | hg
            · exact ⟨Or.inl rfl, by simp⟩
            · simp at hg
          · simp [PEqualNP.CircuitLowerBounds.Circuit.size]
          · intro x _
            have hfx : f x = true := hf_mono (fun _ => false) x (fun _ h => absurd h (by decide)) hf0
            simp [PEqualNP.CircuitLowerBounds.Circuit.eval, PEqualNP.CircuitLowerBounds.Circuit.wires,
              PEqualNP.CircuitLowerBounds.GateOp.eval, List.getD, hfx]
          · intro x _ _
            simp [PEqualNP.CircuitLowerBounds.Circuit.eval, PEqualNP.CircuitLowerBounds.Circuit.wires,
              PEqualNP.CircuitLowerBounds.GateOp.eval, List.getD]
          · intro x hlt; omega
        · by_cases hf1 : f (fun _ => true) = true
          · refine ⟨⟨[], 0⟩, fun g hg => by simp at hg, by simp [PEqualNP.CircuitLowerBounds.Circuit.size], ?_, ?_, ?_⟩
            · intro x _
              have hev : (⟨[], 0⟩ : PEqualNP.CircuitLowerBounds.Circuit).eval (List.ofFn x) = x 0 := by
                simp [PEqualNP.CircuitLowerBounds.Circuit.eval, PEqualNP.CircuitLowerBounds.Circuit.wires, List.getD]
              rw [hev]
              cases hx0 : x 0
              · have hxeq : x = fun _ => false := by funext i; fin_cases i; exact hx0
                rw [hxeq, Bool.eq_false_iff.mpr hf0]
              · have hxeq : x = fun _ => true := by funext i; fin_cases i; exact hx0
                rw [hxeq, hf1]
            · intro x hge
              have hle : (Finset.univ.filter (fun i : Fin 1 => x i = true)).card ≤ 1 := by
                calc _ ≤ (Finset.univ : Finset (Fin 1)).card := Finset.card_filter_le ..
                  _ = 1 := Finset.card_fin 1
              omega
            · intro x hlt; omega
          · refine ⟨⟨[], 1⟩, fun g hg => by simp at hg, by simp [PEqualNP.CircuitLowerBounds.Circuit.size], ?_, ?_, ?_⟩
            · intro x _
              have hev : (⟨[], 1⟩ : PEqualNP.CircuitLowerBounds.Circuit).eval (List.ofFn x) = false := by
                simp [PEqualNP.CircuitLowerBounds.Circuit.eval, PEqualNP.CircuitLowerBounds.Circuit.wires, List.getD]
              rw [hev]
              cases hx0 : x 0
              · have hxeq : x = fun _ => false := by funext i; fin_cases i; exact hx0
                rw [hxeq, Bool.eq_false_iff.mpr hf0]
              · have hxeq : x = fun _ => true := by funext i; fin_cases i; exact hx0
                rw [hxeq, Bool.eq_false_iff.mpr hf1]
            · intro x hge
              have hle : (Finset.univ.filter (fun i : Fin 1 => x i = true)).card ≤ 1 := by
                calc _ ≤ (Finset.univ : Finset (Fin 1)).card := Finset.card_filter_le ..
                  _ = 1 := Finset.card_fin 1
              omega
            · intro x hlt; omega
