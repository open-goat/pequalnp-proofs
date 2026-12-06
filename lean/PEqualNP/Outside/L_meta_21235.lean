import Mathlib
import PEqualNP.Defs

/-! The words of the wires are the truth tables on the 25 one-each inputs, as numbers. -/

namespace PEqualNP.Outside.L_meta_21235
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

/-! ### circuits as runs on words -/

def gw (O : ℕ) (W : List ℕ) (g : Gate) : ℕ :=
  match g.op with
  | GateOp.and => g.inputs.foldr (fun i s => W.getD i 0 &&& s) O
  | _ => g.inputs.foldr (fun i s => W.getD i 0 ||| s) 0

def run (O : ℕ) (gs : List Gate) (W : List ℕ) : List ℕ :=
  gs.foldl (fun W g => W ++ [gw O W g]) W

theorem gd (W : List ℕ) (i t : ℕ) :
    (W.map fun w => w.testBit t).getD i false = (W.getD i 0).testBit t := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases W[i]? <;> simp

theorem gw_bit {N t : ℕ} (ht : t < N) (W : List ℕ) (g : Gate) (h : g.op = .and ∨ g.op = .or) :
    g.op.eval (g.inputs.map fun i => (W.map fun w => w.testBit t).getD i false)
      = (gw (2 ^ N - 1) W g).testBit t := by
  obtain ⟨op, is⟩ := g
  rcases h with h | h
  · simp only at h
    subst h
    simp only [GateOp.eval, gw]
    induction is with
    | nil => simp [Nat.testBit_two_pow_sub_one, ht]
    | cons i is ih =>
      simp only [List.map_cons, List.all_cons, List.foldr_cons, Nat.testBit_and, id]
      rw [ih, gd]
  · simp only at h
    subst h
    simp only [GateOp.eval, gw]
    induction is with
    | nil => simp
    | cons i is ih =>
      simp only [List.map_cons, List.any_cons, List.foldr_cons, Nat.testBit_or, id]
      rw [ih, gd]

theorem run_bit {N t : ℕ} (ht : t < N) : ∀ (gs : List Gate) (W : List ℕ),
    (∀ g ∈ gs, g.op = .and ∨ g.op = .or) →
    gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (W.map fun w => w.testBit t)
      = (run (2 ^ N - 1) gs W).map fun w => w.testBit t
  | [], W, _ => rfl
  | g :: gs, W, h => by
    have e := gw_bit ht W g (h g (by simp))
    have ih := run_bit ht gs (W ++ [gw (2 ^ N - 1) W g]) (fun g hg => h g (by simp [hg]))
    simp only [List.foldl_cons, run] at ih ⊢
    rw [e, ← ih]
    simp

theorem getD_lt {N : ℕ} (W : List ℕ) (h : ∀ w ∈ W, w < 2 ^ N) (i : ℕ) : W.getD i 0 < 2 ^ N := by
  rw [List.getD_eq_getElem?_getD]
  cases e : W[i]? with
  | none => simp
  | some v => exact h v (List.mem_of_getElem? e)

theorem getD_mem (W : List ℕ) (i : ℕ) (h : W.getD i 0 ≠ 0) : W.getD i 0 ∈ W := by
  rw [List.getD_eq_getElem?_getD] at h ⊢
  cases e : W[i]? with
  | none => simp [e] at h
  | some v => exact List.mem_of_getElem? e

theorem gw_lt {N : ℕ} (W : List ℕ) (h : ∀ w ∈ W, w < 2 ^ N) (g : Gate) : gw (2 ^ N - 1) W g < 2 ^ N := by
  have hp : 0 < 2 ^ N := Nat.two_pow_pos N
  have ha : ∀ is : List ℕ, is.foldr (fun i s => W.getD i 0 &&& s) (2 ^ N - 1) < 2 ^ N := by
    intro is
    induction is with
    | nil => simp only [List.foldr_nil]; omega
    | cons i is ih => exact Nat.and_lt_two_pow _ ih
  have ho : ∀ is : List ℕ, is.foldr (fun i s => W.getD i 0 ||| s) 0 < 2 ^ N := by
    intro is
    induction is with
    | nil => simpa using hp
    | cons i is ih => exact Nat.or_lt_two_pow (getD_lt W h i) ih
  unfold gw
  split
  · exact ha _
  · exact ho _

theorem andO {N a : ℕ} (h : a < 2 ^ N) : a &&& (2 ^ N - 1) = a := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

theorem orO {N a : ℕ} (h : a < 2 ^ N) : a ||| (2 ^ N - 1) = 2 ^ N - 1 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < N
  · simp [hj]
  · have : a.testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [hj, this]

/-- A new word that is not constant comes from two different words that are not constant. -/
theorem gw_new {N : ℕ} (W : List ℕ) (hW : ∀ w ∈ W, w < 2 ^ N) (g : Gate)
    (h : g.op = .and ∨ g.op = .or) (hl : g.inputs.length ≤ 2)
    (hx : gw (2 ^ N - 1) W g ∉ W) (h0 : 0 < gw (2 ^ N - 1) W g) (h1 : gw (2 ^ N - 1) W g ≠ 2 ^ N - 1) :
    ∃ a b, a ∈ W ∧ b ∈ W ∧ a ≠ b ∧ 0 < a ∧ 0 < b ∧ a ≠ 2 ^ N - 1 ∧ b ≠ 2 ^ N - 1 ∧
      (gw (2 ^ N - 1) W g = a &&& b ∨ gw (2 ^ N - 1) W g = a ||| b) := by
  obtain ⟨op, is⟩ := g
  simp only at h hl
  match is, hl with
  | [], _ =>
    rcases h with h | h <;> subst h
    · simp [gw] at h1
    · simp [gw] at h0
  | [i], _ =>
    have e : gw (2 ^ N - 1) W ⟨op, [i]⟩ = W.getD i 0 := by
      rcases h with h | h <;> subst h
      · simp only [gw, List.foldr_cons, List.foldr_nil]
        exact andO (getD_lt W hW i)
      · simp only [gw, List.foldr_cons, List.foldr_nil]
        exact Nat.or_zero _
    rw [e] at hx h0
    exact absurd (getD_mem W i (by omega)) hx
  | [i, j], _ =>
    have la := getD_lt W hW i
    have lb := getD_lt W hW j
    have e : gw (2 ^ N - 1) W ⟨op, [i, j]⟩ = W.getD i 0 &&& W.getD j 0 ∨
        gw (2 ^ N - 1) W ⟨op, [i, j]⟩ = W.getD i 0 ||| W.getD j 0 := by
      rcases h with h | h <;> subst h
      · left
        simp only [gw, List.foldr_cons, List.foldr_nil]
        rw [andO lb]
      · right
        simp only [gw, List.foldr_cons, List.foldr_nil]
        rw [Nat.or_zero]
    have ma := getD_mem W i
    have mb := getD_mem W j
    generalize W.getD i 0 = a at *
    generalize W.getD j 0 = b at *
    generalize gw (2 ^ N - 1) W ⟨op, [i, j]⟩ = x at *
    have a0 : a ≠ 0 := by
      rintro rfl
      rcases e with e | e
      · rw [Nat.zero_and] at e; omega
      · rw [Nat.zero_or] at e; subst e; exact hx (mb (by omega))
    have b0 : b ≠ 0 := by
      rintro rfl
      rcases e with e | e
      · rw [Nat.and_zero] at e; omega
      · rw [Nat.or_zero] at e; subst e; exact hx (ma (by omega))
    have a1 : a ≠ 2 ^ N - 1 := by
      intro q
      rcases e with e | e
      · rw [q, Nat.and_comm, andO lb] at e; subst e; exact hx (mb b0)
      · rw [q, Nat.or_comm, orO lb] at e; exact h1 e
    have b1 : b ≠ 2 ^ N - 1 := by
      intro q
      rcases e with e | e
      · rw [q, andO la] at e; subst e; exact hx (ma a0)
      · rw [q, orO la] at e; exact h1 e
    have ab : a ≠ b := by
      intro q
      subst q
      rcases e with e | e
      · rw [Nat.and_self] at e; subst e; exact hx (ma a0)
      · rw [Nat.or_self] at e; subst e; exact hx (ma a0)
    exact ⟨a, b, ma a0, mb b0, ab, by omega, by omega, a1, b1, e⟩

/-! ### live lists -/

def Live (G : ℕ) : ℕ → List ℕ → Prop
  | 0, T => T = [G]
  | k + 1, T => T = [G] ∨ ∃ (a b g : ℕ) (R T' : List ℕ), T = a :: b :: R ∧ (g = a &&& b ∨ g = a ||| b) ∧ 0 < g ∧
      g ∉ a :: b :: R ∧ (T'.Perm (g :: R) ∨ T'.Perm (g :: a :: R) ∨ T'.Perm (g :: b :: R) ∨
        T'.Perm (g :: a :: b :: R)) ∧ Live G k T'

theorem Live.done {G : ℕ} : ∀ k, Live G k [G]
  | 0 => rfl
  | _ + 1 => Or.inl rfl

theorem Live.step {G k a b g : ℕ} {R T : List ℕ} (h1 : g = a &&& b ∨ g = a ||| b) (h2 : 0 < g)
    (h3 : g ∉ a :: b :: R)
    (h4 : T.Perm (g :: R) ∨ T.Perm (g :: a :: R) ∨ T.Perm (g :: b :: R) ∨ T.Perm (g :: a :: b :: R))
    (h : Live G k T) : Live G (k + 1) (a :: b :: R) :=
  Or.inr ⟨a, b, g, R, T, rfl, h1, h2, h3, h4, h⟩

theorem Live.mono {G : ℕ} : ∀ {k : ℕ} {T : List ℕ}, Live G k T → Live G (k + 1) T
  | 0, _, h => Or.inl h
  | _ + 1, _, h => by
    rcases h with h | ⟨a, b, g, R, T', h0, h1, h2, h3, h4, h5⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, b, g, R, T', h0, h1, h2, h3, h4, Live.mono h5⟩

theorem Live.mono_le {G k l : ℕ} {T : List ℕ} (h : Live G k T) (hl : k ≤ l) : Live G l T := by
  induction hl with
  | refl => exact h
  | step _ ih => exact ih.mono

theorem Live.len {G : ℕ} : ∀ {k : ℕ} {T : List ℕ}, Live G k T → T.length ≤ k + 1
  | 0, T, h => by
    have h : T = [G] := h
    rw [h]
    simp
  | k + 1, T, h => by
    rcases h with h | ⟨a, b, g, R, T', h0, h1, h2, h3, h4, h5⟩
    · rw [h]
      simp
    · have ih := Live.len h5
      subst h0
      rcases h4 with h | h | h | h <;> (have e := h.length_eq; simp only [List.length_cons] at e ⊢; omega)

theorem Live.sep {G : ℕ} (p q : ℕ) (hp : G.testBit p = true) (hq : G.testBit q = false) :
    ∀ {k : ℕ} {T : List ℕ}, Live G k T → ∃ w ∈ T, w.testBit p = true ∧ w.testBit q = false
  | 0, T, h => by
    have h : T = [G] := h
    rw [h]
    exact ⟨G, by simp, hp, hq⟩
  | k + 1, T, h => by
    rcases h with h | ⟨a, b, g, R, T', h0, h1, h2, h3, h4, h5⟩
    · rw [h]
      exact ⟨G, by simp, hp, hq⟩
    subst h0
    obtain ⟨w, hw, wp, wq⟩ := Live.sep p q hp hq h5
    have hm : w = g ∨ w ∈ a :: b :: R := by
      rcases h4 with h | h | h | h <;> (have := h.mem_iff.1 hw; simp only [List.mem_cons] at this ⊢; tauto)
    rcases hm with rfl | hm
    · rcases h1 with rfl | rfl
      · rw [Nat.testBit_and] at wp wq
        cases ha : a.testBit q
        · exact ⟨a, by simp, by simp_all, ha⟩
        · exact ⟨b, by simp, by simp_all, by simp_all⟩
      · rw [Nat.testBit_or] at wp wq
        cases ha : a.testBit p
        · exact ⟨b, by simp, by simp_all, by simp_all⟩
        · exact ⟨a, by simp, ha, by simp_all⟩
    · exact ⟨w, hm, wp, wq⟩

theorem live_of_run {N out G : ℕ} : ∀ (gs : List Gate) (W : List ℕ),
    (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) → (∀ w ∈ W, w < 2 ^ N) →
    G = (run (2 ^ N - 1) gs W).getD out 0 → 0 < G → G ≠ 2 ^ N - 1 →
    ∃ T : List ℕ, T.Nodup ∧ (∀ w ∈ T, w ∈ W ∧ 0 < w ∧ w ≠ 2 ^ N - 1) ∧ Live G gs.length T
  | [], W, _, _, hG, h0, h1 => by
    refine ⟨[G], by simp, ?_, Live.done _⟩
    intro w hw
    rw [List.mem_singleton] at hw
    subst hw
    refine ⟨?_, h0, h1⟩
    have : w = W.getD out 0 := hG
    rw [this]
    exact getD_mem W out (by omega)
  | g :: gs, W, hg, hW, hG, h0, h1 => by
    obtain ⟨gop, glen⟩ := hg g (by simp)
    have hW' : ∀ w ∈ W ++ [gw (2 ^ N - 1) W g], w < 2 ^ N := by
      intro w hw
      rcases List.mem_append.1 hw with h | h
      · exact hW w h
      · rw [List.mem_singleton.1 h]; exact gw_lt W hW g
    obtain ⟨T, hn, hT, hL⟩ := live_of_run (out := out) gs (W ++ [gw (2 ^ N - 1) W g])
      (fun g h => hg g (by simp [h])) hW' hG h0 h1
    have hnew := gw_new W hW g gop glen
    generalize gw (2 ^ N - 1) W g = x at *
    by_cases hx : x ∈ W ∨ x ∉ T
    · refine ⟨T, hn, ?_, hL.mono⟩
      intro w hw
      obtain ⟨m, p, q⟩ := hT w hw
      refine ⟨?_, p, q⟩
      rcases List.mem_append.1 m with h | h
      · exact h
      · have e := List.mem_singleton.1 h
        subst e
        rcases hx with hx | hx
        · exact hx
        · exact absurd hw hx
    · rw [not_or, not_not] at hx
      obtain ⟨xW, xT⟩ := hx
      obtain ⟨_, x0, x1⟩ := hT x xT
      obtain ⟨a, b, aW, bW, ab, a0, b0, a1, b1, hop⟩ := hnew xW x0 x1
      have hp : T.Perm (x :: T.erase x) := List.perm_cons_erase xT
      have hRn : (T.erase x).Nodup := hn.erase x
      have hxR : x ∉ T.erase x := hn.not_mem_erase
      have hR : ∀ w ∈ T.erase x, w ∈ W ∧ 0 < w ∧ w ≠ 2 ^ N - 1 := by
        intro w hw
        obtain ⟨m, p, q⟩ := hT w (List.mem_of_mem_erase hw)
        refine ⟨?_, p, q⟩
        rcases List.mem_append.1 m with h | h
        · exact h
        · rw [List.mem_singleton.1 h] at hw; exact absurd hw hxR
      generalize T.erase x = R at *
      refine ⟨a :: b :: (R.erase a).erase b, ?_, ?_, ?_⟩
      · have n1 : (R.erase a).Nodup := hRn.erase a
        have n2 : ((R.erase a).erase b).Nodup := n1.erase b
        have na : a ∉ (R.erase a).erase b := fun h => hRn.not_mem_erase (List.mem_of_mem_erase h)
        have nb : b ∉ (R.erase a).erase b := n1.not_mem_erase
        rw [List.nodup_cons, List.nodup_cons, List.mem_cons]
        exact ⟨fun h => h.elim ab na, nb, n2⟩
      · intro w hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact ⟨aW, a0, a1⟩
        rcases List.mem_cons.1 hw with rfl | hw
        · exact ⟨bW, b0, b1⟩
        · exact hR w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · refine Live.step hop x0 ?_ ?_ hL
        · intro h
          rcases List.mem_cons.1 h with rfl | h
          · exact xW aW
          rcases List.mem_cons.1 h with rfl | h
          · exact xW bW
          · exact hxR (List.mem_of_mem_erase (List.mem_of_mem_erase h))
        · by_cases ha : a ∈ R
          · have pa : R.Perm (a :: R.erase a) := List.perm_cons_erase ha
            by_cases hb : b ∈ R.erase a
            · right; right; right
              exact hp.trans ((pa.trans ((List.perm_cons_erase hb).cons a)).cons x)
            · right; left
              rw [List.erase_of_not_mem hb]
              exact hp.trans (pa.cons x)
          · rw [List.erase_of_not_mem ha]
            by_cases hb : b ∈ R
            · right; right; left
              exact hp.trans ((List.perm_cons_erase hb).cons x)
            · left
              rw [List.erase_of_not_mem hb]
              exact hp

/-! ### the constants of this row -/

def NN : ℕ := nat_lit 25
def GG : ℕ := nat_lit 25957441
def OO : ℕ := nat_lit 33554431
def MM : ℕ := nat_lit 33554432
def R1 : ℕ := nat_lit 69617320031858204837840267450770225636078292541218070836829602348185481420266137481453898552699191362746374126519781345217325968325352919631654692039642324572985874407452132051244306923521
def R2 : ℕ := nat_lit 4149515692546197380574965220494733939690077243551978469704793508923056713319419730902753648059663591445950145566247353804539665532985234843284012335473317213692692469196492111872001
def DD : ℕ := nat_lit 69617320031858204837840267450770225636078292541218070836829602348185481420266137481453898552699191362746374126519781345217325968325352919631654692039642324572985874407452132051244306923521
def FF : ℕ := nat_lit 401254024963177407513225632002358906908722531188812797208744517775369327554128049112343406260497580999133491141660701260537407028591217182023376409463765527702412260281630999969792
def BX : List ℕ := [nat_lit 31, nat_lit 992, nat_lit 31744, nat_lit 1015808, nat_lit 32505856, nat_lit 1082401, nat_lit 2164802, nat_lit 4329604, nat_lit 8659208, nat_lit 17318416]
def BD : List ℕ := [nat_lit 32505856, nat_lit 17318416, nat_lit 8659208, nat_lit 4329604, nat_lit 2164802, nat_lit 1082401, nat_lit 1015808, nat_lit 31744, nat_lit 992, nat_lit 31]

def rep (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + 2 ^ s * rep s n

def spr (s : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, w => w % 2 + 2 ^ s * spr s n (w / 2)

theorem hO : OO = 2 ^ NN - 1 := by decide +kernel
theorem hM : MM = 2 ^ NN := by decide +kernel
theorem hR1 : R1 = rep (NN + 1) NN := by decide +kernel
theorem hR2 : R2 = rep NN NN := by decide +kernel
theorem hD : DD = spr (NN + 1) NN (2 ^ NN - 1) := by decide +kernel
theorem hF1 : FF < 2 ^ (NN * (NN + 1)) := by decide +kernel
theorem hF2 : ((List.range (NN * (NN + 1))).all fun j => !FF.testBit j ||
    (Nat.ble (j % (NN + 1) + 1) NN && Nat.ble (j / (NN + 1) + 1) NN &&
      GG.testBit (j % (NN + 1)) && !GG.testBit (j / (NN + 1)))) = true := by decide +kernel

theorem hF (j : ℕ) (h : FF.testBit j = true) : ∃ p q, p < NN ∧ q < NN ∧ j = (NN + 1) * q + p ∧
    GG.testBit p = true ∧ GG.testBit q = false := by
  have hj : j < NN * (NN + 1) := by
    by_contra hc
    have : FF.testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hF1 (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [this] at h
    exact Bool.false_ne_true h
  have e := List.all_eq_true.1 hF2 j (List.mem_range.2 hj)
  rw [h] at e
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true'] at e
  obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := e
  exact ⟨j % (NN + 1), j / (NN + 1), e1, e2, (Nat.div_add_mod j (NN + 1)).symm, e3, e4⟩

theorem tb (a : ℕ) {b s : ℕ} (h : b < 2 ^ s) (j : ℕ) :
    (2 ^ s * a + b).testBit j = if j < s then b.testBit j else a.testBit (j - s) :=
  Nat.testBit_two_pow_mul_add a h j

theorem rep_bit {s w p : ℕ} (hw : w < 2 ^ s) (hp : p < s) : ∀ (n q : ℕ), q < n →
    (w * rep s n).testBit (s * q + p) = w.testBit p
  | 0, q, h => absurd h (by omega)
  | n + 1, 0, _ => by
    have e : w * rep s (n + 1) = 2 ^ s * (w * rep s n) + w := by rw [rep]; ring
    rw [e, tb _ hw, Nat.mul_zero, Nat.zero_add, ite_eq_left hp]
  | n + 1, q + 1, h => by
    have e : w * rep s (n + 1) = 2 ^ s * (w * rep s n) + w := by rw [rep]; ring
    have i : s * (q + 1) + p = s * q + p + s := by ring
    rw [e, tb _ hw, i, ite_eq_right (by omega), Nat.add_sub_cancel]
    exact rep_bit hw hp n q (by omega)

theorem spr_mul {N s p : ℕ} (hN : N ≤ s) (hp : p < N) : ∀ (n q w : ℕ), q < n →
    (spr s n w * (2 ^ N - 1)).testBit (s * q + p) = w.testBit q
  | 0, q, _, h => absurd h (by omega)
  | n + 1, q, w, h => by
    have e : spr s (n + 1) w * (2 ^ N - 1)
        = 2 ^ s * (spr s n (w / 2) * (2 ^ N - 1)) + (w % 2) * (2 ^ N - 1) := by rw [spr]; ring
    have hb : (w % 2) * (2 ^ N - 1) < 2 ^ s := by
      have h1 : 2 ^ N ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hN
      have h0 : 0 < 2 ^ N := Nat.two_pow_pos N
      rcases Nat.mod_two_eq_zero_or_one w with m | m <;> rw [m] <;> omega
    rw [e, tb _ hb]
    cases q with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, ite_eq_left (by omega)]
      rcases Nat.mod_two_eq_zero_or_one w with m | m <;>
        simp [m, Nat.testBit_zero, Nat.testBit_two_pow_sub_one, hp]
    | succ q =>
      have i : s * (q + 1) + p = s * q + p + s := by ring
      rw [i, ite_eq_right (by omega), Nat.add_sub_cancel, spr_mul hN hp n q _ (by omega), Nat.testBit_succ]

theorem spr_bit {s : ℕ} (hs : 0 < s) : ∀ (n w j : ℕ),
    (spr s n w).testBit j = (decide (j % s = 0) && decide (j / s < n) && w.testBit (j / s))
  | 0, w, j => by simp [spr]
  | n + 1, w, j => by
    have hb : w % 2 < 2 ^ s := by
      have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
      omega
    rw [spr, Nat.add_comm, tb _ hb]
    by_cases hj : j < s
    · rw [ite_eq_left hj, Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]
      cases j with
      | zero => simp [Nat.testBit_zero]
      | succ j =>
        rw [Nat.testBit_succ]
        have : w % 2 / 2 = 0 := by omega
        simp [this]
    · rw [ite_eq_right hj, spr_bit hs n]
      obtain ⟨i, rfl⟩ : ∃ i, j = i + s := ⟨j - s, by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_mod_right, Nat.add_div_right _ hs, Nat.testBit_succ]
      simp

theorem spread {N w : ℕ} (hw : w < 2 ^ N) :
    (w * rep N N) &&& spr (N + 1) N (2 ^ N - 1) = spr (N + 1) N w := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, spr_bit (by omega), spr_bit (by omega)]
  by_cases h1 : j % (N + 1) = 0
  · by_cases h2 : j / (N + 1) < N
    · have e : j = N * (j / (N + 1)) + j / (N + 1) := by
        have := Nat.div_add_mod j (N + 1)
        rw [h1] at this
        nlinarith [this]
      have := rep_bit (n := N) (q := j / (N + 1)) (p := j / (N + 1)) hw h2 h2
      rw [← e] at this
      rw [this]
      simp [h1, h2, Nat.testBit_two_pow_sub_one]
    · simp [h2]
  · simp [h1]

/-- The pairs (true point, false point) of the goal that the word `w` does not tell apart. -/
def U (w : ℕ) : ℕ :=
  Nat.land (Nat.lor (Nat.xor (Nat.mul w R1) FF) (Nat.mul (Nat.land (Nat.mul w R2) DD) OO)) FF

theorem U_eq (w : ℕ) : U w = ((w * R1) ^^^ FF ||| ((w * R2) &&& DD) * OO) &&& FF := rfl

theorem U_bit {w p q : ℕ} (hw : w < 2 ^ NN) (hp : p < NN) (hq : q < NN) (wp : w.testBit p = true)
    (wq : w.testBit q = false) : (U w).testBit ((NN + 1) * q + p) = false := by
  have hw' : w < 2 ^ (NN + 1) := lt_of_lt_of_le hw (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [U_eq, hR2, hD, spread hw, hO, hR1, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
    rep_bit hw' (by omega) NN q hq, spr_mul (by omega) hp NN q w hq, wp, wq]
  cases FF.testBit ((NN + 1) * q + p) <;> rfl

/-! ### the checker -/

abbrev WL := List (ℕ × ℕ)

abbrev TR := List (ℕ × List ℕ)

noncomputable def force {α : Type} (n : ℕ) (k : ℕ → α) : α := Nat.rec (k Nat.zero) (fun m _ => k (Nat.succ m)) n

theorem force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := by cases n <;> rfl

noncomputable def andU (l : WL) : ℕ → ℕ := List.rec (fun s => s) (fun p _ ih s => ih (Nat.land s p.2)) l

noncomputable def len (l : WL) : ℕ := List.rec Nat.zero (fun _ _ ih => Nat.succ ih) l

noncomputable def revApp (l : WL) : WL → WL := List.rec (fun s => s) (fun p _ ih s => ih (List.cons p s)) l

noncomputable def pk (l : WL) : ℕ := List.rec Nat.zero (fun p _ ih => Nat.add p.1 (Nat.mul MM ih)) l

noncomputable def insPk (g : ℕ) (l : WL) : ℕ :=
  List.rec g (fun p t ih => bif Nat.ble g p.1 then Nat.add g (Nat.mul MM (Nat.add p.1 (Nat.mul MM (pk t))))
    else Nat.add p.1 (Nat.mul MM ih)) l

noncomputable def insW (a u : ℕ) (l : WL) : WL :=
  List.rec [(a, u)] (fun p t ih => bif Nat.ble a p.1 then (a, u) :: p :: t else p :: ih) l

noncomputable def has (g : ℕ) (l : WL) : Bool := List.rec false (fun p _ ih => bif Nat.beq g p.1 then true else ih) l

noncomputable def inL (x : ℕ) (l : List ℕ) : Bool :=
  List.rec false (fun y _ ih => bif Nat.beq x y then true else ih) l

noncomputable def mem (x : ℕ) (t : TR) : Bool :=
  List.rec false (fun p _ ih => bif Nat.ble x p.1 then inL x p.2 else ih) t

noncomputable def allL (p : ℕ → Bool) (l : List ℕ) : Bool :=
  List.rec true (fun y _ ih => bif p y then ih else false) l

noncomputable def tall (p : ℕ → Bool) (t : TR) : Bool :=
  List.rec true (fun b _ ih => bif allL p b.2 then ih else false) t

noncomputable def fnd (x : ℕ) (t : TR) : Bool := force x fun x => mem x t

noncomputable def one (t : TR) (s : Bool) (a ua b ub : ℕ) (R : WL) (r g : ℕ) : Bool :=
  force g fun g => force (Nat.land (U g) r) fun v =>
    bif (bif Nat.beq v 0 then (bif fnd (insPk g R) t then true else bif Nat.beq g a then true else
      bif Nat.beq g b then true else has g R) else true) then
      (bif s then
        (bif (bif Nat.beq (Nat.land v ua) 0 then fnd (insPk g (insW a ua R)) t else true) then
          (bif Nat.beq (Nat.land v ub) 0 then fnd (insPk g (insW b ub R)) t else true) else false)
        else true)
    else false

noncomputable def cell (t : TR) (s : Bool) (a ua b ub : ℕ) (R : WL) : Bool :=
  force (andU R FF) fun r =>
    bif one t s a ua b ub R r (Nat.land a b) then one t s a ua b ub R r (Nat.lor a b) else false

noncomputable def inner (t : TR) (s : Bool) (a ua : ℕ) (l : WL) : WL → Bool :=
  List.rec (fun _ => true) (fun p r ih left => Prod.rec (fun b ub =>
    bif cell t s a ua b ub (revApp left r) then ih ((b, ub) :: left) else false) p) l

noncomputable def outer (t : TR) (s : Bool) (l : WL) : WL → Bool :=
  List.rec (fun _ => true) (fun p r ih left => Prod.rec (fun a ua =>
    bif inner t s a ua r left then ih ((a, ua) :: left) else false) p) l

/-- All next states of the state `l` with `k` gates left are in the tree `t`. -/
noncomputable def ok (t : TR) (k : ℕ) (l : WL) : Bool :=
  force (len l) fun r => bif Nat.ble k r then (bif Nat.ble 2 r then
    (outer t (Nat.beq r k) l []) else false) else false

noncomputable def unp (f : ℕ) : ℕ → (WL → Bool) → Bool :=
  Nat.rec (fun x k => bif Nat.beq x 0 then k [] else false)
    (fun _ ih x k => bif Nat.beq x 0 then k [] else
      force (Nat.mod x MM) fun w => force (U w) fun u => ih (Nat.div x MM) fun l => k ((w, u) :: l)) f

noncomputable def lay (f : ℕ) (t' : TR) (k : ℕ) (t : TR) : Bool := tall (fun x => unp f x (ok t' k)) t

noncomputable def ini (t : TR) (K : ℕ) (B : List ℕ) : WL → ℕ → Bool :=
  List.rec (fun l s => bif Nat.beq s 0 then (bif Nat.ble (len l) K then fnd (pk l) t else true) else true)
    (fun w _ ih l s => force (U w) fun u => bif ih ((w, u) :: l) (Nat.land s u) then ih l s else false) B

/-! ### the checker is sound -/

theorem bif_and {a b : Bool} (h : (bif a then b else false) = true) : a = true ∧ b = true := by
  cases a <;> simp_all

theorem bif_imp {a b : Bool} (h : (bif a then b else true) = true) (ha : a = true) : b = true := by
  subst ha; simpa using h

def mk : List ℕ → WL
  | [] => []
  | w :: r => (w, U w) :: mk r

def pack : List ℕ → ℕ
  | [] => 0
  | w :: r => w + MM * pack r

theorem len_mk : ∀ l : List ℕ, len (mk l) = l.length
  | [] => rfl
  | _ :: r => congrArg Nat.succ (len_mk r)

theorem pk_mk : ∀ l : List ℕ, pk (mk l) = pack l
  | [] => rfl
  | w :: r => congrArg (fun z => w + MM * z) (pk_mk r)

theorem revApp_mk : ∀ l r : List ℕ, revApp (mk l) (mk r) = mk (l.reverse ++ r)
  | [], _ => rfl
  | w :: l, r => by
    have e : revApp (mk (w :: l)) (mk r) = revApp (mk l) (mk (w :: r)) := rfl
    rw [e, revApp_mk l (w :: r)]
    simp

theorem insPk_mk (g : ℕ) : ∀ l : List ℕ, ∃ l', l'.Perm (g :: l) ∧ insPk g (mk l) = pack l'
  | [] => ⟨[g], List.Perm.refl _, rfl⟩
  | w :: l => by
    have e : insPk g (mk (w :: l)) = bif Nat.ble g w then g + MM * (w + MM * pk (mk l))
      else w + MM * insPk g (mk l) := rfl
    cases h : Nat.ble g w
    · obtain ⟨l', p, q⟩ := insPk_mk g l
      refine ⟨w :: l', (p.cons w).trans (List.Perm.swap g w l), ?_⟩
      rw [e, h, q]
      rfl
    · refine ⟨g :: w :: l, List.Perm.refl _, ?_⟩
      rw [e, h, pk_mk]
      rfl

theorem insW_mk (a : ℕ) : ∀ l : List ℕ, ∃ l', l'.Perm (a :: l) ∧ insW a (U a) (mk l) = mk l'
  | [] => ⟨[a], List.Perm.refl _, rfl⟩
  | w :: l => by
    have e : insW a (U a) (mk (w :: l)) = bif Nat.ble a w then (a, U a) :: mk (w :: l)
      else (w, U w) :: insW a (U a) (mk l) := rfl
    cases h : Nat.ble a w
    · obtain ⟨l', p, q⟩ := insW_mk a l
      refine ⟨w :: l', (p.cons w).trans (List.Perm.swap a w l), ?_⟩
      rw [e, h, q]
      rfl
    · refine ⟨a :: w :: l, List.Perm.refl _, ?_⟩
      rw [e, h]
      rfl

theorem has_mk (g : ℕ) : ∀ l : List ℕ, has g (mk l) = true → g ∈ l
  | [], h => absurd h Bool.false_ne_true
  | w :: l, h => by
    have e : has g (mk (w :: l)) = bif Nat.beq g w then true else has g (mk l) := rfl
    rw [e] at h
    cases q : Nat.beq g w
    · rw [q] at h
      exact List.mem_cons_of_mem _ (has_mk g l h)
    · rw [Nat.eq_of_beq_eq_true q]
      exact List.mem_cons_self

theorem andU_bit (j : ℕ) : ∀ (l : List ℕ) (s : ℕ),
    (andU (mk l) s).testBit j = true → s.testBit j = true ∧ ∀ w ∈ l, (U w).testBit j = true
  | [], s, h => ⟨h, by simp⟩
  | w :: l, s, h => by
    have e : andU (mk (w :: l)) s = andU (mk l) (s &&& U w) := rfl
    rw [e] at h
    obtain ⟨h1, h2⟩ := andU_bit j l _ h
    rw [Nat.testBit_and, Bool.and_eq_true] at h1
    refine ⟨h1.1, ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1.2
    · exact h2 x hx

theorem allL_mem (p : ℕ → Bool) (x : ℕ) : ∀ l : List ℕ, allL p l = true → inL x l = true → p x = true
  | [], _, h => absurd h Bool.false_ne_true
  | y :: l, h, hm => by
    have e : allL p (y :: l) = bif p y then allL p l else false := rfl
    have e' : inL x (y :: l) = bif Nat.beq x y then true else inL x l := rfl
    rw [e] at h
    rw [e'] at hm
    obtain ⟨h1, h2⟩ := bif_and h
    cases q : Nat.beq x y
    · rw [q] at hm
      exact allL_mem p x l h2 hm
    · rw [Nat.eq_of_beq_eq_true q]
      exact h1

theorem tall_mem (p : ℕ → Bool) (x : ℕ) : ∀ t : TR, tall p t = true → mem x t = true → p x = true
  | [], _, h => absurd h Bool.false_ne_true
  | b :: t, h, hm => by
    have e : tall p (b :: t) = bif allL p b.2 then tall p t else false := rfl
    have e' : mem x (b :: t) = bif Nat.ble x b.1 then inL x b.2 else mem x t := rfl
    rw [e] at h
    rw [e'] at hm
    obtain ⟨h1, h2⟩ := bif_and h
    cases q : Nat.ble x b.1
    · rw [q] at hm
      exact tall_mem p x t h2 hm
    · rw [q] at hm
      exact allL_mem p x b.2 h1 hm

theorem fnd_eq (x : ℕ) (t : TR) : fnd x t = mem x t := force_eq x _

/-- Words of a state. -/
def Ok (l : List ℕ) : Prop := ∀ w ∈ l, 0 < w ∧ w < 2 ^ NN

/-- No state listed in `t` can reach the goal with `k` gates. -/
def Dead (k : ℕ) (t : TR) : Prop :=
  ∀ L T : List ℕ, Ok L → mem (pack L) t = true → T.Perm L → ¬ Live GG k T

theorem zero_of {k v : ℕ} {T : List ℕ} (hT : Ok T) (h : Live GG k T)
    (hv : ∀ j, v.testBit j = true → FF.testBit j = true ∧ ∀ w ∈ T, (U w).testBit j = true) : v = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.zero_testBit]
  by_contra hc
  rw [Bool.not_eq_false] at hc
  obtain ⟨h1, h2⟩ := hv j hc
  obtain ⟨p, q, hp, hq, rfl, gp, gq⟩ := hF j h1
  obtain ⟨w, hw, wp, wq⟩ := Live.sep p q gp gq h
  have := h2 w hw
  rw [U_bit (hT w hw).2 hp hq wp wq] at this
  exact Bool.false_ne_true this

theorem one_sound {k a b g : ℕ} {t : TR} {s : Bool} {R T : List ℕ} (hd : Dead k t)
    (ha : 0 < a ∧ a < 2 ^ NN) (hb : 0 < b ∧ b < 2 ^ NN) (hR : Ok R) (hg : 0 < g ∧ g < 2 ^ NN)
    (hn : g ∉ a :: b :: R)
    (h : one t s a (U a) b (U b) (mk R) (andU (mk R) FF) g = true)
    (hT : T.Perm (g :: R) ∨ (s = true ∧ (T.Perm (g :: a :: R) ∨ T.Perm (g :: b :: R))))
    (hl : Live GG k T) : False := by
  simp only [one, force_eq, fnd_eq] at h
  obtain ⟨h1, h2⟩ := bif_and h
  have hOk : ∀ l : List ℕ, Ok l → Ok (g :: l) := by
    intro l h w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact hg
    · exact h w hw
  have hOa : ∀ c, (0 < c ∧ c < 2 ^ NN) → Ok (c :: R) := by
    intro c hc w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact hc
    · exact hR w hw
  have key : ∀ j, (Nat.land (U g) (andU (mk R) FF)).testBit j = true →
      FF.testBit j = true ∧ ∀ w ∈ g :: R, (U w).testBit j = true := by
    intro j hj
    have e : Nat.land (U g) (andU (mk R) FF) = U g &&& andU (mk R) FF := rfl
    rw [e, Nat.testBit_and, Bool.and_eq_true] at hj
    obtain ⟨j1, j2⟩ := andU_bit j R FF hj.2
    refine ⟨j1, ?_⟩
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact hj.1
    · exact j2 w hw
  have Operm : ∀ {x y : List ℕ}, x.Perm y → Ok y → Ok x := fun p h w hw => h w (p.mem_iff.1 hw)
  have keyc : ∀ c, (0 < c ∧ c < 2 ^ NN) → T.Perm (g :: c :: R) →
      Nat.land (Nat.land (U g) (andU (mk R) FF)) (U c) = 0 := by
    intro c hc hT
    refine zero_of (Operm hT (hOk _ (hOa c hc))) hl ?_
    intro j hj
    have e : Nat.land (Nat.land (U g) (andU (mk R) FF)) (U c)
      = Nat.land (U g) (andU (mk R) FF) &&& U c := rfl
    rw [e, Nat.testBit_and, Bool.and_eq_true] at hj
    obtain ⟨j1, j2⟩ := key j hj.1
    refine ⟨j1, ?_⟩
    intro w hw
    have hw := hT.mem_iff.1 hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact j2 w List.mem_cons_self
    rcases List.mem_cons.1 hw with rfl | hw
    · exact hj.2
    · exact j2 w (List.mem_cons_of_mem _ hw)
  have fin : ∀ c, (0 < c ∧ c < 2 ^ NN) → T.Perm (g :: c :: R) →
      mem (insPk g (insW c (U c) (mk R))) t = true → False := by
    intro c hc hT hm
    obtain ⟨l1, p1, e1⟩ := insW_mk c R
    rw [e1] at hm
    obtain ⟨l2, p2, e2⟩ := insPk_mk g l1
    rw [e2] at hm
    have p3 : l2.Perm (g :: c :: R) := p2.trans (p1.cons g)
    exact hd l2 T (Operm p3 (hOk _ (hOa c hc))) hm (hT.trans p3.symm) hl
  rcases hT with hT | ⟨hs, hT⟩
  · have v0 := zero_of (v := Nat.land (U g) (andU (mk R) FF)) (Operm hT (hOk R hR)) hl (by
      intro j hj
      obtain ⟨j1, j2⟩ := key j hj
      exact ⟨j1, fun w hw => j2 w (hT.mem_iff.1 hw)⟩)
    have h1 := bif_imp h1 (by rw [v0]; rfl)
    cases hm : mem (insPk g (mk R)) t
    · rw [hm] at h1
      cases q1 : Nat.beq g a
      · rw [q1] at h1
        cases q2 : Nat.beq g b
        · rw [q2] at h1
          exact hn (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (has_mk g R h1)))
        · exact hn (by rw [Nat.eq_of_beq_eq_true q2]; simp)
      · exact hn (by rw [Nat.eq_of_beq_eq_true q1]; simp)
    · obtain ⟨l', p, e⟩ := insPk_mk g R
      rw [e] at hm
      exact hd l' T (Operm p (hOk R hR)) hm (hT.trans p.symm) hl
  · have h2 := bif_imp h2 hs
    obtain ⟨h3, h4⟩ := bif_and h2
    rcases hT with hT | hT
    · exact fin a ha hT (bif_imp h3 (by rw [keyc a ha hT]; rfl))
    · exact fin b hb hT (bif_imp h4 (by rw [keyc b hb hT]; rfl))

theorem inner_sound (t : TR) (s : Bool) (a ua : ℕ) : ∀ (l2 l3 left : List ℕ) (b : ℕ),
    inner t s a ua (mk (l2 ++ b :: l3)) (mk left) = true →
    cell t s a ua b (U b) (mk (left.reverse ++ (l2 ++ l3))) = true
  | [], l3, left, b, h => by
    have e : inner t s a ua (mk (b :: l3)) (mk left) = bif cell t s a ua b (U b) (revApp (mk left) (mk l3))
      then inner t s a ua (mk l3) (mk (b :: left)) else false := rfl
    rw [List.nil_append, e, revApp_mk] at h
    exact (bif_and h).1
  | c :: l2, l3, left, b, h => by
    have e : inner t s a ua (mk (c :: (l2 ++ b :: l3))) (mk left)
      = bif cell t s a ua c (U c) (revApp (mk left) (mk (l2 ++ b :: l3)))
      then inner t s a ua (mk (l2 ++ b :: l3)) (mk (c :: left)) else false := rfl
    rw [List.cons_append, e] at h
    have := inner_sound t s a ua l2 l3 (c :: left) b (bif_and h).2
    simpa using this

theorem outer_sound (t : TR) (s : Bool) : ∀ (l1 l2 l3 left : List ℕ) (a b : ℕ),
    outer t s (mk (l1 ++ a :: (l2 ++ b :: l3))) (mk left) = true →
    cell t s a (U a) b (U b) (mk (left.reverse ++ (l1 ++ (l2 ++ l3)))) = true
  | [], l2, l3, left, a, b, h => by
    have e : outer t s (mk (a :: (l2 ++ b :: l3))) (mk left)
      = bif inner t s a (U a) (mk (l2 ++ b :: l3)) (mk left)
      then outer t s (mk (l2 ++ b :: l3)) (mk (a :: left)) else false := rfl
    rw [List.nil_append, e] at h
    exact inner_sound t s a (U a) l2 l3 left b (bif_and h).1
  | c :: l1, l2, l3, left, a, b, h => by
    have e : outer t s (mk (c :: (l1 ++ a :: (l2 ++ b :: l3)))) (mk left)
      = bif inner t s c (U c) (mk (l1 ++ a :: (l2 ++ b :: l3))) (mk left)
      then outer t s (mk (l1 ++ a :: (l2 ++ b :: l3))) (mk (c :: left)) else false := rfl
    rw [List.cons_append, e] at h
    have := outer_sound t s l1 l2 l3 (c :: left) a b (bif_and h).2
    simpa using this

theorem two_split {a b : ℕ} {L R : List ℕ} (h : L.Perm (a :: b :: R)) :
    ∃ l1 l2 l3 x y, L = l1 ++ x :: (l2 ++ y :: l3) ∧ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∧
      (l1 ++ (l2 ++ l3)).Perm R := by
  obtain ⟨s, u, rfl⟩ := List.append_of_mem (h.mem_iff.2 List.mem_cons_self)
  have h' : (s ++ u).Perm (b :: R) := (List.perm_cons a).1 (List.perm_middle.symm.trans h)
  rcases List.mem_append.1 (h'.mem_iff.2 List.mem_cons_self) with hb | hb
  · obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hb
    refine ⟨l1, l2, u, b, a, by simp, Or.inr ⟨rfl, rfl⟩, ?_⟩
    have : (b :: (l1 ++ l2 ++ u)).Perm (b :: R) := by
      refine List.Perm.trans ?_ h'
      have := (List.perm_middle (a := b) (l₁ := l1) (l₂ := l2 ++ u)).symm
      simpa using this
    have := (List.perm_cons b).1 this
    simpa using this
  · obtain ⟨l2, l3, rfl⟩ := List.append_of_mem hb
    refine ⟨s, l2, l3, a, b, rfl, Or.inl ⟨rfl, rfl⟩, ?_⟩
    have : (b :: (s ++ l2 ++ l3)).Perm (b :: R) := by
      refine List.Perm.trans ?_ h'
      have := (List.perm_middle (a := b) (l₁ := s ++ l2) (l₂ := l3)).symm
      simpa using this
    have := (List.perm_cons b).1 this
    simpa using this

theorem unp_sound : ∀ (f : ℕ) (L : List ℕ), Ok L → ∀ k : WL → Bool,
    unp f (pack L) k = true → k (mk L) = true
  | 0, [], _, k, h => h
  | 0, w :: r, hL, k, h => by
    have e : unp 0 (pack (w :: r)) k = bif Nat.beq (pack (w :: r)) 0 then k [] else false := rfl
    rw [e] at h
    have h0 := Nat.eq_of_beq_eq_true (bif_and h).1
    have := (hL w List.mem_cons_self).1
    simp only [pack] at h0
    omega
  | f + 1, [], _, k, h => h
  | f + 1, w :: r, hL, k, h => by
    have e : unp (f + 1) (pack (w :: r)) k = bif Nat.beq (pack (w :: r)) 0 then k [] else
      force (pack (w :: r) % MM) fun w' => force (U w') fun u =>
        unp f (pack (w :: r) / MM) fun l => k ((w', u) :: l) := rfl
    have hw := hL w List.mem_cons_self
    rw [← hM] at hw
    have n0 : Nat.beq (pack (w :: r)) 0 = false := by
      rw [← Bool.not_eq_true]
      intro h
      have h0 := Nat.eq_of_beq_eq_true h
      simp only [pack] at h0
      omega
    have hm : pack (w :: r) % MM = w := by
      simp only [pack]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw.2]
    have hd : pack (w :: r) / MM = pack r := by
      simp only [pack]
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hw.2, Nat.zero_add]
    rw [e, n0, Bool.cond_false, force_eq, force_eq, hm, hd] at h
    exact unp_sound f r (fun x hx => hL x (List.mem_cons_of_mem _ hx)) _ h

theorem dead_succ {f k : ℕ} {t' t : TR} (hd : Dead k t') (h : lay f t' (k + 1) t = true) : Dead (k + 1) t := by
  intro L T hL hm hp hl
  have h1 := tall_mem _ _ t h hm
  have h2 := unp_sound f L hL _ h1
  simp only [ok, force_eq, len_mk] at h2
  obtain ⟨b1, h2⟩ := bif_and h2
  obtain ⟨b2, h2⟩ := bif_and h2
  rw [Nat.ble_eq] at b1 b2
  rcases hl with rfl | ⟨a, b, g, R, T', rfl, hg, g0, gn, hT, hl⟩
  · have := hp.length_eq
    simp only [List.length_singleton] at this
    omega
  · obtain ⟨l1, l2, l3, x, y, rfl, hxy, hR⟩ := two_split hp.symm
    have hc := outer_sound t' _ l1 l2 l3 [] x y h2
    rw [List.reverse_nil, List.nil_append] at hc
    have oR : Ok (l1 ++ (l2 ++ l3)) := by
      intro w hw
      apply hL
      simp only [List.mem_append, List.mem_cons] at hw ⊢
      tauto
    have ox := hL x (by simp)
    have oy := hL y (by simp)
    have hlen := hl.len
    have hlR := hR.length_eq
    simp only [List.length_append, List.length_cons] at b1 hlR h2 hc
    generalize l1 ++ (l2 ++ l3) = Q at *
    simp only [cell, force_eq] at hc
    obtain ⟨c1, c2⟩ := bif_and hc
    have hs : (T'.Perm (g :: a :: R) ∨ T'.Perm (g :: b :: R)) →
        Nat.beq (l1.length + (l2.length + (l3.length + 1) + 1)) (k + 1) = true := by
      intro h
      have : T'.length = R.length + 2 := by
        rcases h with h | h <;> (rw [h.length_eq]; simp)
      exact Nat.beq_eq_true_eq _ _ ▸ (by omega)
    have hT2 : T'.Perm (g :: Q) ∨ (Nat.beq (l1.length + (l2.length + (l3.length + 1) + 1)) (k + 1) = true ∧
        (T'.Perm (g :: x :: Q) ∨ T'.Perm (g :: y :: Q))) := by
      rcases hT with h | h | h | h
      · exact Or.inl (h.trans (hR.symm.cons g))
      · refine Or.inr ⟨hs (Or.inl h), ?_⟩
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (h.trans ((hR.symm.cons _).cons g))
        · exact Or.inr (h.trans ((hR.symm.cons _).cons g))
      · refine Or.inr ⟨hs (Or.inr h), ?_⟩
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (h.trans ((hR.symm.cons _).cons g))
        · exact Or.inl (h.trans ((hR.symm.cons _).cons g))
      · have := h.length_eq
        simp only [List.length_cons] at this
        omega
    have gn2 : g ∉ x :: y :: Q := by
      intro h
      apply gn
      simp only [List.mem_cons, hR.mem_iff] at h ⊢
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact h.elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h)))
    have hg2 : g = Nat.land x y ∨ g = Nat.lor x y := by
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hg
      · rcases hg with h | h
        · left; rw [h, Nat.and_comm]; rfl
        · right; rw [h, Nat.or_comm]; rfl
    rcases hg2 with rfl | rfl
    · exact one_sound hd ox oy oR ⟨g0, Nat.and_lt_two_pow _ oy.2⟩ gn2 c1 hT2 hl
    · exact one_sound hd ox oy oR ⟨g0, Nat.or_lt_two_pow ox.2 oy.2⟩ gn2 c2 hT2 hl

theorem dead_leaf (k : ℕ) : Dead k [] := fun _ _ _ h => absurd h Bool.false_ne_true

theorem ini_sound (t : TR) (K : ℕ) : ∀ (B : List ℕ) (ch : List ℕ) (s : ℕ), ini t K B (mk ch) s = true →
    ∀ l : List ℕ, List.Sublist l B → (l.reverse ++ ch).length ≤ K →
    (∀ j, s.testBit j = true → ∃ w ∈ l, (U w).testBit j = false) → mem (pack (l.reverse ++ ch)) t = true
  | [], ch, s, h, l, hl, hk, hs => by
    have e : ini t K [] (mk ch) s = bif Nat.beq s 0 then (bif Nat.ble (len (mk ch)) K then fnd (pk (mk ch)) t
      else true) else true := rfl
    rw [List.sublist_nil] at hl
    subst hl
    rw [e, len_mk, pk_mk, fnd_eq] at h
    rw [List.reverse_nil, List.nil_append] at hk ⊢
    have s0 : s = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.zero_testBit]
      by_contra hc
      rw [Bool.not_eq_false] at hc
      obtain ⟨w, hw, _⟩ := hs j hc
      simp at hw
    exact bif_imp (bif_imp h (by rw [s0]; rfl)) (by rw [Nat.ble_eq]; exact hk)
  | w :: B, ch, s, h, l, hl, hk, hs => by
    have e : ini t K (w :: B) (mk ch) s = force (U w) fun u => bif ini t K B ((w, u) :: mk ch) (Nat.land s u)
      then ini t K B (mk ch) s else false := rfl
    rw [e, force_eq] at h
    obtain ⟨h1, h2⟩ := bif_and h
    rcases List.sublist_cons_iff.1 hl with hl' | ⟨r, rfl, hl'⟩
    · exact ini_sound t K B ch s h2 l hl' hk hs
    · have a : (w :: r).reverse ++ ch = r.reverse ++ (w :: ch) := by simp
      rw [a] at hk ⊢
      refine ini_sound t K B (w :: ch) _ h1 r hl' hk ?_
      intro j hj
      have e2 : Nat.land s (U w) = s &&& U w := rfl
      rw [e2, Nat.testBit_and, Bool.and_eq_true] at hj
      obtain ⟨x, hx, hx2⟩ := hs j hj.1
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [hj.2] at hx2
        exact absurd hx2.symm Bool.false_ne_true
      · exact ⟨x, hx, hx2⟩

/-! ### the states of this row -/

def T2 : TR := []
def T3 : TR := [(nat_lit 980450933840391582860743572480, [nat_lit 980450933840391582860743572480])]
theorem c3 : lay (nat_lit 11) T2 (nat_lit 3) T3 = true := by decide +kernel
def T4 : TR := [(nat_lit 32898393059277125831870728981723480095, [nat_lit 32898393059244484801339061489918573568, nat_lit 32898393059244484834741134026218668063, nat_lit 32898393059245503613791489883212087360, nat_lit 32898393059277125831870728981723480095]), (nat_lit 42493758471656185697610889076923204641, [nat_lit 32898474188882898189312885828851073055, nat_lit 41248947132562804231462917036016926751, nat_lit 41377581977220960264634704236950585375, nat_lit 42493758471656185697610889076923204641]), (nat_lit 42495098378340626936088270095777823744, [nat_lit 42495098051205305048614845410885763136, nat_lit 42495098051785022731560624149218984000, nat_lit 42495098378340626935115421002716151872, nat_lit 42495098378340626936088270095777823744]), (nat_lit 42499118098664481925592647021489029151, [nat_lit 42495098378611161866186056174713962527, nat_lit 42496438285033266201837499273778854912, nat_lit 42499118098393683760706842599431896064, nat_lit 42499118098664481925592647021489029151]), (nat_lit 42499118098664483144300519502353794016, [nat_lit 42499118098664483144300519502353794016])]
theorem c4 : lay (nat_lit 11) T3 (nat_lit 4) T4 = true := by decide +kernel
def T5 : TR := [(nat_lit 1382646224282070512533394664369332431496413248, [nat_lit 1103886892815690995748514647271087515912634399, nat_lit 1103886892815691036640469458683265704634875935, nat_lit 1103886892815691036641565046626427551755535328, nat_lit 1103886892815691037762352618204776636327395359, nat_lit 1103886892815725263206675619796242205052503008, nat_lit 1103886892816786286759066647805294945635401759, nat_lit 1382646224262618414961792972006884578674344000, nat_lit 1382646224282070512533394664369332431496413248]), (nat_lit 1382646235248536007373106066755624028843541472, [nat_lit 1382646235239449487870670118405695692479691776, nat_lit 1382646235239458328000490543403011719626227776, nat_lit 1382646235239458328033131652403215590680984576, nat_lit 1382646235239458328033131685837906238931697664, nat_lit 1382646235239733408181761282125168520730803200, nat_lit 1382646235248535973948724894147128548275519519, nat_lit 1382646235248536007373104848047751547978776607, nat_lit 1382646235248536007373106066755624028843541472]), (nat_lit 1384084991631173566889554793127479074300624927, [nat_lit 1384084980645236993143621625452020250859012127, nat_lit 1384084980645256007902624052768896803804282944, nat_lit 1384084980664708105473357825822642539509841951, nat_lit 1384084980664708105474225745131344656626352192, nat_lit 1384084991622087080811498797525252200820899871, nat_lit 1384084991622095920941320442383362245651333184, nat_lit 1384084991622095920973962733165227815810923520, nat_lit 1384084991631173566889554793127479074300624927]), (nat_lit 1388401260779086263928141962401928776094056479, [nat_lit 1384084991631173600313937147484984090449412127, nat_lit 1385523748005008594063421155062919834661583872, nat_lit 1388401249793149771966111322393071828934328351, nat_lit 1388401249812620884295847522763694117585158175, nat_lit 1388401260769999740671951275477450985631121439, nat_lit 1388401260769999744426800497352279704777817088, nat_lit 1388401260779086223036187153223537034413473823, nat_lit 1388401260779086263928141962401928776094056479]), (nat_lit 1425853929061602536784033324306112863914688576, [nat_lit 1388401260779086263929236444621344162785002464, nat_lit 1425853918084752481650614515888381120627115041, nat_lit 1425853918084771496408749023896555556455875617, nat_lit 1425853918084771497298518426160107793743347776, nat_lit 1425853918104223594870120118522555646565417024, nat_lit 1425853929061602536783014511853684470621174784, nat_lit 1425853929061602536783014545255757006921269279, nat_lit 1425853929061602536784033324306112863914688576]), (nat_lit 1425898877892481910645099613285537953506918464, [nat_lit 1425853929061602536815655542385351962426081311, nat_lit 1425853929061611410337214890751623497470967872, nat_lit 1425853929061611410337216142861567451631453152, nat_lit 1425853929061611410369857106556438805749988352, nat_lit 1425853929061886490518485666367268445994646528, nat_lit 1425853929070689056285449241495740326120259615, nat_lit 1425853929070689056285450460203612806985024480, nat_lit 1425898877892481910645099613285537953506918464]), (nat_lit 1425898888869331965777497208581200456368259103, [nat_lit 1425898877892481910645099614258387046568590336, nat_lit 1425898877892481911534000101089055948366938143, nat_lit 1425898877892500925403234121293712389335679040, nat_lit 1425898877892500925403234122266561482397350912, nat_lit 1425898877892500926293003524530151035469038560, nat_lit 1425898877911953023863736301459678237017767967, nat_lit 1425898877911953023864605216892598888291107808, nat_lit 1425898888869331965777497208581200456368259103]), (nat_lit 1426033757315670197627683555645026956895878144, [nat_lit 1425898888869331965810140607320599997003595807, nat_lit 1425898888869340839331701207796815486208967648, nat_lit 1425898888878418485279935558540932345996771359, nat_lit 1425943837700211339666521090104267883864423424, nat_lit 1425943837700819811926825346365849830384761856, nat_lit 1425943848677061394773003521046126708664566752, nat_lit 1425943848677345348506434613271762126816411679, nat_lit 1426033757315670197627683555645026956895878144]), (nat_lit 1426033768301606690479482380182378463562301471, [nat_lit 1426033757315670198517451740173521516402573343, nat_lit 1426033757315670198517452958881393997267338208, nat_lit 1426033757335141310847187940544143805053403167, nat_lit 1426033757335141310847189159252016285918168032, nat_lit 1426033768292520130085091621501136848698736671, nat_lit 1426033768292520170977046432913315037420978207, nat_lit 1426033768292520170978142020856476884541637600, nat_lit 1426033768301606690479482380182378463562301471])]
theorem c5 : lay (nat_lit 11) T4 (nat_lit 5) T5 = true := by decide +kernel
def T6 : TR := [(nat_lit 46393908712076779716927557973348762263131506058755072, [nat_lit 37040297680675393421962140863196674035664186394017823, nat_lit 46393908712076141687489614605469832044033150214503424, nat_lit 46393908712076141687518737144893908711773124612325440, nat_lit 46393908712076141687518737177535017711976995667082240, nat_lit 46393908712076141687518737177535051146667643917795328, nat_lit 46393908712076141688422572023877849217072290506767360, nat_lit 46393908712076141717345288117663918299587991327211551, nat_lit 46393908712076141717345321542043872200210991030468639, nat_lit 46393908712076141717345321542045090908083471895233504, nat_lit 46393908712076779716927557940707653262927635003998272, nat_lit 46393908712076779716927557973348762263131506058755072]), (nat_lit 46393909080398110436655103838953096763448541675813888, [nat_lit 46393908712076779716927557973348795697822154309468160, nat_lit 46393908712076779746783264877281805322366586032488512, nat_lit 46393908712076779746783264877283023997586872234673120, nat_lit 46393908712096558629504837489917674854016623040297984, nat_lit 46393908712729483831977783030938338681806632400191519, nat_lit 46393908712729483831977816455318292582429632103448607, nat_lit 46393908712729483831977816455319511290302112968213472, nat_lit 46393908712729483832006938994742481153430716713795648, nat_lit 46393908712729483832006938994743699828651002915980256, nat_lit 46393909080398110436655100084103874888619822529118239, nat_lit 46393909080398110436655103838953096763448541675813888]), (nat_lit 46393909080398408183726160780896197713716250341802976, [nat_lit 46393909080398110436655104959740668341798658113536031, nat_lit 46393909080398110436689289512109966478618976726286400, nat_lit 46393909080398110436689366304324808128394236769862624, nat_lit 46393909080398110437750353956455803666063427851255839, nat_lit 46393909080398110437750355078337857463827899114061855, nat_lit 46393909080398111558191184389425464089798782666932255, nat_lit 46393909080398111558191225281380275501976971389173791, nat_lit 46393909080398111558191225282475863445138818509833184, nat_lit 46393909080398408183726118767059334737560068536926272, nat_lit 46393909080398408183726159659014143915951779078996960, nat_lit 46393909080398408183726160780896197713716250341802976]), (nat_lit 46442185365281920810322084640579365690879218787811359, [nat_lit 46393909080398408184821409777610227314233527783947264, nat_lit 46393909080407638342928926015095620423561915293237279, nat_lit 46393909080407638342963116681040643341407373913783296, nat_lit 46393909080703003437416223809166987933036367052800031, nat_lit 46393909080703003437416264701121797111428108733382687, nat_lit 46393909080703003437416264702216279330843495424328672, nat_lit 46393909080703004558952386144643458069370893271826463, nat_lit 46442185365281920780466411128384059574530359991205919, nat_lit 46442185365281920780495533667809356103064352072925248, nat_lit 46442185365281920780495533700451646884929922232515584, nat_lit 46442185365281920810322084640579365690879218787811359]), (nat_lit 46442185733603890651168021804295720659481751808114719, [nat_lit 46442185365281920810322118064961720048384234936598559, nat_lit 46442185365282558809904354463623100654218862464598080, nat_lit 46442185365282558809904354496265391436084432624188416, nat_lit 46442185365282558839760061400199653170539798800106464, nat_lit 46442185365935262924954579553853786073097859860791327, nat_lit 46442185365935262924954612978236140430602876009578527, nat_lit 46442185365935262924983735517660329001603929481413600, nat_lit 46442185733603889529631856953006915950293452234686495, nat_lit 46442185733603889529631936261034092172922516771176479, nat_lit 46442185733603889530727150479371251057354655311855647, nat_lit 46442185733603890651168021804295720659481751808114719]), (nat_lit 46587015324899258089252351533468371019759283207143455, [nat_lit 46442185733604187276702956181929591307243006539596768, nat_lit 46442185733908782530393061224037244502719336193982495, nat_lit 46490462018487699874376165069708818976705007308536832, nat_lit 46490462018508116815458430535748644613649339842067456, nat_lit 46490462386809668622608693129937133234596146476744735, nat_lit 46490462386809668622642882557943224824595269535400928, nat_lit 46490462386809669744144777435258722435775106614558751, nat_lit 46490462386819196528882442268714037119762948058775583, nat_lit 46587015324899258059396681735093182759551249107910687, nat_lit 46587015324899258059396685489942404634379968254606336, nat_lit 46587015324899258089252351533468371019759283207143455]), (nat_lit 46587015693526117065110855225562039806122891405164575, [nat_lit 46587015324899258089252392425423180198151024887726111, nat_lit 46587015324899258089252392426517662417566411578672096, nat_lit 46587015325552600203884846446742791401977924280123423, nat_lit 46587015325552600203884887338697600580369665960706079, nat_lit 46587015325552600203884887339792082799785052651652064, nat_lit 46587015693221222692243414508849606240958752841793567, nat_lit 46587015693221224064349694398566630746303934194778143, nat_lit 46587015693221224064349731500498926761706346881482783, nat_lit 46587015693221224064386456229705474810508463346549728, nat_lit 46587015693221225268962565542377758019373248286818335, nat_lit 46587015693526117065110855225562039806122891405164575]), (nat_lit 47843718336309035411785613294761099213781897513533504, [nat_lit 47843718336308397382347636535143324094264413020781568, nat_lit 47843718336308397382347636535143357496336949320876063, nat_lit 47843718336308397382347636536162136546692806314295360, nat_lit 47843718336308397382347636567784354625931904825688095, nat_lit 47843718336308397382376792498947354662627387121860672, nat_lit 47843718336308397382376792498948606772571341282345952, nat_lit 47843718336308397382376792531589570467442695400881152, nat_lit 47843718336308397383280627377931332061414700435405824, nat_lit 47843718336308397412203343471717364250442253836746783, nat_lit 47843718336308397412203343471718582958314734701511648, nat_lit 47843718336309035411785613294761099213781897513533504]), (nat_lit 47843718336961739527768829226760980147383852035211295, [nat_lit 47843718336309035411785613294762351323725851674018784, nat_lit 47843718336309035411785613327403315018597205792553984, nat_lit 47843718336309035412718604136530294728503791634643968, nat_lit 47843718336309035441641320231337576753052571968472032, nat_lit 47843718336328814324362892843971157698359032968936448, nat_lit 47843718336328814324392048806756375814293613776501760, nat_lit 47843718336328814354218599779526385402109543495761951, nat_lit 47843718336961739526835838384991784632660894909726751, nat_lit 47843718336961739526835838384993003340533375774491616, nat_lit 47843718336961739526864994348798252584116702649779168, nat_lit 47843718336961739527768829226760980147383852035211295]), (nat_lit 47845226937119587581941915176054029307532173591445535, [nat_lit 47843718704630366131513118299957249082710260638023711, nat_lit 47843718704630366131513159191912060494888449360265247, nat_lit 47843718704630366131513159193007648438050296480924640, nat_lit 47843718704630366131513160313795220016399381052784671, nat_lit 47843718704630366131547385758118221607864949777892320, nat_lit 47843718704630366132608409310509249616917690360791071, nat_lit 47843718704630663878584215013067589866806041588532192, nat_lit 47843718704639894037786945468889033903032628301266975, nat_lit 47843718704935259132274320055175243062282371242917919, nat_lit 47845226937119587581941915143410630568132632956108831, nat_lit 47845226937119587581941915176054029307532173591445535]), (nat_lit 47849752739553158180724669184313684139303916573556767, [nat_lit 47845226937119587581971071107218281454171610048103392, nat_lit 47845226937119587611797622079988291041986507901501471, nat_lit 47845226937120225611379891903032026005326120439776224, nat_lit 47845226937772929726430116993262711424205148974481439, nat_lit 47845227305441556331107437800180584595764239937830943, nat_lit 47846735537930777781536193752701552779411119440659424, nat_lit 47846735537930777782469184593449498458612849633656863, nat_lit 47846735537951194723551450059489324095557182167187487, nat_lit 47846735906252746530701675516496665315428604902899743, nat_lit 47849752739553158180724628292358872727125727851315231, nat_lit 47849752739553158180724669184313684139303916573556767]), (nat_lit 47849753107875124185677678057764616729280825624887327, [nat_lit 47849752739553158180724669185409272082465763694216160, nat_lit 47849752739553158210580376120888941922489328031760415, nat_lit 47849752740206500325212871034163362304707969104740383, nat_lit 47849753107875124185677678057764616729280825624887327])]
theorem c6 : lay (nat_lit 11) T5 (nat_lit 6) T6 = true := by decide +kernel
def T7 : TR := [(nat_lit 1556721255093566475075235523985444306277342320592582864797727, [nat_lit 1556721255093566475075234402449319109000941707235434004742175, nat_lit 1556721255093566475075234402449322863850163582064153151437824, nat_lit 1556721255093566475075234402449323984637735160414269589159967, nat_lit 1556721255093566475075234402483508537007033297234588201910336, nat_lit 1556721255093566475075234402483585329221874947009848245486560, nat_lit 1556721255093566475075234403544572981352870484679039326879775, nat_lit 1556721255093566475075234403544574103234924282443510589685791, nat_lit 1556721255093566475075235523985403414322530908414394142556191, nat_lit 1556721255093566475075235523985444306277342320592582864797727]), (nat_lit 1556721255093566476077025690664565699191855126063981506068511, [nat_lit 1556721255093566475075235523985444307372930263754429985457120, nat_lit 1556721255093566475076212714254179668883328305390543548973120, nat_lit 1556721255093566475076212714254220560838137483782254091043808, nat_lit 1556721255093566475076212714254221682720191281546725353849824, nat_lit 1556721255093566475076212715349470679434220882064002795994112, nat_lit 1556721255093566475106540380206085101654343217053159934394399, nat_lit 1556721255093566475106540380240275767599366134898618554940416, nat_lit 1556721255093566476077025690664524807237045947672239825485855, nat_lit 1556721255093566476077025690664565699191855126063981506068511]), (nat_lit 1556721255094251553967733263192266740281048510834900977319967, [nat_lit 1556721255093566476077025690664565700286337345479368197014496, nat_lit 1556721255093566476077026812200687142713516084006766044512287, nat_lit 1556721255093587883790624991847497845090412845821222956564544, nat_lit 1556721255093587883790624991847538737045222024212933498635232, nat_lit 1556721255093587883790624991847539858927275821977404761441248, nat_lit 1556721255093587883790624992942788855641305422494682203585536, nat_lit 1556721255093587883821930969604265075682745683485253309594624, nat_lit 1556721255093587884792416280062781573480290063880656248636384, nat_lit 1556721255094251553967733263192266740281048510834900977319967]), (nat_lit 1556721255115488999666503923979104473883948186353046556508191, [nat_lit 1556721255094251553967733263226457406226071428680359597865984, nat_lit 1556721255094251553968711574997128538102366436836314944928768, nat_lit 1556721255094251554969524551407473676456084079119074225815583, nat_lit 1556721255115488999635197946222337243291615348687953199104031, nat_lit 1556721255115488999635197946222378135246424527079694879686687, nat_lit 1556721255115488999635197946222378136340906746495081570632672, nat_lit 1556721255115488999635199067758499578768085485022479418130463, nat_lit 1556721255115488999636176258027275833327774924465690214663136, nat_lit 1556721255115488999666503923979104473883948186353046556508191]), (nat_lit 1556721267452400967207741511700755284204577563605134510915615, [nat_lit 1556721267452400929575232617074048879414911019171677403611167, nat_lit 1556721267452400929575233989180328769131935524516858756595743, nat_lit 1556721267452400929575233989180365871064231539919271443300383, nat_lit 1556721267452400929575233989217090600270779588721387908367328, nat_lit 1556721267452400929575234026824480957241661242923050036363295, nat_lit 1556721267452400929575235193793199912943062797586172848635935, nat_lit 1556721267452400929576382442168686900178349825378065733125088, nat_lit 1556721267452400929611984484807790086918205393680614482247711, nat_lit 1556721267452400967207741511700755284204577563605134510915615]), (nat_lit 1558341150770747372659337287170608174444920339704808197849119, [nat_lit 1556721267452410920309082930899496140865947082543938194637792, nat_lit 1556721267452720633058400124193685788921317622988533250654239, nat_lit 1556721267462631441036550309607754526693174917214543177318431, nat_lit 1558341150770747371657545998955321930241600591258662941491231, nat_lit 1558341150770747371657545998955401238268776813887727477981215, nat_lit 1558341150770747371657546000050615456605935698319866018660383, nat_lit 1558341150770747371657547120491486781530405300446962514919455, nat_lit 1558341150770747371658524310760263036091202697423080782824416, nat_lit 1558341150770747372659337287170608174444920339704808197849119]), (nat_lit 1559961058806762722739855810086133829923405009847199813599263, [nat_lit 1558341150770768780372936588353581212298287237853760190415840, nat_lit 1558341150792669896217509542728420610499489740720521571467295, nat_lit 1558341163129581826157545585686368692304890423942500380049439, nat_lit 1559961046447928268239857595461404059509435697910956414730271, nat_lit 1559961046447928268239857595495593487515527287910079473386464, nat_lit 1559961046447928268239858716997488364831024899089916552544287, nat_lit 1559961046447928268271163573218093259947995557953391162294303, nat_lit 1559961046448613347132356456204274898574700851735132205219871, nat_lit 1559961058806762722739855810086133829923405009847199813599263]), (nat_lit 1605368793542813250994961770479141385524556400521783298490399, [nat_lit 1563200837802290061404476672154617343097144348972761242140703, nat_lit 1563200837802290061404478044260897232814168854317942595125279, nat_lit 1563200837802290061404478044260934334746464869720355281829919, nat_lit 1563200837802290061404478044297659063953012918522471746896864, nat_lit 1563200837802290061404479248873768376625296127387256687165471, nat_lit 1563200837802290062406269332476140032982569110157161102573599, nat_lit 1563200837824212585964441588033952469037138511172874476191775, nat_lit 1563200850161124423823985443700540332626864385834355123027999, nat_lit 1605368793542813250994961770479141385524556400521783298490399]), (nat_lit 1605368793542834659710352359877398151768908474263107193013216, [nat_lit 1605368793542813250994961770479182277479367812699972020731935, nat_lit 1605368793542813250994961770479182278574955755861819141391328, nat_lit 1605368793542813250994961770479183399362527334210903713251359, nat_lit 1605368793542813250994961770513408843685528925676472438359008, nat_lit 1605368793542813250994961771574432396076556934729213021257759, nat_lit 1605368793542813250995940082284079975561823933832427785421792, nat_lit 1605368793542813251026267748235908616117997195719784127266847, nat_lit 1605368793542813251996753058694425113915541576114155200446495, nat_lit 1605368793542834659710352359877398151768908474263107193013216]), (nat_lit 1605571274516150156560369622867548944853977207562240541065247, [nat_lit 1605368793543498329887460631222090254744702489501525170192415, nat_lit 1605368793564735775554925314252237549970110977129868574064671, nat_lit 1605368805901647705494961357210188147587846233205620737048607, nat_lit 1605419413786147477386314419629422836128405203693235662225439, nat_lit 1605470034029481703777667068779622502824999213475073691222047, nat_lit 1605571274516150156560369622867548944853977207562240541065247])]
theorem c7 : lay (nat_lit 11) T6 (nat_lit 7) T7 = true := by decide +kernel
def T8 : TR := [(nat_lit 52234897496991729925391647641046437481105535835473458118630926451680, [nat_lit 52234897496991729925391647641045065338063814979604888568920421695519, nat_lit 52234897496991729925391647641046437444343704696629393914101774680095, nat_lit 52234897496991729925391647641046437444380806628925409316514461384735, nat_lit 52234897496991729925391647641046437481105535835473458118630926451680]), (nat_lit 52234897496991729925391647677796933071805022482899263077857500332063, [nat_lit 52234897496991729925391647641046475088495892806355112320293054447647, nat_lit 52234897496991729925391647641047642057214848507756666983415866720287, nat_lit 52234897496991729925391647642194890432701835743043694775308751209440, nat_lit 52234897496991729925391647677796933071805022482899263077857500332063]), (nat_lit 52234897496991729959006185299657204563028419581329314926281116090399, [nat_lit 52234897496991729925391685273553959964770219769271433002377528999967, nat_lit 52234897496991729925424474337978674521608009006152143863363336668128, nat_lit 52234897496991729926442101942878023916802566902369633895604235010079, nat_lit 52234897496991729959006185299657204563028419581329314926281116090399]), (nat_lit 52234897911685400228168977774040076204536653366685044564993578631199, [nat_lit 52234897496992448282676428526448792919512645136284626759190057059296, nat_lit 52234897497014717358504635973921812649750923066609086562059287527455, nat_lit 52234897497727327785007274293058444017375816836991800252842796646431, nat_lit 52234897911685400228168977774040076204536653366685044564993578631199]), (nat_lit 53867238017854366319209377070143329145286542406455359132709307809823, [nat_lit 52289252176338790271461854508819877269371466131602000969651831439391, nat_lit 52343606855685850617532061376591944988124442012134294504259698294815, nat_lit 52452316214379971309672383031645265240506621239629085751231874334751, nat_lit 53867238017854366319209377070143329145286542406455359132709307809823])]
theorem c8 : lay (nat_lit 11) T7 (nat_lit 8) T8 = true := by decide +kernel
def T9 : TR := [(nat_lit 1752712316089779206343919114139453094068483406926555408191716402779738079263, [nat_lit 1752712316089779206343919114139453094068483406926555408191716402779738079263])]
theorem c9 : lay (nat_lit 11) T8 (nat_lit 9) T9 = true := by decide +kernel

theorem dead : Dead 9 T9 :=
  dead_succ (dead_succ (dead_succ (dead_succ (dead_succ (dead_succ (dead_succ (dead_leaf 2) c3) c4) c5) c6) c7) c8) c9

theorem hini : ini T9 (nat_lit 10) BD [] FF = true := by decide +kernel
theorem hbase : ∀ (u : Fin 5) (v : Fin 5), oneEach u v = BX.map fun w => w.testBit (5 * u.val + v.val) := by
  decide +kernel
theorem hBD : ∀ w ∈ BX, w ∈ BD ∧ w < 2 ^ NN := by decide +kernel
theorem hGG : 0 < GG ∧ GG < 2 ^ NN ∧ GG ≠ 2 ^ NN - 1 := by decide +kernel

theorem main :
    ¬ (PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 5 => (25957441 : ℕ).testBit (5 * u.val + v.val)) 9) := by
  rintro ⟨C, hm, hs, hr⟩
  have hg : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    have h := hm g hg
    exact ⟨by simpa using h.1, h.2⟩
  have hlt : ∀ w ∈ BX, w < 2 ^ NN := fun w hw => (hBD w hw).2
  have hrl : ∀ gs W, (∀ w ∈ W, w < 2 ^ NN) → ∀ w ∈ run (2 ^ NN - 1) gs W, w < 2 ^ NN := by
    intro gs
    induction gs with
    | nil => intro W h; exact h
    | cons g gs ih =>
      intro W h
      refine ih _ ?_
      intro w hw
      rcases List.mem_append.1 hw with q | q
      · exact h w q
      · rw [List.mem_singleton.1 q]; exact gw_lt W h g
  have hG : GG = (run (2 ^ NN - 1) C.gates BX).getD C.output 0 := by
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases ht : t < NN
    · have ht' : t < 5 * 5 := ht
      have hv : t % 5 < 5 := Nat.mod_lt _ (by norm_num)
      have hu : t / 5 < 5 := Nat.div_lt_of_lt_mul ht'
      have e := hr ⟨t / 5, hu⟩ ⟨t % 5, hv⟩
      have ev : C.eval (PEqualNP.Represents.oneEach (⟨t / 5, hu⟩ : Fin 5) (⟨t % 5, hv⟩ : Fin 5))
          = ((run (2 ^ NN - 1) C.gates BX).getD C.output 0).testBit t := by
        rw [hbase]
        have i : 5 * (t / 5) + t % 5 = t := Nat.div_add_mod t 5
        simp only [i]
        unfold PEqualNP.CircuitLowerBounds.Circuit.eval PEqualNP.CircuitLowerBounds.Circuit.wires
        rw [run_bit ht C.gates BX (fun g h => (hg g h).1), gd]
      rw [ev] at e
      rw [e]
      have i : 5 * (t / 5) + t % 5 = t := Nat.div_add_mod t 5
      simp only [i]
      rfl
    · have big : 2 ^ NN ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hGG.2.1 big),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (getD_lt _ (hrl C.gates BX hlt) _) big)]
  obtain ⟨T, hn, hT, hL⟩ := live_of_run C.gates BX hg hlt hG hGG.1 hGG.2.2
  have hL := hL.mono_le hs
  obtain ⟨l, hp, hl⟩ := List.subperm_of_subset hn (fun w hw => (hBD w (hT w hw).1).1)
  have hOk : Ok T := fun w hw => ⟨(hT w hw).2.1, hlt w (hT w hw).1⟩
  have hp' : T.Perm l.reverse := hp.symm.trans (List.reverse_perm l).symm
  have hOl : Ok l.reverse := fun w hw => hOk w (hp'.mem_iff.2 hw)
  have hm := ini_sound T9 10 BD [] FF hini l hl (by
    rw [List.append_nil, ← hp'.length_eq]; exact hL.len) (by
    intro j hj
    obtain ⟨p, q, h1, h2, rfl, gp, gq⟩ := hF j hj
    obtain ⟨w, hw, wp, wq⟩ := Live.sep p q gp gq hL
    exact ⟨w, hp.mem_iff.2 hw, U_bit (hOk w hw).2 h1 h2 wp wq⟩)
  rw [List.append_nil] at hm
  exact dead l.reverse T hOl hm hp' hL

end PEqualNP.Outside.L_meta_21235

theorem PEqualNP.Outside.L_meta_21235 :
  ¬ (PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 5 => (25957441 : ℕ).testBit (5 * u.val + v.val)) 9) :=
  PEqualNP.Outside.L_meta_21235.main
