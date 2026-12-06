import Mathlib
import PEqualNP.Defs

/-! The words of the wires are the truth tables on the 25 one-each inputs, as numbers. -/

namespace PEqualNP.Outside.L_meta_21234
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
def GG : ℕ := nat_lit 25364513
def OO : ℕ := nat_lit 33554431
def MM : ℕ := nat_lit 33554432
def R1 : ℕ := nat_lit 69617320031858204837840267450770225636078292541218070836829602348185481420266137481453898552699191362746374126519781345217325968325352919631654692039642324572985874407452132051244306923521
def R2 : ℕ := nat_lit 4149515692546197380574965220494733939690077243551978469704793508923056713319419730902753648059663591445950145566247353804539665532985234843284012335473317213692692469196492111872001
def DD : ℕ := nat_lit 69617320031858204837840267450770225636078292541218070836829602348185481420266137481453898552699191362746374126519781345217325968325352919631654692039642324572985874407452132051244306923521
def FF : ℕ := nat_lit 392088454808809461386256946120129784496098636804946904051910733252233804745132970977668934404705024479230057317414584715998597598516774913296600896630094040404407921942450736726016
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
def T3 : TR := [(nat_lit 950739201781753222237403447296, [nat_lit 950739201781753222237403447296])]
theorem c3 : lay (nat_lit 11) T2 (nat_lit 3) T3 = true := by decide +kernel
def T4 : TR := [(nat_lit 31901472062438438893790834135561960448, [nat_lit 31901472062405797897706042306839150592, nat_lit 31901472062405797897706074261394848768, nat_lit 31901472062406817928833723007462571008, nat_lit 31901472062438438893790834135561960448]), (nat_lit 41206068851010083376836360523332158497, [nat_lit 31901472062439458924918482881629682688, nat_lit 31901472063450309804775592437653438497, nat_lit 31901513894875605428198802221913111552, nat_lit 41206068851010083376836360523332158497]), (nat_lit 41291825414115523094844397124335960097, [nat_lit 41248947132300730816134356485861769216, nat_lit 41291825087289384808743262708909998113, nat_lit 41291825105278200182575912043856003105, nat_lit 41291825414115523094844397124335960097]), (nat_lit 41377581985615741267909230932904640545, [nat_lit 41291825414115523095847576175824044032, nat_lit 41291825422510303986248349093787074593, nat_lit 41377581976950160993989091504451190784, nat_lit 41377581985615741267909230932904640545]), (nat_lit 41377581985615741267909267217895654399, [nat_lit 41377581985615741267909267217895654399])]
theorem c4 : lay (nat_lit 11) T3 (nat_lit 4) T4 = true := by decide +kernel
def T5 : TR := [(nat_lit 1070435775017895101964320317986312275271646208, [nat_lit 1070435775017895101928165805216376755436126241, nat_lit 1070435775017895101928165914781107409720968191, nat_lit 1070435775017895101928166986998073674380084223, nat_lit 1070435775017895101929261503805133167410545632, nat_lit 1070435775017895101929262576022099432069661664, nat_lit 1070435775017895101963224763549931655787446303, nat_lit 1070435775017895101963225835766897920446562335, nat_lit 1070435775017895101964320317986312275271646208]), (nat_lit 1382646224282070512532525749939664567777854497, [nat_lit 1070435775017929328494373149191914085366629344, nat_lit 1070435775017929328529430891156126928568613888, nat_lit 1070435775018990352046764177200966825949528095, nat_lit 1070435775018990352047858659420381180774611968, nat_lit 1070435775019024578612969232590195834071579648, nat_lit 1070435775052943105723275966686043121737794559, nat_lit 1382646224262599400202789549569042279127024673, nat_lit 1382646224282070512532525749939664567777854497]), (nat_lit 1382646235239449455490800965814814513148461089, [nat_lit 1382646224282070541005146652500234073458868257, nat_lit 1382646224885675023226968863989525021634592801, nat_lit 1382646235239449454446289058745264382334173184, nat_lit 1382646235239449454446289058745296336889871360, nat_lit 1382646235239449454447309089872945082957593600, nat_lit 1382646235239449454478930054830056211056983040, nat_lit 1382646235239449454479950085957704957124705280, nat_lit 1382646235239449455490800965814814513148461089]), (nat_lit 1382646235530218078524239404865485965921092607, [nat_lit 1382646235239742282779453686806562486080208896, nat_lit 1382646235248535973948725006017703274778460193, nat_lit 1382646235248535973948725006017738494617584639, nat_lit 1382646235248535973949745037178038337983742944, nat_lit 1382646235248535973981366003147333482334650399, nat_lit 1382646235248535973982386034307600340352991232, nat_lit 1382646235530218078524239404865449680930078753, nat_lit 1382646235530218078524239404865485965921092607]), (nat_lit 1384084991622379874675772859421568089611860992, [nat_lit 1384084980645236992282525466504410944636944384, nat_lit 1384084980645256007040659974512585380465704960, nat_lit 1384084980645845464542829722765992891157282816, nat_lit 1384084980645864479300964230774167326986043392, nat_lit 1384084991622087048431632046576861958117524479, nat_lit 1384084991622095921985833644182672435039962080, nat_lit 1384084991622371002166083169962797219635527711, nat_lit 1384084991622379874675772859421568089611860992]), (nat_lit 1385523737650950209108631025513583592221967359, [nat_lit 1385523737027874586084451710089921798225264673, nat_lit 1385523737027874586084451711093100849713348608, nat_lit 1385523737027874613667303210417268028612804641, nat_lit 1385523737047345698414187910460544086876094497, nat_lit 1385523737047345698414187911463723138364178432, nat_lit 1385523737047345726886808814024292644046242815, nat_lit 1385523737650950208218861622277181265439359009, nat_lit 1385523737650950209108631025513583592221967359]), (nat_lit 1388401249793149799548962934590992785824808993, [nat_lit 1385523748004724640327949925539599213697957921, nat_lit 1385523748004724640361611028806579560860646400, nat_lit 1385523748013811159830385948866613098353525759, nat_lit 1385523748013811159831405980026912941719684064, nat_lit 1385523748013811159863026945996208086070591519, nat_lit 1385523748295493264405900347714359504505144319, nat_lit 1388401249793149771076342032104768958985371648, nat_lit 1388401249793149799548962934590992785824808993]), (nat_lit 1388401260769999744461859345040240040275377152, [nat_lit 1388401249793149799548962934591029070815822847, nat_lit 1388401250416225394100521346450906022651363361, nat_lit 1388401250416225394100521346450942307642377215, nat_lit 1388401260769999744425704832270304520439857185, nat_lit 1388401260769999744425704941835035174724699135, nat_lit 1388401260769999744426800530859060932414276576, nat_lit 1388401260769999744460763790603859420791177247, nat_lit 1388401260769999744461859345040240040275377152]), (nat_lit 1388401261060768368503655289032708917586559007, [nat_lit 1388401261060768368503655254445064811247043583, nat_lit 1388401261060768368503655289032708917586559007])]
theorem c5 : lay (nat_lit 11) T4 (nat_lit 5) T5 = true := by decide +kernel
def T6 : TR := [(nat_lit 46393908712076141687489581182108803511282540692405248, [nat_lit 35917864423205259980781710911671676634135389246850047, nat_lit 35917864423205259980781712072240463464178365098885151, nat_lit 35917864423205259980781748049871747237976677174738975, nat_lit 35917864423205259980818472779078295286778793639805920, nat_lit 35917864423205259981958090668683473518724329821437983, nat_lit 35917864423206408433770069078985865523435471464563680, nat_lit 35917864423242010476409172265725721091738020213686303, nat_lit 35917864424381275840860474241401099277418548319748127, nat_lit 46393908712076141687489581181088772383601840068984832, nat_lit 46393908712076141687489581181088772383633794624683008, nat_lit 46393908712076141687489581182108803511282540692405248]), (nat_lit 46393908712076142642872203151497054955726953796076543, [nat_lit 46393908712076141687489581213729768468393668791794688, nat_lit 46393908712076141687489581214749799596042414859516928, nat_lit 46393908712076141687489582225600679453151970883272737, nat_lit 46393908712076141688451729031173905568890203107459072, nat_lit 46393908712076141717345288117664030170162717830152225, nat_lit 46393908712076141717345288117664030170197937669276671, nat_lit 46393908712076141717345288118684061330497781035434976, nat_lit 46393908712076141717345288150305027299792925386342431, nat_lit 46393908712076141717345288151325058460059783404683264, nat_lit 46393908712076142642872203151497054955690668805062689, nat_lit 46393908712076142642872203151497054955726953796076543]), (nat_lit 46393908712729483831977783063579447682011566459322399, [nat_lit 46393908712076779717860549826987650120044713499131904, nat_lit 46393908712076779746783264909924021127148874603921408, nat_lit 46393908712096558629533994497213731205834535640989696, nat_lit 46393908712096558659360544426491863806910701780303872, nat_lit 46393908712097196658942815293027475756989046032662528, nat_lit 46393908712097196688798521185090826473999792979542016, nat_lit 46393908712097197614325436218923851259560763662040064, nat_lit 46393908712729483831977783030938450552381358903132193, nat_lit 46393908712729483831977783030938450552416578742256639, nat_lit 46393908712729483831977783031958481712716422108414944, nat_lit 46393908712729483831977783063579447682011566459322399]), (nat_lit 46393909080398110436655103837857541246204011622695935, [nat_lit 46393908712729483831977783064599478842278424477663232, nat_lit 46393908712729483832006939027384696958213005285228544, nat_lit 46393908712729483832910773873726458552185010319753216, nat_lit 46393908712729483832939929836511676668119591127318528, nat_lit 46393908712729484787360405001346734201994917969921023, nat_lit 46393908732983090311112040376278507186687183140421665, nat_lit 46393908732983090311112040376278507186723468131435519, nat_lit 46393908732983090312074187181851733302458435072195584, nat_lit 46393908732983090340967747312853766050772791232300031, nat_lit 46393909080398110436655103837857431681473357337853985, nat_lit 46393909080398110436655103837857541246204011622695935]), (nat_lit 46393909080398110437784580522660859055292435973307392, [nat_lit 46393909080398110436655103837858613463170276281811967, nat_lit 46393909080398110436655103838953130270229769312273376, nat_lit 46393909080398110436655103838954202487196033971389408, nat_lit 46393909080398110436655103872916390015028257689174047, nat_lit 46393909080398110436655103872917462231994522348290079, nat_lit 46393909080398110436655103874011944451408877173373952, nat_lit 46393909080398110436689330404064775657010687268357088, nat_lit 46393909080398110436689330439122517621223530470341632, nat_lit 46393909080398110437750353956455803666063427851255839, nat_lit 46393909080398110437750353957550285885477782676339712, nat_lit 46393909080398110437784580522660859055292435973307392]), (nat_lit 46393909080703003437450491267326852500658148721296352, [nat_lit 46393909080398110471703107632967593151139723639522303, nat_lit 46393909080398408183726159694071885880164622280981504, nat_lit 46393909080398408184821409777610227314233527783947264, nat_lit 46393909080398408218774163454123123603921226436707296, nat_lit 46393909080407638342928890115930070171592720616815616, nat_lit 46393909080407638342963116681040643341407373913783296, nat_lit 46393909080407638377976893909944567640147813149442079, nat_lit 46393909080407936089999945935990011600348465724423168, nat_lit 46393909080703003437416264701120690306817737734751231, nat_lit 46393909080703003437416264701121797111428108733382687, nat_lit 46393909080703003437450491267326852500658148721296352]), (nat_lit 46442185365302337722510789975618452231780840608136192, [nat_lit 46393909080703003438511514819717880509710889304195103, nat_lit 46393909090154686461012251462279383402809511867581439, nat_lit 46393909090154686461012251462279417990453618207096863, nat_lit 46442185365281920780466378748517308626140117287830527, nat_lit 46442185365281920780495534712322557902374541461554144, nat_lit 46442185365281920781399369590285285465641690846986271, nat_lit 46442185365281920781428524509578626594836508074605568, nat_lit 46442185365282558809904355508136302453529051853226976, nat_lit 46442185365282558810837345305392371145991018466278400, nat_lit 46442185365302337722481635056325111102586023380516895, nat_lit 46442185365302337722510789975618452231780840608136192]), (nat_lit 46490462018487700828825796197329094626481895251117055, [nat_lit 46442185365302975751919610771432196782935350999809024, nat_lit 46442185733603889529631900360774060854461503742411775, nat_lit 46442185733603889564679904155884147347041322098753567, nat_lit 46442185733604187276702956181929591307243006539596768, nat_lit 46442185733613417435905686637751035343469593252331551, nat_lit 46490462018487699873443174226920735999818074303758369, nat_lit 46490462018487699873443174260581839266798421466446848, nat_lit 46490462018487699903298881163496069840953944276206591, nat_lit 46490462018487699903298881164516101001253787642364896, nat_lit 46490462018487699903298881196137066970548931993272351, nat_lit 46490462018487700828825796197329094626481895251117055]), (nat_lit 46490462396566244646965803616157831417471557661884447, [nat_lit 46490462019141042017931376076770490223172585349186559, nat_lit 46490462019141042017931376077790521383472428715344864, nat_lit 46490462019141042017931376109411487352767573066252319, nat_lit 46490462019141042973313998047178773872749858351218719, nat_lit 46490462039394648497065633422110546857478409586476031, nat_lit 46490462039394648526921340358685805721527731613597727, nat_lit 46490462386809668622608655991737062630754858548855807, nat_lit 46490462386809668622642882557943224824595269535400928, nat_lit 46490462386809668623703906110334252833648010118299679, nat_lit 46490462387114561623369816855000246279012691000426527, nat_lit 46490462396566244646965803616157831417471557661884447]), (nat_lit 46587015693221224064349695522867642987908034805628959, [nat_lit 46587015324899258059396685488846739552404783916646433, nat_lit 46587015324899258059396685488846849117135438201488383, nat_lit 46587015324899258059396685489942438141161195891065824, nat_lit 46587015324899258059396685523905697885959684267966495, nat_lit 46587015324899258059396685525001252322340303752166400, nat_lit 46587015324899259014779307459255098179068604864005119, nat_lit 46587015324899259014779307459255132766712711203520543, nat_lit 46587015345806206683019144684036550410065119199364095, nat_lit 46587015345806206683019144684036584997709225538879519, nat_lit 46587015693221224064349694362298856157865058953593855, nat_lit 46587015693221224064349695522867642987908034805628959]), (nat_lit 46587015702977800088706841986719624944581758066622495, [nat_lit 46587015693221224064386456229705474810508463346549728, nat_lit 46587015693221224065526074119310653042453999528181791, nat_lit 46587015702977800088706841986719624944581758066622495])]
theorem c6 : lay (nat_lit 11) T5 (nat_lit 6) T6 = true := by decide +kernel
def T7 : TR := [(nat_lit 1556721255093566475075234402449322898909011270024488648997888, [nat_lit 1205203539373660118067461225629345279946084797276960076070943, nat_lit 1556721255093566475075234402449322862754498500088968813477921, nat_lit 1556721255093566475075234402449322862754608064819623098319871, nat_lit 1556721255093566475075234402449322862755680281785887757435903, nat_lit 1556721255093566475075234402449322863850197088845380787897312, nat_lit 1556721255093566475075234402449322863851269305811645447013344, nat_lit 1556721255093566475075234402449322897813456833643869164797983, nat_lit 1556721255093566475075234402449322897814529050610133823914015, nat_lit 1556721255093566475075234402449322898909011270024488648997888]), (nat_lit 1556721255093566475076212749302224355947117171751701448754144, [nat_lit 1556721255093566475075234402483549428961842475626298743981024, nat_lit 1556721255093566475075234402483549464019584439839141945965568, nat_lit 1556721255093566475075234403544572981352870484679039326879775, nat_lit 1556721255093566475075234403544572982447352704093394151963648, nat_lit 1556721255093566475075234403578799547557925873908047448931328, nat_lit 1556721255093566475075234437497326657864659969755335115146239, nat_lit 1556721255093566475076212714254220595895879447995097293028352, nat_lit 1556721255093566475076212715349470679434220882064002795994112, nat_lit 1556721255093566475076212749302224355947117171751701448754144]), (nat_lit 1556721255093566507132555625337093628712168494073484849185791, [nat_lit 1556721255093566475106540380206049202488792965083965257972736, nat_lit 1556721255093566475106540380240275767599366134898618554940416, nat_lit 1556721255093566475106540415254052996503290433639057790599199, nat_lit 1556721255093566475107518692010946899475661143054573902003200, nat_lit 1556721255093566476077025690664565699190748321453610507437055, nat_lit 1556721255093566476077025690664565699191855126063981506068511, nat_lit 1556721255093566476077025690698792265396910515294021493982176, nat_lit 1556721255093566476077025691759815817787938524346762076880927, nat_lit 1556721255093566507132555625337093628712168494073484849185791]), (nat_lit 1556721255094251553967733263226457406226071428680359597865984, [nat_lit 1556721255093566507132555625337093628712203081717591188701215, nat_lit 1556721255093587883790624991847538772102963988425776700619776, nat_lit 1556721255093587883790624992942788855641305422494682203585536, nat_lit 1556721255093587883790625026895542532154201712182380856345568, nat_lit 1556721255093587883821930969604265075682745683485253309594624, nat_lit 1556721255093587884792416280062781573480290063880656248636384, nat_lit 1556721255093587915847946214735309503001710236500530590385120, nat_lit 1556721255094251553967733263192230841115498258865706300898304, nat_lit 1556721255094251553967733263226457406226071428680359597865984]), (nat_lit 1556721255115488999635197947317628253842507925362475450499103, [nat_lit 1556721255094251553967733298240234635129995727420798833524767, nat_lit 1556721255094251553968711574997128538102366436836314944928768, nat_lit 1556721255094251554969524551407473676456084079119074225815583, nat_lit 1556721255094251586025054486080001605977504251738948567564319, nat_lit 1556721255094272962683123852590446714309450977266994352520192, nat_lit 1556721255115488999635197946222378135245317722469323881055231, nat_lit 1556721255115488999635197946222378135246424527079694879686687, nat_lit 1556721255115488999635197946256604701451479916309734867600352, nat_lit 1556721255115488999635197947317628253842507925362475450499103]), (nat_lit 1556721267452400929575233989180328732864160936077983515411455, [nat_lit 1556721255115488999636176258027275833327774924465690214663136, nat_lit 1556721255115488999666503923979104473883948186353046556508191, nat_lit 1556721255115489031692519169110148901202912739367291971436575, nat_lit 1556721255795087260994067803187091582458389326576312804967423, nat_lit 1556721255795087260994067803187091582458423914220419144482847, nat_lit 1556721255795087260995046114991989280540846528572679138575328, nat_lit 1556721255795087261025373780943817921097019790460035480420383, nat_lit 1556721255795087261995859091402334418894564170854406553600031, nat_lit 1556721267452400929575233989180328732864160936077983515411455]), (nat_lit 1556721267452720633058400124193685788921317622988533250654239, [nat_lit 1556721267452400929575233989180329893432947766120959367446559, nat_lit 1556721267452400929575233989180365871064231539919271443300383, nat_lit 1556721267452400929575233989217090600270779588721387908367328, nat_lit 1556721267452400929575233990356708489875957820666924089999391, nat_lit 1556721267452400929576382442168686900178349825378065733125088, nat_lit 1556721267452400929611984484807790086918205393680614482247711, nat_lit 1556721267452400930751249849259092062593583579361142588309535, nat_lit 1556721267452410920309082930899496140865947082543938194637792, nat_lit 1556721267452720633058400124193685788921317622988533250654239]), (nat_lit 1558341163129581826157545585686368692304890423942500380049439, [nat_lit 1556721267462631441036550309607754526693174917214543177318431, nat_lit 1556721267779777296337356242857954135391500374913953359200287, nat_lit 1558341150770747371657545998955365338008745495426714449216511, nat_lit 1558341150770747371657546034003369133118831988006532805558303, nat_lit 1558341150770747371658524310760263036091202697423080782824416, nat_lit 1558341150770747371688851976712091676647375959310437124669471, nat_lit 1558341150770768780372936588353581212298287237853760190415840, nat_lit 1558341150771432450550044859698273315274081253092178167595039, nat_lit 1558341163129581826157545585686368692304890423942500380049439]), (nat_lit 1563200837802290061404478044260897196546394265879067353940991, [nat_lit 1559961046447928268239857595461366921309365094069668486841343, nat_lit 1559961046447928268239857595495593487515527287910079473386464, nat_lit 1559961046447928268239857596556617039906555296962820056285215, nat_lit 1559961046447928269241648883676609757745539938347762235473951, nat_lit 1559961046447928300297178818349137687265852153434729105850399, nat_lit 1559961046469850792799821139234422193800109339363475609092127, nat_lit 1559961047149449054158690996199135641012072985937557061632031, nat_lit 1559961058806762722739855810086133829923405009847199813599263, nat_lit 1563200837802290061404478044260897196546394265879067353940991]), (nat_lit 1563200850161124423823985443700540332626864385834355123027999, [nat_lit 1563200837802290061404478044260898357115181095922043205976095, nat_lit 1563200837802290061404478044297659063953012918522471746896864, nat_lit 1563200837802290061404478045437276953558191150468007928528927, nat_lit 1563200837802290093461799267148667962502881325244127972950047, nat_lit 1563200838503810847323311444998665916249102157746955928731679, nat_lit 1563200850161124423823985443700540332626864385834355123027999])]
theorem c7 : lay (nat_lit 11) T6 (nat_lit 7) T7 = true := by decide +kernel
def T8 : TR := [(nat_lit 52234897496991729925391647641046437481105535835473458118630926451680, [nat_lit 52234897496991729925391647641046437444343668428854805475226533495807, nat_lit 52234897496991729925391647641046437444344828997641635518202385530911, nat_lit 52234897496991729925391647641046437444380806628925409316514461384735, nat_lit 52234897496991729925391647641046437481105535835473458118630926451680]), (nat_lit 52234897496991729925391648817062297523106998158277448758385606393887, [nat_lit 52234897496991729925391647641046438620723425440651690064167108083743, nat_lit 52234897496991729925391647642194890432701835743043694775308751209440, nat_lit 52234897496991729925391647677796933071805022482899263077857500332063, nat_lit 52234897496991729925391648817062297523106998158277448758385606393887]), (nat_lit 52234897496991731001056852716590985242255705306931150375033839288351, [nat_lit 52234897496991729925424474337978674521608009006152143863363336668128, nat_lit 52234897496991729926442101942878023916802566902369633895604235010079, nat_lit 52234897496991729959006185299657204563028419581329314926281116090399, nat_lit 52234897496991731001056852716590985242255705306931150375033839288351]), (nat_lit 52234897520530861433091700505430647781372417488130680825007617081375, [nat_lit 52234897496992448282676428526448792919512645136284626759190057059296, nat_lit 52234897497014717358504635973921812649750923066609086562059287527455, nat_lit 52234897497727327785007274293058444017375816836991800252842796646431, nat_lit 52234897520530861433091700505430647781372417488130680825007617081375]), (nat_lit 52452316214379971309672383031645265240506621239629085751231874334751, [nat_lit 52234897911685400228168977774040076204536653366685044564993578631199, nat_lit 52289252176338790271461854508819877269371466131602000969651831439391, nat_lit 52343606855685850617532061376591944988124442012134294504259698294815, nat_lit 52452316214379971309672383031645265240506621239629085751231874334751])]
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
    ¬ (PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 5 => (25364513 : ℕ).testBit (5 * u.val + v.val)) 9) := by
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

end PEqualNP.Outside.L_meta_21234

theorem PEqualNP.Outside.L_meta_21234 :
  ¬ (PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 5 => (25364513 : ℕ).testBit (5 * u.val + v.val)) 9) :=
  PEqualNP.Outside.L_meta_21234.main
