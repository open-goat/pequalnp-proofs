import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31262

def NN : List (List ℕ) := [[1, 3], [2, 7], [0, 23], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 2], [0, 24], [1, 25], [0, 26], [1, 27], [0, 28], [1, 29], [0, 30], [1, 31], [0, 32], [1, 33], [0, 34], [0, 1]]

def needy : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]

inductive Nd where
  | l : ℕ → ℕ → Nd
  | n : ℕ → ℕ → Nd → Nd → Nd
  | r : Nd

def NNL : List (ℕ × List ℕ) := [(0, [1, 3]), (1, [2, 7]), (2, [0, 23]), (3, [1, 4]), (4, [2, 5]), (5, [1, 6]), (6, [1, 2]), (7, [2, 8]), (8, [0, 9]), (9, [2, 10]), (10, [0, 11]), (11, [2, 12]), (12, [0, 13]), (13, [2, 14]), (14, [0, 15]), (15, [2, 16]), (16, [0, 17]), (17, [2, 18]), (18, [0, 19]), (19, [2, 20]), (20, [0, 21]), (21, [2, 22]), (22, [0, 2]), (23, [0, 24]), (24, [1, 25]), (25, [0, 26]), (26, [1, 27]), (27, [0, 28]), (28, [1, 29]), (29, [0, 30]), (30, [1, 31]), (31, [0, 32]), (32, [1, 33]), (33, [0, 34]), (34, [0, 1])]

def D0 : List ℕ := [34359738356, 34359738233, 34351349754, 34359738341, 34359738315, 34359738269, 34359738297, 34359737979, 34359737598, 34359736827, 34359735294, 34359732219, 34359726078, 34359713787, 34359689214, 34359640059, 34359541758, 34359345147, 34358951934, 34358165499, 34356592638, 34353446907, 34355544058, 34334572542, 34309406717, 34259075070, 34158411773, 33957085182, 33554431997, 32749125630, 31138512893, 27917287422, 21474836477, 8589934590, 17179869180]

def F : ℕ := 34359738367

theorem NNL_mem : ∀ v, v < 35 → (v, NN.getD v []) ∈ NNL := by decide +kernel

def relOK (dom : List ℕ) (S : ℕ) : Bool :=
  NNL.all (fun c => !S.testBit c.1 || c.2.any (fun w => S.testBit w) ||
    (needy.contains c.1 && (dom.getD c.1 0 &&& S) == dom.getD c.1 0))

def leafOK (dom : List ℕ) (P Q : ℕ) : Bool :=
  relOK dom P && relOK dom Q && P.testBit 25 && Q.testBit 33 && (P &&& Q) == 0

def upd (dom : List ℕ) (v ws : ℕ) : List ℕ :=
  dom.set v (dom.getD v 0 &&& ws)

def updc (dom : List ℕ) (v ws : ℕ) : List ℕ :=
  dom.set v (dom.getD v 0 ^^^ (dom.getD v 0 &&& ws))

theorem upd_len (dom : List ℕ) (v ws : ℕ) : (upd dom v ws).length = dom.length := by
  simp [upd]

theorem upd_self (dom : List ℕ) (v ws : ℕ) (h : v < dom.length) :
    (upd dom v ws).getD v 0 = dom.getD v 0 &&& ws := by
  simp [upd, List.getD_eq_getElem?_getD, List.getElem?_set, h]

theorem upd_ne (dom : List ℕ) (v ws u : ℕ) (h : u ≠ v) :
    (upd dom v ws).getD u 0 = dom.getD u 0 := by
  simp [upd, List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm h]

theorem updc_len (dom : List ℕ) (v ws : ℕ) : (updc dom v ws).length = dom.length := by
  simp [updc]

theorem updc_self (dom : List ℕ) (v ws : ℕ) (h : v < dom.length) :
    (updc dom v ws).getD v 0 = dom.getD v 0 ^^^ (dom.getD v 0 &&& ws) := by
  simp [updc, List.getD_eq_getElem?_getD, List.getElem?_set, h]

theorem updc_ne (dom : List ℕ) (v ws u : ℕ) (h : u ≠ v) :
    (updc dom v ws).getD u 0 = dom.getD u 0 := by
  simp [updc, List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm h]

def sub (dom G : List ℕ) : Bool :=
  needy.all (fun v => (dom.getD v 0 &&& G.getD v 0) == dom.getD v 0)

def chk (refs : List (List ℕ)) : List ℕ → Nd → Bool
  | dom, Nd.l P Q => leafOK dom P Q
  | dom, Nd.n v A t1 t2 => needy.contains v && chk refs (upd dom v A) t1 && chk refs (updc dom v A) t2
  | dom, Nd.r => refs.any (fun G => sub dom G)

def Works (a : ℕ → ℕ) (S : ℕ) : Prop :=
  ∀ v, v < 35 → S.testBit v = true →
    (∃ w ∈ NN.getD v [], S.testBit w = true) ∨ (v ∈ needy ∧ S.testBit (a v) = true)

theorem land_sub {d s x : ℕ} (h : ((d &&& s) == d) = true) (hx : d.testBit x = true) :
    s.testBit x = true := by
  have h' : d &&& s = d := by simpa using h
  rw [← h', Nat.testBit_land] at hx
  simp only [Bool.and_eq_true] at hx
  exact hx.2

theorem xor_in {d A x : ℕ} (hx : d.testBit x = true) (hA : A.testBit x = false) :
    (d ^^^ (d &&& A)).testBit x = true := by
  simp [Nat.testBit_xor, Nat.testBit_land, hx, hA]

theorem land_in {d A x : ℕ} (hx : d.testBit x = true) (hA : A.testBit x = true) :
    (d &&& A).testBit x = true := by
  simp [Nat.testBit_land, hx, hA]

theorem relOK_works (dom : List ℕ) (a : ℕ → ℕ) (ha : ∀ v ∈ needy, (dom.getD v 0).testBit (a v) = true)
    (S : ℕ) (h : relOK dom S = true) : Works a S := by
  intro v hv hS
  have := List.all_eq_true.mp h (v, NN.getD v []) (NNL_mem v hv)
  simp only [hS, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true,
    Bool.and_eq_true, List.contains_iff_mem] at this
  rcases this with ⟨w, hw, hwS⟩ | ⟨hnv, hsub⟩
  · exact Or.inl ⟨w, hw, hwS⟩
  · exact Or.inr ⟨hnv, land_sub hsub (ha v hnv)⟩

theorem needy_lt0 : ∀ v ∈ needy, v < 35 := by decide

def Good (dom : List ℕ) : Prop :=
  ∀ a : ℕ → ℕ, (∀ v ∈ needy, (dom.getD v 0).testBit (a v) = true) →
    ∃ P Q : ℕ, Works a P ∧ Works a Q ∧
      P.testBit 25 = true ∧ Q.testBit 33 = true ∧ (P &&& Q) = 0

theorem sub_sound {dom G : List ℕ} {a : ℕ → ℕ} (h : sub dom G = true)
    (ha : ∀ v ∈ needy, (dom.getD v 0).testBit (a v) = true) :
    ∀ v ∈ needy, (G.getD v 0).testBit (a v) = true := by
  intro v hv
  exact land_sub (List.all_eq_true.mp h v hv) (ha v hv)

theorem refs_nil : ∀ D ∈ ([] : List (List ℕ)), Good D := by simp

theorem refs_cons {D : List ℕ} {l : List (List ℕ)} (h : Good D) (hl : ∀ E ∈ l, Good E) :
    ∀ E ∈ D :: l, Good E := by
  intro E hE
  rcases List.mem_cons.mp hE with e | hE
  · rw [e]
    exact h
  · exact hl E hE

theorem chk_sound (a : ℕ → ℕ) (refs : List (List ℕ)) (hr : ∀ D ∈ refs, Good D) :
    ∀ (t : Nd) (dom : List ℕ),
    chk refs dom t = true → dom.length = 35 → (∀ v ∈ needy, (dom.getD v 0).testBit (a v) = true) →
    ∃ P Q : ℕ, Works a P ∧ Works a Q ∧
      P.testBit 25 = true ∧ Q.testBit 33 = true ∧ (P &&& Q) = 0
  | Nd.r, dom, h, _, ha => by
    simp only [chk, List.any_eq_true] at h
    obtain ⟨G, hG, hs⟩ := h
    exact hr G hG a (sub_sound hs ha)
  | Nd.l P Q, dom, h, _, ha => by
    simp only [chk, leafOK, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact ⟨P, Q, relOK_works dom a ha P h1, relOK_works dom a ha Q h2, h3, h4, by simpa using h5⟩
  | Nd.n v A t1 t2, dom, h, hlen, ha => by
    simp only [chk, Bool.and_eq_true, List.contains_iff_mem] at h
    obtain ⟨⟨hn, h1⟩, h2⟩ := h
    have hvn : v < dom.length := by rw [hlen]; exact needy_lt0 v hn
    have hav := ha v hn
    cases hA : A.testBit (a v) with
    | true =>
      apply chk_sound a refs hr t1 (upd dom v A) h1 (by rw [upd_len, hlen])
      intro u hu
      by_cases e : u = v
      · rw [e, upd_self dom v A hvn]
        exact land_in hav hA
      · rw [upd_ne dom v A u e]
        exact ha u hu
    | false =>
      apply chk_sound a refs hr t2 (updc dom v A) h2 (by rw [updc_len, hlen])
      intro u hu
      by_cases e : u = v
      · rw [e, updc_self dom v A hvn]
        exact xor_in hav hA
      · rw [updc_ne dom v A u e]
        exact ha u hu

theorem needy_card : ∀ v ∈ needy, ((NN.getD v []).toFinset).card ≤ 2 := by decide

theorem D0spec : ∀ v, v < 35 → ∀ w, w < 35 →
    (D0.getD v 0).testBit w = (decide (w ≠ v) && !((NN.getD v []).contains w)) := by decide +kernel


set_option maxRecDepth 100000 in
def t_root : Nd :=
  (.n 0 33554432 (.l 33554433 34326183934) (.n 0 384 (.l 125829182 34225553281) (.n 0 1024 (.l 125829182
 34225651585) (.n 0 512 (.l 125829182 34225553281) (.n 0 4096 (.l 125829182 34225651585) (.n 0 2048 (.l
 125829182 34225651585) (.n 0 16384 (.l 125829182 34226044801) (.n 0 8192 (.l 125829182 34225651585) (.n 0
 65536 (.l 125829182 34226044801) (.n 0 32768 (.l 125829182 34226044801) (.n 0 262144 (.l 125829182
 34227617665) (.n 0 131072 (.l 125829182 34226044801) (.n 0 1048576 (.l 125829182 34227617665) (.n 0 524288 (.l
 125829182 34227617665) (.n 0 6291456 (.l 125845406 34233892865) (.n 0 201326592 (.l 1040187393 30090002366)
 (.n 0 805306368 (.l 125829182 34225553281) (.n 0 3221225472 (.l 125829182 34225553281) (.n 3 16384 (.l
 6970934198 26307197961) (.n 3 65536 (.l 6970937270 26307194889) (.n 3 32768 (.l 6970934198 26307196937) (.n 3
 262144 (.l 6970937270 26308767753) (.n 3 131072 (.l 6970937270 26307194889) (.n 3 1048576 (.l 6970949558
 26315046921) (.n 3 524288 (.l 6970937270 26308763657) (.n 3 4194304 (.l 6970949558 26315046921) (.n 3 2097152
 (.l 6970949558 26315046921) (.n 3 256 (.l 6970933302 26306707337) (.n 3 128 (.l 6970933302 26306707337) (.n 3
 1024 (.l 6970934198 26306804745) (.n 3 512 (.l 6970933302 26306707337) (.n 3 4096 (.l 6970934198 26306804745)
 (.n 3 2048 (.l 6970934198 26306804745) (.n 3 8192 (.l 6970934198 26306804745) (.n 4 234881033 (.l 1040220057
 30089936934) (.n 4 536870912 (.l 125845414 34225537049) (.n 4 268435456 (.l 125845414 34225537049) (.n 4
 2147483648 (.l 125845414 34091319321) (.n 4 1073741824 (.l 125845414 34091319321) (.n 5 234881049 (.l
 1040220089 30089936902) (.n 5 16384 (.l 528483206 33824963641) (.n 5 65536 (.l 528486278 33824960569) (.n 5
 32768 (.l 528482310 33824964537) (.n 5 262144 (.l 528486278 33824960569) (.n 5 131072 (.l 528482310
 33824964537) (.n 5 1048576 (.l 528498566 33824948281) (.n 5 524288 (.l 528482310 33824964537) (.n 5 4194304
 (.l 528498566 33831239737) (.n 5 2097152 (.l 528482310 33831255993) (.n 5 2147483648 (.l 125829126
 34093399993) (.n 5 1073741824 (.l 125829126 34093399993) (.n 5 256 (.l 528482438 33824964409) (.n 5 128 (.l
 528482310 33824964537) (.n 5 1024 (.l 528482438 33824964409) (.n 5 512 (.l 528482310 33824964537) (.n 5 4096
 (.l 528483206 33824963641) (.n 5 2048 (.l 528482310 33824964537) (.n 5 8192 (.l 528482310 33824964537) (.n 22
 2118123394 (.l 2122317698 12893290525) (.n 0 4 (.l 1040187397 33319550970) (.n 22 16777312 (.l 4269801501
 30089936866) (.n 0 64 (.l 1040187461 33319550906) (.n 22 8388608 (.l 4261412989 30098325378) (.n 0 8388608 (.l
 1065353285 33294385082) (.n 0 16777216 (.l 1065353285 33294385082) (.n 22 2147483648 (.l 1065353341
 33294385026) (.n 22 8 (.l 536870794 33822867573) (.n 3 25165892 (.l 4286578765 30073159602) (.n 5 30064771072
 (.l 528498566 30073143353) (.n 0 30064771072 (.l 2147483646 30064771073) (.n 3 30064771072 (.l 2139095174
 30073159433) (.n 5 4 (.l 4261412909 30098325458) (.n 2 33287037002 (.l 1065353265 33294384974) (.n 2 2097152
 (.l 4286578745 30073159430) (.n 2 1048576 (.l 4286578745 30073159430) (.n 2 4194304 (.l 4286578745
 30073159430) (.n 2 4096 (.l 4286578745 30073159430) (.n 2 16 (.l 4286578729 30073159446) (.n 4 16777216 (.l
 4269801581 30089936786) (.n 4 8388608 (.l 19310579622 12901670937) (.l 4286578733
 30073159634)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c_root : chk [] D0 t_root = true := by decide +kernel

theorem g_root : Good D0 := fun a ha => chk_sound a [] refs_nil t_root D0 c_root (by decide) ha

theorem main (M : List (List ℕ)) (hl : M.length = 35)
    (hM : ∀ v : ℕ, v < 35 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 35 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ p q : ℕ → ℕ, p 0 = 25 ∧ q 0 = 33 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  classical
  have needy_lt : ∀ v ∈ needy, v < 35 := by decide
  have hex : ∀ v ∈ needy, ∃ w ∈ M.getD v [], w ∉ NN.getD v [] := by
    intro v hv
    by_contra hc
    push_neg at hc
    have hsub : (M.getD v []).toFinset ⊆ (NN.getD v []).toFinset := by
      intro w hw
      simp only [List.mem_toFinset] at hw ⊢
      exact hc w hw
    have := Finset.card_le_card hsub
    have h3 := (hM v (needy_lt v hv)).2.2
    have h2 := needy_card v hv
    omega
  let a : ℕ → ℕ := fun v => if h : ∃ w ∈ M.getD v [], w ∉ NN.getD v [] then h.choose else 0
  have ha_mem : ∀ v ∈ needy, a v ∈ M.getD v [] ∧ a v ∉ NN.getD v [] := by
    intro v hv
    have h := hex v hv
    simp only [a, dif_pos h]
    exact h.choose_spec
  have ha : ∀ v ∈ needy, (D0.getD v 0).testBit (a v) = true := by
    intro v hv
    obtain ⟨h1, h2⟩ := ha_mem v hv
    obtain ⟨hlt, hne⟩ := (hM v (needy_lt v hv)).2.1 _ h1
    show (D0.getD v 0).testBit (a v) = true
    rw [D0spec v (needy_lt v hv) (a v) hlt]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    refine ⟨hne, ?_⟩
    cases hc : (NN.getD v []).contains (a v) with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp hc) h2
  obtain ⟨P, Q, hP, hQ, h3, h7, hdisj⟩ := g_root a ha
  have succ : ∀ S : ℕ, Works a S → ∀ v, v < 35 → S.testBit v = true →
      ∃ w ∈ M.getD v [], S.testBit w = true := by
    intro S hS v hv hvS
    rcases hS v hv hvS with ⟨w, hw, hwS⟩ | ⟨hn, haS⟩
    · exact ⟨w, (hM v hv).1 w hw, hwS⟩
    · exact ⟨a v, (ha_mem v hn).1, haS⟩
  let sP : ℕ → ℕ := fun v => if h : ∃ w ∈ M.getD v [], P.testBit w = true then h.choose else 0
  let sQ : ℕ → ℕ := fun v => if h : ∃ w ∈ M.getD v [], Q.testBit w = true then h.choose else 0
  let p : ℕ → ℕ := fun m => Nat.rec 25 (fun _ x => sP x) m
  let q : ℕ → ℕ := fun m => Nat.rec 33 (fun _ x => sQ x) m
  have hpP : ∀ m, p m < 35 ∧ P.testBit (p m) = true := by
    intro m
    induction m with
    | zero => exact ⟨(by decide : 25 < 35), h3⟩
    | succ m ih =>
      have h := succ P hP (p m) ih.1 ih.2
      show sP (p m) < 35 ∧ P.testBit (sP (p m)) = true
      simp only [sP, dif_pos h]
      exact ⟨((hM (p m) ih.1).2.1 _ h.choose_spec.1).1, h.choose_spec.2⟩
  have hqQ : ∀ m, q m < 35 ∧ Q.testBit (q m) = true := by
    intro m
    induction m with
    | zero => exact ⟨(by decide : 33 < 35), h7⟩
    | succ m ih =>
      have h := succ Q hQ (q m) ih.1 ih.2
      show sQ (q m) < 35 ∧ Q.testBit (sQ (q m)) = true
      simp only [sQ, dif_pos h]
      exact ⟨((hM (q m) ih.1).2.1 _ h.choose_spec.1).1, h.choose_spec.2⟩
  refine ⟨p, q, rfl, rfl, ?_, ?_⟩
  · intro m
    constructor
    · have h := succ P hP (p m) (hpP m).1 (hpP m).2
      show sP (p m) ∈ M.getD (p m) []
      simp only [sP, dif_pos h]
      exact h.choose_spec.1
    · have h := succ Q hQ (q m) (hqQ m).1 (hqQ m).2
      show sQ (q m) ∈ M.getD (q m) []
      simp only [sQ, dif_pos h]
      exact h.choose_spec.1
  · intro m k e
    have h1 := (hpP m).2
    have h2 := (hqQ k).2
    rw [e] at h1
    have h4 : (P &&& Q).testBit (q k) = true := by
      rw [Nat.testBit_land, h1, h2]
      rfl
    rw [hdisj, Nat.zero_testBit] at h4
    exact absurd h4 (by decide)

end PEqualNP.Outside.L_lib_31262

theorem PEqualNP.Outside.L_lib_31262 : (
  let N : List (List ℕ) := [[1, 3], [2, 7], [0, 23], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 2], [0, 24], [1, 25], [0, 26], [1, 27], [0, 28], [1, 29], [0, 30], [1, 31], [0, 32], [1, 33], [0, 34], [0, 1]]
  ∀ M : List (List ℕ), M.length = 35 →
    (∀ v : ℕ, v < 35 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 35 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 25 ∧ q 0 = 33 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hl hM
  exact PEqualNP.Outside.L_lib_31262.main M hl hM
