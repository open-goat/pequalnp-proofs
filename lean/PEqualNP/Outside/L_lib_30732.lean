import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30732

def NN : List (List ℕ) := [[3, 4], [13, 14], [34, 35], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [2, 9, 10], [1, 10, 11], [2, 11, 12], [1, 2, 12], [1, 2], [2, 14, 15], [0, 15, 16], [2, 16, 17], [0, 17, 18], [2, 18, 19], [0, 19, 20], [2, 20, 21], [0, 21, 22], [2, 22, 23], [0, 23, 24], [2, 24, 25], [0, 25, 26], [2, 26, 27], [0, 27, 28], [2, 28, 29], [0, 29, 30], [2, 30, 31], [0, 31, 32], [2, 32, 33], [0, 2, 33], [0, 2], [0, 35, 36], [1, 36, 37], [0, 37, 38], [1, 38, 39], [0, 1, 39], [0, 1]]

def needy : List ℕ := [0, 1, 2, 12, 33, 39]

inductive Nd where
  | l : ℕ → Nd
  | n : ℕ → List (ℕ × Nd) → Nd

def pairs : List (ℕ × ℕ × List (ℕ × ℕ)) := [
(34359727449, 34359749286, [(12, 34359727449)]),
(584115541337, 34359749286, [(12, 584115541337)]),
(34359727465, 34359749270, [(12, 34359727465)]),
(34359727529, 34359749206, [(12, 34359727529)]),
(34359727785, 34359748950, [(12, 34359727785)]),
(34359728809, 34359747926, [(12, 34359728809)]),
(22906486813, 561209065442, [(33, 561209065442)]),
(20043169813, 14316568554, [(33, 14316568554)]),
(20043172525, 14316565842, [(33, 14316565842)]),
(727281123357, 372230504418, [(33, 372230504418)]),
(22906486813, 45812989922, [(33, 45812989922)]),
(22906486813, 148892205026, [(33, 148892205026)])]

def D0 : List ℕ := [1099511627750, 1099511603197, 1047972020219, 1099511627717, 1099511627659, 1099511627549, 1099511627323, 1099511626877, 1099511625979, 1099511624189, 1099511620603, 1099511621625, 1099511623673, 1099511570427, 1099511513086, 1099511398395, 1099511169022, 1099510710267, 1099509792766, 1099507957755, 1099504287742, 1099496947707, 1099482267646, 1099452907515, 1099394187262, 1099276746747, 1099041865726, 1098572103675, 1097632579582, 1095753531387, 1091995435006, 1084479242235, 1086626725882, 1090921693178, 979252543486, 858993459197, 618475290622, 137438953469, 274877906940, 549755813884]

set_option maxRecDepth 100000 in
def tree : Nd :=
  .n 33 [(13634, .l 6),
  (8, .l 7),
  (16, .l 8),
  (2720, .l 6),
  (5726617600, .l 7),
  (2863300608, .l 6),
  (360777252864, .l 9),
  (34359738368, .l 10),
  (137438953472, .l 11),
  (549755813888, .l 6)]

def closedS (rel : List (ℕ × ℕ)) (S : ℕ) : Bool :=
  (List.range 40).all (fun v => !S.testBit v || (NN.getD v []).any (fun w => S.testBit w) ||
    (needy.contains v && rel.contains (v, S)))

def dflt : ℕ × ℕ × List (ℕ × ℕ) := (0, 0, [])

def baseOK (e : ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  closedS e.2.2 e.1 && closedS e.2.2 e.2.1 && e.1.testBit 0 && e.2.1.testBit 13 && (e.1 &&& e.2.1) == 0

theorem base : ∀ i, i < 12 → baseOK (pairs.getD i dflt) = true := by decide +kernel

def leafOK (dom : ℕ → ℕ) (rel : List (ℕ × ℕ)) : Bool :=
  rel.all (fun c => (dom c.1 &&& c.2) == dom c.1)

def upd (dom : ℕ → ℕ) (v ws : ℕ) : ℕ → ℕ :=
  fun u => if u = v then dom v &&& ws else dom u

def cov : List (ℕ × Nd) → ℕ
  | [] => 0
  | c :: cs => c.1 ||| cov cs

def chk : ℕ → (ℕ → ℕ) → Nd → Bool
  | 0, _, _ => false
  | _ + 1, dom, Nd.l i => decide (i < 12) && leafOK dom (pairs.getD i dflt).2.2
  | f + 1, dom, Nd.n v ch => needy.contains v && (dom v &&& cov ch) == dom v &&
        ch.all (fun c => chk f (upd dom v c.1) c.2)

def Works (a : ℕ → ℕ) (S : ℕ) : Prop :=
  ∀ v, v < 40 → S.testBit v = true →
    (∃ w ∈ NN.getD v [], S.testBit w = true) ∨ (v ∈ needy ∧ S.testBit (a v) = true)

theorem land_sub {d s x : ℕ} (h : ((d &&& s) == d) = true) (hx : d.testBit x = true) :
    s.testBit x = true := by
  have h' : d &&& s = d := by simpa using h
  rw [← h', Nat.testBit_land] at hx
  simp only [Bool.and_eq_true] at hx
  exact hx.2

theorem cov_mem : ∀ (ch : List (ℕ × Nd)) (x : ℕ), (cov ch).testBit x = true →
    ∃ c ∈ ch, c.1.testBit x = true
  | [], x, h => by simp [cov] at h
  | c :: cs, x, h => by
    simp only [cov, Nat.testBit_lor, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨c, List.mem_cons_self, h⟩
    · obtain ⟨c', hc', h'⟩ := cov_mem cs x h
      exact ⟨c', List.mem_cons_of_mem _ hc', h'⟩

theorem closedS_works (dom : ℕ → ℕ) (a : ℕ → ℕ) (ha : ∀ v ∈ needy, (dom v).testBit (a v) = true)
    (rel : List (ℕ × ℕ)) (hl : leafOK dom rel = true)
    (S : ℕ) (h : closedS rel S = true) : Works a S := by
  intro v hv hS
  have := List.all_eq_true.mp h v (List.mem_range.mpr hv)
  simp only [hS, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true,
    Bool.and_eq_true, List.contains_iff_mem] at this
  rcases this with ⟨w, hw, hwS⟩ | ⟨hn, hrel⟩
  · exact Or.inl ⟨w, hw, hwS⟩
  · have hsub := List.all_eq_true.mp hl (v, S) hrel
    exact Or.inr ⟨hn, land_sub hsub (ha v hn)⟩

theorem chk_sound (a : ℕ → ℕ) : ∀ (f : ℕ) (dom : ℕ → ℕ) (t : Nd),
    chk f dom t = true → (∀ v ∈ needy, (dom v).testBit (a v) = true) →
    ∃ i, Works a (pairs.getD i dflt).1 ∧ Works a (pairs.getD i dflt).2.1 ∧
      (pairs.getD i dflt).1.testBit 0 = true ∧ (pairs.getD i dflt).2.1.testBit 13 = true ∧
      ((pairs.getD i dflt).1 &&& (pairs.getD i dflt).2.1) = 0
  | 0, _, _, h, _ => by simp [chk] at h
  | f + 1, dom, Nd.l i, h, ha => by
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hi, hl⟩ := h
    have hb := base i hi
    simp only [baseOK, Bool.and_eq_true] at hb
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hb
    exact ⟨i, closedS_works dom a ha _ hl _ h1, closedS_works dom a ha _ hl _ h2, h3, h4,
      by simpa using h5⟩
  | f + 1, dom, Nd.n v ch, h, ha => by
    simp only [chk, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at h
    obtain ⟨⟨hn, hcov⟩, hch⟩ := h
    obtain ⟨c, hc, hac⟩ := cov_mem ch (a v) (land_sub hcov (ha v hn))
    apply chk_sound a f (upd dom v c.1) c.2 (hch c hc)
    intro u hu
    unfold upd
    split_ifs with e
    · subst e
      rw [Nat.testBit_land, ha u hu, hac]
      rfl
    · exact ha u hu

def dom0 : ℕ → ℕ := fun v => D0.getD v 0

set_option maxRecDepth 100000 in
theorem cert : chk 4 dom0 tree = true := by decide +kernel

theorem needy_card : ∀ v ∈ needy, ((NN.getD v []).toFinset).card ≤ 2 := by decide

theorem D0spec : ∀ v, v < 40 → ∀ w, w < 40 →
    (D0.getD v 0).testBit w = (decide (w ≠ v) && !((NN.getD v []).contains w)) := by decide +kernel

theorem main (M : List (List ℕ)) (hl : M.length = 40)
    (hM : ∀ v : ℕ, v < 40 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 40 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  classical
  have needy_lt : ∀ v ∈ needy, v < 40 := by decide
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
  have ha : ∀ v ∈ needy, (dom0 v).testBit (a v) = true := by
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
  obtain ⟨i, hP, hQ, h3, h7, hdisj⟩ := chk_sound a 4 dom0 tree cert ha
  set P := (pairs.getD i dflt).1
  set Q := (pairs.getD i dflt).2.1
  have succ : ∀ S : ℕ, Works a S → ∀ v, v < 40 → S.testBit v = true →
      ∃ w ∈ M.getD v [], S.testBit w = true := by
    intro S hS v hv hvS
    rcases hS v hv hvS with ⟨w, hw, hwS⟩ | ⟨hn, haS⟩
    · exact ⟨w, (hM v hv).1 w hw, hwS⟩
    · exact ⟨a v, (ha_mem v hn).1, haS⟩
  let sP : ℕ → ℕ := fun v => if h : ∃ w ∈ M.getD v [], P.testBit w = true then h.choose else 0
  let sQ : ℕ → ℕ := fun v => if h : ∃ w ∈ M.getD v [], Q.testBit w = true then h.choose else 0
  let p : ℕ → ℕ := fun m => Nat.rec 0 (fun _ x => sP x) m
  let q : ℕ → ℕ := fun m => Nat.rec 13 (fun _ x => sQ x) m
  have hpP : ∀ m, p m < 40 ∧ P.testBit (p m) = true := by
    intro m
    induction m with
    | zero => exact ⟨(by decide : 0 < 40), h3⟩
    | succ m ih =>
      have h := succ P hP (p m) ih.1 ih.2
      show sP (p m) < 40 ∧ P.testBit (sP (p m)) = true
      simp only [sP, dif_pos h]
      exact ⟨((hM (p m) ih.1).2.1 _ h.choose_spec.1).1, h.choose_spec.2⟩
  have hqQ : ∀ m, q m < 40 ∧ Q.testBit (q m) = true := by
    intro m
    induction m with
    | zero => exact ⟨(by decide : 13 < 40), h7⟩
    | succ m ih =>
      have h := succ Q hQ (q m) ih.1 ih.2
      show sQ (q m) < 40 ∧ Q.testBit (sQ (q m)) = true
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

end PEqualNP.Outside.L_lib_30732

theorem PEqualNP.Outside.L_lib_30732 : (
  let N : List (List ℕ) := [[3, 4], [13, 14], [34, 35], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [2, 9, 10], [1, 10, 11], [2, 11, 12], [1, 2, 12], [1, 2], [2, 14, 15], [0, 15, 16], [2, 16, 17], [0, 17, 18], [2, 18, 19], [0, 19, 20], [2, 20, 21], [0, 21, 22], [2, 22, 23], [0, 23, 24], [2, 24, 25], [0, 25, 26], [2, 26, 27], [0, 27, 28], [2, 28, 29], [0, 29, 30], [2, 30, 31], [0, 31, 32], [2, 32, 33], [0, 2, 33], [0, 2], [0, 35, 36], [1, 36, 37], [0, 37, 38], [1, 38, 39], [0, 1, 39], [0, 1]]
  ∀ M : List (List ℕ), M.length = 40 →
    (∀ v : ℕ, v < 40 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 40 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hl hM
  exact PEqualNP.Outside.L_lib_30732.main M hl hM
