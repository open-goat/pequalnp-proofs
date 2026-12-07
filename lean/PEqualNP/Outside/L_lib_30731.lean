import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30731

def NN : List (List ℕ) := [[3, 4], [0, 2], [0, 27], [1, 2, 4, 5], [1, 2, 5, 6], [1, 2, 6, 7], [1, 2, 7, 8], [1, 2, 8, 9], [1, 2, 9, 10], [1, 2, 10, 11], [1, 2, 11, 12], [1, 2, 12, 13], [1, 2, 13, 14], [1, 2, 14, 15], [1, 2, 15, 16], [1, 2, 16, 17], [1, 2, 17, 18], [1, 2, 18, 19], [1, 2, 19, 20], [1, 2, 20, 21], [1, 2, 21, 22], [1, 2, 22, 23], [1, 2, 23, 24], [1, 2, 24, 25], [1, 2, 25, 26], [1, 2, 26], [1, 2], [0, 1]]

def needy : List ℕ := [0, 1, 2, 26, 27]

inductive Nd where
  | l : ℕ → Nd
  | n : ℕ → List (ℕ × Nd) → Nd

def pairs : List (ℕ × ℕ × List (ℕ × ℕ)) := [
(134218506, 1047797, [(1, 134218506)]),
(141032722, 68682477, [(1, 141032722)]),
(141032738, 68682461, [(1, 141032738)]),
(141032770, 68682429, [(1, 141032770)]),
(141032834, 68682365, [(1, 141032834)]),
(134217997, 1834226, [(1, 1834226)]),
(142606594, 69205245, [(1, 142606594)]),
(16777474, 2096381, [(1, 16777474)]),
(134217997, 35650802, [(1, 35650802)]),
(269, 68943090, [(1, 68943090)])]

def D0 : List ℕ := [268435430, 268435448, 134217722, 268435393, 268435337, 268435225, 268435001, 268434553, 268433657, 268431865, 268428281, 268421113, 268406777, 268378105, 268320761, 268206073, 267976697, 267517945, 266600441, 264765433, 261095417, 253755385, 239075321, 209715193, 150994937, 167772153, 201326585, 134217724]

set_option maxRecDepth 100000 in
def tree : Nd :=
  .n 1 [(520, .l 0),
  (16, .l 1),
  (32, .l 2),
  (64, .l 3),
  (128, .l 4),
  (256, .l 0),
  (261120, .l 1),
  (262144, .l 1),
  (1572864, .l 5),
  (6291456, .l 1),
  (8388608, .l 6),
  (16777216, .l 7),
  (33554432, .l 8),
  (67108864, .l 9),
  (134217728, .l 0)]

def closedS (rel : List (ℕ × ℕ)) (S : ℕ) : Bool :=
  (List.range 28).all (fun v => !S.testBit v || (NN.getD v []).any (fun w => S.testBit w) ||
    (needy.contains v && rel.contains (v, S)))

def dflt : ℕ × ℕ × List (ℕ × ℕ) := (0, 0, [])

def baseOK (e : ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  closedS e.2.2 e.1 && closedS e.2.2 e.2.1 && e.1.testBit 8 && e.2.1.testBit 19 && (e.1 &&& e.2.1) == 0

theorem base : ∀ i, i < 10 → baseOK (pairs.getD i dflt) = true := by decide +kernel

def leafOK (dom : ℕ → ℕ) (rel : List (ℕ × ℕ)) : Bool :=
  rel.all (fun c => (dom c.1 &&& c.2) == dom c.1)

def upd (dom : ℕ → ℕ) (v ws : ℕ) : ℕ → ℕ :=
  fun u => if u = v then dom v &&& ws else dom u

def cov : List (ℕ × Nd) → ℕ
  | [] => 0
  | c :: cs => c.1 ||| cov cs

def chk : ℕ → (ℕ → ℕ) → Nd → Bool
  | 0, _, _ => false
  | _ + 1, dom, Nd.l i => decide (i < 10) && leafOK dom (pairs.getD i dflt).2.2
  | f + 1, dom, Nd.n v ch => needy.contains v && (dom v &&& cov ch) == dom v &&
        ch.all (fun c => chk f (upd dom v c.1) c.2)

def Works (a : ℕ → ℕ) (S : ℕ) : Prop :=
  ∀ v, v < 28 → S.testBit v = true →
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
      (pairs.getD i dflt).1.testBit 8 = true ∧ (pairs.getD i dflt).2.1.testBit 19 = true ∧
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

theorem D0spec : ∀ v, v < 28 → ∀ w, w < 28 →
    (D0.getD v 0).testBit w = (decide (w ≠ v) && !((NN.getD v []).contains w)) := by decide +kernel

theorem main (M : List (List ℕ)) (hl : M.length = 28)
    (hM : ∀ v : ℕ, v < 28 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 28 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 19 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  classical
  have needy_lt : ∀ v ∈ needy, v < 28 := by decide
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
  have succ : ∀ S : ℕ, Works a S → ∀ v, v < 28 → S.testBit v = true →
      ∃ w ∈ M.getD v [], S.testBit w = true := by
    intro S hS v hv hvS
    rcases hS v hv hvS with ⟨w, hw, hwS⟩ | ⟨hn, haS⟩
    · exact ⟨w, (hM v hv).1 w hw, hwS⟩
    · exact ⟨a v, (ha_mem v hn).1, haS⟩
  let sP : ℕ → ℕ := fun v => if h : ∃ w ∈ M.getD v [], P.testBit w = true then h.choose else 0
  let sQ : ℕ → ℕ := fun v => if h : ∃ w ∈ M.getD v [], Q.testBit w = true then h.choose else 0
  let p : ℕ → ℕ := fun m => Nat.rec 8 (fun _ x => sP x) m
  let q : ℕ → ℕ := fun m => Nat.rec 19 (fun _ x => sQ x) m
  have hpP : ∀ m, p m < 28 ∧ P.testBit (p m) = true := by
    intro m
    induction m with
    | zero => exact ⟨(by decide : 8 < 28), h3⟩
    | succ m ih =>
      have h := succ P hP (p m) ih.1 ih.2
      show sP (p m) < 28 ∧ P.testBit (sP (p m)) = true
      simp only [sP, dif_pos h]
      exact ⟨((hM (p m) ih.1).2.1 _ h.choose_spec.1).1, h.choose_spec.2⟩
  have hqQ : ∀ m, q m < 28 ∧ Q.testBit (q m) = true := by
    intro m
    induction m with
    | zero => exact ⟨(by decide : 19 < 28), h7⟩
    | succ m ih =>
      have h := succ Q hQ (q m) ih.1 ih.2
      show sQ (q m) < 28 ∧ Q.testBit (sQ (q m)) = true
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

end PEqualNP.Outside.L_lib_30731

theorem PEqualNP.Outside.L_lib_30731 : (
  let N : List (List ℕ) := [[3, 4], [0, 2], [0, 27], [1, 2, 4, 5], [1, 2, 5, 6], [1, 2, 6, 7], [1, 2, 7, 8], [1, 2, 8, 9], [1, 2, 9, 10], [1, 2, 10, 11], [1, 2, 11, 12], [1, 2, 12, 13], [1, 2, 13, 14], [1, 2, 14, 15], [1, 2, 15, 16], [1, 2, 16, 17], [1, 2, 17, 18], [1, 2, 18, 19], [1, 2, 19, 20], [1, 2, 20, 21], [1, 2, 21, 22], [1, 2, 22, 23], [1, 2, 23, 24], [1, 2, 24, 25], [1, 2, 25, 26], [1, 2, 26], [1, 2], [0, 1]]
  ∀ M : List (List ℕ), M.length = 28 →
    (∀ v : ℕ, v < 28 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 28 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 19 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hl hM
  exact PEqualNP.Outside.L_lib_30731.main M hl hM
