import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30734

def NN : List (List ℕ) := [[3, 4], [31, 32], [37, 38], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [2, 9, 10], [1, 10, 11], [2, 11, 12], [1, 12, 13], [2, 13, 14], [1, 14, 15], [2, 15, 16], [1, 16, 17], [2, 17, 18], [1, 18, 19], [2, 19, 20], [1, 20, 21], [2, 21, 22], [1, 22, 23], [2, 23, 24], [1, 24, 25], [2, 25, 26], [1, 26, 27], [2, 27, 28], [1, 28, 29], [2, 29, 30], [1, 2, 30], [1, 2], [2, 32, 33], [0, 33, 34], [2, 34, 35], [0, 35, 36], [0, 2, 36], [0, 2], [0, 1, 38], [0, 1]]

def needy : List ℕ := [0, 1, 2, 30, 36, 38]

def opts (v : ℕ) : List ℕ := (List.range 39).filter (fun w => decide (w ≠ v) && !((NN.getD v []).contains w))

inductive Nd where
  | l : ℕ → Nd
  | n : ℕ → List (ℕ × ℕ) → Nd

def pairs : List (List ℕ × List ℕ) := [([1, 2, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 31, 37], [0, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 30, 32, 33, 34, 35, 36]), ([1, 2, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 37], [0, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 35, 36, 38]), ([1, 2, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 32, 34, 36, 38], [0, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 31, 33, 35]), ([1, 2, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 38], [0, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 34, 37])]

def nodes : List Nd := [
  .n 30 [(8589934609, 1), (68719476744, 2), (715827872, 3), (357913920, 4), (2147483648, 5), (21474836480, 6), (34359738368, 7), (137438953472, 8), (274877906944, 9)],
.l 0,
.l 0,
.l 0,
.l 1,
.l 2,
.l 0,
.l 0,
.l 3,
.l 1]

def closedB (dom : ℕ → List ℕ) (S : List ℕ) : Bool :=
  S.all (fun v => (NN.getD v []).any (fun w => S.contains w) ||
    (needy.contains v && (dom v).all (fun w => S.contains w)))

def pairOK (dom : ℕ → List ℕ) (i : ℕ) : Bool :=
  closedB dom (pairs.getD i ([], [])).1 && closedB dom (pairs.getD i ([], [])).2 &&
    (pairs.getD i ([], [])).1.contains 1 && (pairs.getD i ([], [])).2.contains 4 &&
    (pairs.getD i ([], [])).1.all (fun v => !((pairs.getD i ([], [])).2.contains v))

def upd (dom : ℕ → List ℕ) (v : ℕ) (ws : ℕ) : ℕ → List ℕ :=
  fun u => if u = v then (dom v).filter (fun w => Nat.testBit ws w) else dom u

def chk : ℕ → (ℕ → List ℕ) → ℕ → Bool
  | 0, _, _ => false
  | f + 1, dom, k =>
    match nodes.getD k (Nd.l 0) with
    | Nd.l i => pairOK dom i
    | Nd.n v ch => needy.contains v &&
        (dom v).all (fun w => ch.any (fun c => Nat.testBit c.1 w)) &&
        ch.all (fun c => chk f (upd dom v c.1) c.2)

def Works (a : ℕ → ℕ) (S : List ℕ) : Prop :=
  ∀ v ∈ S, (∃ w ∈ NN.getD v [], w ∈ S) ∨ (v ∈ needy ∧ a v ∈ S)

theorem closedB_works (dom : ℕ → List ℕ) (a : ℕ → ℕ) (ha : ∀ v ∈ needy, a v ∈ dom v)
    (S : List ℕ) (h : closedB dom S = true) : Works a S := by
  intro v hv
  have := List.all_eq_true.mp h v hv
  simp only [Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq] at this
  rcases this with ⟨w, hw, hwS⟩ | ⟨hn, hall⟩
  · exact Or.inl ⟨w, hw, hwS⟩
  · exact Or.inr ⟨hn, hall _ (ha v hn)⟩

theorem chk_sound (a : ℕ → ℕ) : ∀ (f : ℕ) (dom : ℕ → List ℕ) (k : ℕ),
    chk f dom k = true → (∀ v ∈ needy, a v ∈ dom v) →
    ∃ i, Works a (pairs.getD i ([], [])).1 ∧ Works a (pairs.getD i ([], [])).2 ∧
      1 ∈ (pairs.getD i ([], [])).1 ∧ 4 ∈ (pairs.getD i ([], [])).2 ∧
      ∀ v ∈ (pairs.getD i ([], [])).1, v ∉ (pairs.getD i ([], [])).2
  | 0, _, _, h, _ => by simp [chk] at h
  | f + 1, dom, k, h, ha => by
    unfold chk at h
    split at h
    · rename_i i _
      simp only [pairOK, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true,
        Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
      refine ⟨i, closedB_works dom a ha _ h1, closedB_works dom a ha _ h2, h3, h4, ?_⟩
      intro v hv hv2
      have e := h5 v hv
      have e2 : (pairs.getD i ([], [])).2.contains v = true := List.contains_iff_mem.mpr hv2
      rw [e2] at e
      exact absurd e (by decide)
    · rename_i v ch _
      simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, List.any_eq_true] at h
      obtain ⟨⟨hn, hcov⟩, hch⟩ := h
      obtain ⟨c, hc, hac⟩ := hcov (a v) (ha v hn)
      apply chk_sound a f (upd dom v c.1) c.2 (hch c hc)
      intro u hu
      unfold upd
      split_ifs with e
      · subst e
        exact List.mem_filter.mpr ⟨ha u hu, by simpa using hac⟩
      · exact ha u hu

def dom0 : ℕ → List ℕ := fun v => opts v

theorem cert : chk 4 dom0 0 = true := by decide +kernel

theorem needy_card : ∀ v ∈ needy, ((NN.getD v []).toFinset).card ≤ 2 := by decide



theorem main (M : List (List ℕ)) (hl : M.length = 39)
    (hM : ∀ v : ℕ, v < 39 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 39 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  classical
  have needy_lt : ∀ v ∈ needy, v < 39 := by decide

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
  have ha : ∀ v ∈ needy, a v ∈ dom0 v := by
    intro v hv
    obtain ⟨h1, h2⟩ := ha_mem v hv
    obtain ⟨hlt, hne⟩ := (hM v (needy_lt v hv)).2.1 _ h1
    simp only [dom0, opts, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true']
    refine ⟨hlt, hne, ?_⟩
    cases hc : (NN.getD v []).contains (a v) with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp hc) h2
  obtain ⟨i, hP, hQ, h3, h7, hdisj⟩ := chk_sound a 4 dom0 0 cert ha
  set P := (pairs.getD i ([], [])).1
  set Q := (pairs.getD i ([], [])).2

  have succ : ∀ S : List ℕ, Works a S → (∀ v ∈ S, v < 39) → ∀ v ∈ S, ∃ w ∈ M.getD v [], w ∈ S := by
    intro S hS hlt v hv
    rcases hS v hv with ⟨w, hw, hwS⟩ | ⟨hn, haS⟩
    · exact ⟨w, (hM v (hlt v hv)).1 w hw, hwS⟩
    · exact ⟨a v, (ha_mem v hn).1, haS⟩
  have hPlt : ∀ v ∈ P, v < 39 := by
    have : ∀ j : ℕ, j < 4 → ∀ v ∈ (pairs.getD j ([], [])).1, v < 39 := by decide
    intro v hv
    by_cases hj : i < 4
    · exact this i hj v hv
    · have e : pairs.getD i ([], []) = ([], []) := List.getD_eq_default _ _ (by simp [pairs]; omega)
      have e2 : P = [] := by simp only [P, e]
      rw [e2] at hv
      simp at hv
  have hQlt : ∀ v ∈ Q, v < 39 := by
    have : ∀ j : ℕ, j < 4 → ∀ v ∈ (pairs.getD j ([], [])).2, v < 39 := by decide
    intro v hv
    by_cases hj : i < 4
    · exact this i hj v hv
    · have e : pairs.getD i ([], []) = ([], []) := List.getD_eq_default _ _ (by simp [pairs]; omega)
      have e2 : Q = [] := by simp only [Q, e]
      rw [e2] at hv
      simp at hv
  let sP : ℕ → ℕ := fun v => if h : ∃ w ∈ M.getD v [], w ∈ P then h.choose else 0
  let sQ : ℕ → ℕ := fun v => if h : ∃ w ∈ M.getD v [], w ∈ Q then h.choose else 0
  let p : ℕ → ℕ := fun n => Nat.rec 1 (fun _ x => sP x) n
  let q : ℕ → ℕ := fun n => Nat.rec 4 (fun _ x => sQ x) n
  have hpP : ∀ n, p n ∈ P := by
    intro n
    induction n with
    | zero => exact h3
    | succ n ih =>
      have h := succ P hP hPlt (p n) ih
      show sP (p n) ∈ P
      simp only [sP, dif_pos h]
      exact h.choose_spec.2
  have hqQ : ∀ n, q n ∈ Q := by
    intro n
    induction n with
    | zero => exact h7
    | succ n ih =>
      have h := succ Q hQ hQlt (q n) ih
      show sQ (q n) ∈ Q
      simp only [sQ, dif_pos h]
      exact h.choose_spec.2
  refine ⟨p, q, rfl, rfl, ?_, ?_⟩
  · intro n
    constructor
    · have h := succ P hP hPlt (p n) (hpP n)
      show sP (p n) ∈ M.getD (p n) []
      simp only [sP, dif_pos h]
      exact h.choose_spec.1
    · have h := succ Q hQ hQlt (q n) (hqQ n)
      show sQ (q n) ∈ M.getD (q n) []
      simp only [sQ, dif_pos h]
      exact h.choose_spec.1
  · intro m n e
    exact hdisj (p m) (hpP m) (e ▸ hqQ n)


end PEqualNP.Outside.L_lib_30734

theorem PEqualNP.Outside.L_lib_30734 : (
  let N : List (List ℕ) := [[3, 4], [31, 32], [37, 38], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [2, 9, 10], [1, 10, 11], [2, 11, 12], [1, 12, 13], [2, 13, 14], [1, 14, 15], [2, 15, 16], [1, 16, 17], [2, 17, 18], [1, 18, 19], [2, 19, 20], [1, 20, 21], [2, 21, 22], [1, 22, 23], [2, 23, 24], [1, 24, 25], [2, 25, 26], [1, 26, 27], [2, 27, 28], [1, 28, 29], [2, 29, 30], [1, 2, 30], [1, 2], [2, 32, 33], [0, 33, 34], [2, 34, 35], [0, 35, 36], [0, 2, 36], [0, 2], [0, 1, 38], [0, 1]]
  ∀ M : List (List ℕ), M.length = 39 →
    (∀ v : ℕ, v < 39 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 39 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 4 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hl hM
  exact PEqualNP.Outside.L_lib_30734.main M hl hM
