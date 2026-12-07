import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30853

def NN : List (List ℕ) := [[1, 2], [2, 7], [3, 4], [4, 5], [5, 6], [0, 6], [0, 9, 11, 19], [2, 3], [3, 10, 12, 16], [6, 8, 12, 19, 20], [1, 9, 13], [3, 6, 14], [6, 18], [8, 10, 15], [1, 5], [9, 12], [7, 11], [13, 15], [4, 6], [8, 21], [3, 17], [2, 13]]

def needy : List ℕ := [0, 1, 2, 3, 4, 5, 7, 12, 14, 15, 16, 17, 18, 19, 20, 21]

inductive Nd where
  | l : ℕ → Nd
  | n : ℕ → List (ℕ × Nd) → Nd

def pairs : List (ℕ × ℕ × List (ℕ × ℕ)) := [
(4177917, 16386, [(1, 16386)]),
(4194297, 6, [(0, 4194297), (2, 6)]),
(33, 2666714, [(0, 33)]),
(65, 4194238, [(0, 65), (5, 4194238)]),
(41, 4194262, [(0, 41)]),
(169, 2621526, [(0, 169)]),
(9473, 2282, [(0, 9473)]),
(1212929, 2282, [(0, 1212929)]),
(9217, 2282, [(0, 9217)]),
(18465, 4175830, [(0, 18465)]),
(16417, 2666714, [(0, 16417)]),
(84001, 4110294, [(0, 84001)]),
(140289, 2282, [(0, 140289)]),
(2630657, 2282, [(0, 2630657)]),
(1188865, 2282, [(0, 1188865)]),
(2106369, 2282, [(0, 2106369)]),
(37, 4194266, [(2, 37)]),
(57, 4194246, [(0, 57), (2, 4194246)]),
(266289, 3928006, [(0, 266289), (2, 3928006)]),
(4110101, 84202, [(4, 4110101)]),
(101, 4194202, [(2, 101), (4, 4194202)]),
(266305, 84122, [(0, 266305), (4, 84122)])]

def D0 : List ℕ := [4194296, 4194169, 4194275, 4194247, 4194191, 4194206, 3667390, 4194163, 4123383, 2616511, 4184573, 4175799, 3927999, 4152063, 4177885, 4156927, 4126591, 4022271, 3932079, 1572607, 3014647, 2088955]

set_option maxRecDepth 100000 in
def tree : Nd :=
  .n 1 [(16384, .l 0),
  (4177785, .n 2 [(2, .l 1),
  (4194273, .n 0 [(32, .l 2),
  (4194264, .n 0 [(64, .l 3),
  (4194200, .n 0 [(8, .l 4),
  (4194192, .n 0 [(128, .l 5),
  (4194064, .n 0 [(256, .l 6),
  (4193808, .n 0 [(512, .l 7),
  (4193296, .n 0 [(1024, .l 8),
  (4192272, .n 0 [(2048, .l 9),
  (4190224, .n 0 [(8192, .l 8),
  (4182032, .n 0 [(16384, .l 10),
  (4165648, .n 0 [(32768, .l 7),
  (4132880, .n 0 [(65536, .l 11),
  (4067344, .n 0 [(131072, .l 12),
  (3936272, .n 0 [(524288, .l 13),
  (3411984, .n 0 [(1048576, .l 14),
  (2363408, .n 0 [(2097152, .l 15),
  (266256, .n 2 [(33, .l 16),
  (4194240, .n 0 [(16, .l 17),
  (266240, .n 2 [(1792, .l 18),
  (4192448, .n 2 [(524288, .l 18),
  (3668160, .n 2 [(1212416, .l 18),
  (2455744, .n 2 [(2097152, .l 18),
  (358592, .n 2 [(8192, .l 18),
  (350400, .n 2 [(83968, .l 18),
  (266432, .n 4 [(5, .l 19),
  (4194186, .n 2 [(64, .l 20),
  (266368, .n 4 [(1792, .l 19),
  (4192394, .n 4 [(524288, .l 19),
  (3668106, .n 4 [(1212416, .l 19),
  (2455690, .n 4 [(2097152, .l 19),
  (358538, .n 4 [(8192, .l 19),
  (350346, .n 4 [(262144, .l 19),
  (88202, .n 4 [(4096, .l 19),
  (84106, .l 21)])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])]

def closedS (rel : List (ℕ × ℕ)) (S : ℕ) : Bool :=
  (List.range 22).all (fun v => !S.testBit v || (NN.getD v []).any (fun w => S.testBit w) ||
    (needy.contains v && rel.contains (v, S)))

def dflt : ℕ × ℕ × List (ℕ × ℕ) := (0, 0, [])

def baseOK (e : ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  closedS e.2.2 e.1 && closedS e.2.2 e.2.1 && e.1.testBit 0 && e.2.1.testBit 1 && (e.1 &&& e.2.1) == 0

theorem base : ∀ i, i < 22 → baseOK (pairs.getD i dflt) = true := by decide +kernel

def leafOK (dom : ℕ → ℕ) (rel : List (ℕ × ℕ)) : Bool :=
  rel.all (fun c => (dom c.1 &&& c.2) == dom c.1)

def upd (dom : ℕ → ℕ) (v ws : ℕ) : ℕ → ℕ :=
  fun u => if u = v then dom v &&& ws else dom u

def cov : List (ℕ × Nd) → ℕ
  | [] => 0
  | c :: cs => c.1 ||| cov cs

def chk : ℕ → (ℕ → ℕ) → Nd → Bool
  | 0, _, _ => false
  | _ + 1, dom, Nd.l i => decide (i < 22) && leafOK dom (pairs.getD i dflt).2.2
  | f + 1, dom, Nd.n v ch => needy.contains v && (dom v &&& cov ch) == dom v &&
        ch.all (fun c => chk f (upd dom v c.1) c.2)

def Works (a : ℕ → ℕ) (S : ℕ) : Prop :=
  ∀ v, v < 22 → S.testBit v = true →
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
      (pairs.getD i dflt).1.testBit 0 = true ∧ (pairs.getD i dflt).2.1.testBit 1 = true ∧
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
theorem cert : chk 38 dom0 tree = true := by decide +kernel

theorem needy_card : ∀ v ∈ needy, ((NN.getD v []).toFinset).card ≤ 2 := by decide

theorem D0spec : ∀ v, v < 22 → ∀ w, w < 22 →
    (D0.getD v 0).testBit w = (decide (w ≠ v) && !((NN.getD v []).contains w)) := by decide +kernel

theorem main (M : List (List ℕ)) (hl : M.length = 22)
    (hM : ∀ v : ℕ, v < 22 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  classical
  have needy_lt : ∀ v ∈ needy, v < 22 := by decide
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
  obtain ⟨i, hP, hQ, h3, h7, hdisj⟩ := chk_sound a 38 dom0 tree cert ha
  set P := (pairs.getD i dflt).1
  set Q := (pairs.getD i dflt).2.1
  have succ : ∀ S : ℕ, Works a S → ∀ v, v < 22 → S.testBit v = true →
      ∃ w ∈ M.getD v [], S.testBit w = true := by
    intro S hS v hv hvS
    rcases hS v hv hvS with ⟨w, hw, hwS⟩ | ⟨hn, haS⟩
    · exact ⟨w, (hM v hv).1 w hw, hwS⟩
    · exact ⟨a v, (ha_mem v hn).1, haS⟩
  let sP : ℕ → ℕ := fun v => if h : ∃ w ∈ M.getD v [], P.testBit w = true then h.choose else 0
  let sQ : ℕ → ℕ := fun v => if h : ∃ w ∈ M.getD v [], Q.testBit w = true then h.choose else 0
  let p : ℕ → ℕ := fun m => Nat.rec 0 (fun _ x => sP x) m
  let q : ℕ → ℕ := fun m => Nat.rec 1 (fun _ x => sQ x) m
  have hpP : ∀ m, p m < 22 ∧ P.testBit (p m) = true := by
    intro m
    induction m with
    | zero => exact ⟨(by decide : 0 < 22), h3⟩
    | succ m ih =>
      have h := succ P hP (p m) ih.1 ih.2
      show sP (p m) < 22 ∧ P.testBit (sP (p m)) = true
      simp only [sP, dif_pos h]
      exact ⟨((hM (p m) ih.1).2.1 _ h.choose_spec.1).1, h.choose_spec.2⟩
  have hqQ : ∀ m, q m < 22 ∧ Q.testBit (q m) = true := by
    intro m
    induction m with
    | zero => exact ⟨(by decide : 1 < 22), h7⟩
    | succ m ih =>
      have h := succ Q hQ (q m) ih.1 ih.2
      show sQ (q m) < 22 ∧ Q.testBit (sQ (q m)) = true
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

end PEqualNP.Outside.L_lib_30853

theorem PEqualNP.Outside.L_lib_30853 : (
  let N : List (List ℕ) := [[1, 2], [2, 7], [3, 4], [4, 5], [5, 6], [0, 6], [0, 9, 11, 19], [2, 3], [3, 10, 12, 16], [6, 8, 12, 19, 20], [1, 9, 13], [3, 6, 14], [6, 18], [8, 10, 15], [1, 5], [9, 12], [7, 11], [13, 15], [4, 6], [8, 21], [3, 17], [2, 13]]
  ∀ M : List (List ℕ), M.length = 22 →
    (∀ v : ℕ, v < 22 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 22 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hl hM
  exact PEqualNP.Outside.L_lib_30853.main M hl hM
