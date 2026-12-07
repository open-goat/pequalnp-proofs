import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31214

def NN : List (List ℕ) := [[1, 2, 3], [0, 2, 8], [0, 1, 9], [1, 4], [2, 5], [1, 6], [2, 7], [1, 2], [0, 2], [0, 10], [1, 11], [0, 12], [1, 13], [0, 14], [1, 15], [0, 16], [1, 17], [0, 18], [1, 19], [0, 20], [1, 21], [0, 22], [1, 23], [0, 24], [1, 25], [0, 26], [1, 27], [0, 28], [0, 1]]

def needy : List ℕ := [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]

inductive Nd where
  | l : ℕ → Nd
  | n : ℕ → List (ℕ × Nd) → Nd

def pairs : List (ℕ × ℕ × List (ℕ × ℕ)) := [
(8201, 2081062, [(3, 8201)]),
(268443657, 2081030, [(3, 268443657)]),
(201334793, 2081030, [(3, 201334793)]),
(33562633, 2081030, [(3, 33562633)]),
(50339849, 2081030, [(3, 50339849)]),
(8396809, 2081030, [(3, 8396809)]),
(12591113, 2081030, [(3, 12591113)]),
(2105353, 2081030, [(3, 2105353)]),
(3153929, 508166, [(3, 3153929)]),
(532489, 1556742, [(3, 532489)]),
(794633, 1163526, [(3, 794633)]),
(139273, 1949958, [(3, 139273)]),
(204809, 1851654, [(3, 204809)]),
(40969, 2048262, [(3, 40969)]),
(268443673, 2081030, [(4, 268443673)]),
(268443705, 2081030, [(5, 268443705)]),
(268443769, 2081030, [(6, 268443769)]),
(268443897, 2081030, [(7, 268443897)]),
(8697, 2080774, [(7, 8697)]),
(8953, 2081030, [(7, 8953)]),
(11513, 2081030, [(7, 11513)]),
(12537, 2081030, [(7, 12537)]),
(8221, 270516482, [(8, 270516482)]),
(8309, 2081034, [(8, 2081034)]),
(8261, 2081074, [(8, 2081074)]),
(8221, 2081218, [(8, 2081218)]),
(8317, 2082562, [(8, 2082562)]),
(8317, 2087170, [(8, 2087170)]),
(268444007, 268419072, [(27, 268419072)]),
(8551, 536854528, [(28, 536854528)]),
(268443962, 1032197, [(8, 268443962), (13, 268443962)]),
(15996, 2080771, [(13, 15996)]),
(16020, 2080779, [(13, 16020)]),
(8483, 536856092, [(10, 536856092), (28, 536856092)]),
(8483, 536855068, [(9, 536855068), (28, 536855068)]),
(8483, 536858140, [(11, 536858140), (28, 536858140)]),
(8483, 536862236, [(12, 536862236), (28, 536862236)]),
(536854276, 16395, [(13, 536854276), (28, 536854276)]),
(402661690, 4177925, [(8, 402661690), (13, 402661690)]),
(8453, 536854776, [(7, 536854776), (28, 536854776)]),
(41209, 2048262, [(7, 41209)]),
(139513, 1949958, [(7, 139513)]),
(794873, 1163526, [(7, 794873)]),
(3154169, 508166, [(7, 3154169)]),
(12591353, 2081030, [(7, 12591353)]),
(50340089, 2081030, [(7, 50340089)]),
(201335033, 2081030, [(7, 201335033)]),
(8317, 8372482, [(8, 8372482)]),
(8317, 27246850, [(8, 27246850)]),
(8317, 102744322, [(8, 102744322)])]

def D0 : List ℕ := [536870896, 536870648, 536870392, 536870885, 536870859, 536870813, 536870715, 536870777, 536870650, 536869374, 536867837, 536864766, 536858621, 536846334, 536821757, 536772606, 536674301, 536477694, 536084477, 535298046, 533725181, 530579454, 524287997, 511705086, 486539261, 436207614, 335544317, 134217726, 268435452]

set_option maxRecDepth 100000 in
def tree : Nd :=
  .n 3 [(8193, .l 0),
  (24548, .n 7 [(8193, .l 17),
  (120, .l 17),
  (256, .l 18),
  (512, .l 19),
  (3072, .l 20),
  (4096, .l 21),
  (81920, .n 8 [(2, .l 22),
  (8, .l 23),
  (48, .l 24),
  (192, .l 25),
  (1536, .l 26),
  (6144, .l 27),
  (8192, .n 28 [(516, .n 13 [(2, .l 30),
  (7684, .l 31),
  (40, .l 30),
  (16, .l 30),
  (64, .l 31),
  (128, .l 32),
  (268435712, .l 30),
  (134184960, .l 37),
  (134217728, .l 37)]),
  (24, .l 39),
  (224, .l 39),
  (8448, .n 13 [(2, .l 30),
  (7684, .l 31),
  (40, .l 30),
  (16, .l 30),
  (64, .l 31),
  (128, .l 32),
  (268435712, .l 30),
  (134184960, .l 37),
  (134217728, .l 37)]),
  (1024, .n 13 [(2, .l 30),
  (7684, .l 31),
  (40, .l 30),
  (16, .l 30),
  (64, .l 31),
  (128, .l 32),
  (268435712, .l 30),
  (134184960, .l 37),
  (134217728, .l 37)]),
  (2048, .n 13 [(2, .l 30),
  (7684, .l 31),
  (40, .l 30),
  (16, .l 30),
  (64, .l 31),
  (128, .l 32),
  (268435712, .l 30),
  (134184960, .l 37),
  (134217728, .l 37)]),
  (4096, .n 13 [(2, .l 30),
  (7684, .l 31),
  (40, .l 30),
  (16, .l 30),
  (64, .l 31),
  (128, .l 32),
  (268435712, .l 30),
  (134184960, .l 37),
  (134217728, .l 37)]),
  (16384, .l 29),
  (268402688, .l 29)]),
  (2080768, .l 22),
  (6291456, .l 47),
  (25165824, .l 48),
  (100663296, .l 49),
  (134217728, .n 28 [(516, .n 13 [(2, .l 38),
  (7684, .l 31),
  (40, .l 31),
  (16, .l 31),
  (64, .l 31),
  (128, .l 32),
  (402653440, .l 37),
  (134184960, .l 37)]),
  (24, .l 39),
  (224, .l 39),
  (8448, .n 13 [(2, .l 38),
  (7684, .l 31),
  (40, .l 31),
  (16, .l 31),
  (64, .l 31),
  (128, .l 32),
  (402653440, .l 37),
  (134184960, .l 37)]),
  (1024, .n 13 [(2, .l 38),
  (7684, .l 31),
  (40, .l 31),
  (16, .l 31),
  (64, .l 31),
  (128, .l 32),
  (402653440, .l 37),
  (134184960, .l 37)]),
  (2048, .n 13 [(2, .l 38),
  (7684, .l 31),
  (40, .l 31),
  (16, .l 31),
  (64, .l 31),
  (128, .l 32),
  (402653440, .l 37),
  (134184960, .l 37)]),
  (4096, .n 13 [(2, .l 38),
  (7684, .l 31),
  (40, .l 31),
  (16, .l 31),
  (64, .l 31),
  (128, .l 32),
  (402653440, .l 37),
  (134184960, .l 37)]),
  (16384, .l 29),
  (268402688, .l 29)]),
  (268435456, .l 22)]),
  (32768, .l 40),
  (131072, .l 41),
  (786432, .l 42),
  (3145728, .l 43),
  (12582912, .l 44),
  (50331648, .l 45),
  (201326592, .l 46),
  (268435456, .l 17)]),
  (32768, .l 13),
  (65536, .l 12),
  (131072, .l 11),
  (262144, .l 10),
  (524288, .l 9),
  (1048576, .l 8),
  (2097152, .l 7),
  (4194304, .l 6),
  (8388608, .l 5),
  (16777216, .l 4),
  (33554432, .l 3),
  (201326592, .l 2),
  (268435456, .l 1)]

def closedS (rel : List (ℕ × ℕ)) (S : ℕ) : Bool :=
  (List.range 29).all (fun v => !S.testBit v || (NN.getD v []).any (fun w => S.testBit w) ||
    (needy.contains v && rel.contains (v, S)))

def dflt : ℕ × ℕ × List (ℕ × ℕ) := (0, 0, [])

def baseOK (e : ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  closedS e.2.2 e.1 && closedS e.2.2 e.2.1 && e.1.testBit 13 && e.2.1.testBit 14 && (e.1 &&& e.2.1) == 0

theorem base : ∀ i, i < 50 → baseOK (pairs.getD i dflt) = true := by decide +kernel

def leafOK (dom : ℕ → ℕ) (rel : List (ℕ × ℕ)) : Bool :=
  rel.all (fun c => (dom c.1 &&& c.2) == dom c.1)

def upd (dom : ℕ → ℕ) (v ws : ℕ) : ℕ → ℕ :=
  fun u => if u = v then dom v &&& ws else dom u

def cov : List (ℕ × Nd) → ℕ
  | [] => 0
  | c :: cs => c.1 ||| cov cs

def chk : ℕ → (ℕ → ℕ) → Nd → Bool
  | 0, _, _ => false
  | _ + 1, dom, Nd.l i => decide (i < 50) && leafOK dom (pairs.getD i dflt).2.2
  | f + 1, dom, Nd.n v ch => needy.contains v && (dom v &&& cov ch) == dom v &&
        ch.all (fun c => chk f (upd dom v c.1) c.2)

def Works (a : ℕ → ℕ) (S : ℕ) : Prop :=
  ∀ v, v < 29 → S.testBit v = true →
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
      (pairs.getD i dflt).1.testBit 13 = true ∧ (pairs.getD i dflt).2.1.testBit 14 = true ∧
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
theorem cert : chk 8 dom0 tree = true := by decide +kernel

theorem needy_card : ∀ v ∈ needy, ((NN.getD v []).toFinset).card ≤ 2 := by decide

theorem D0spec : ∀ v, v < 29 → ∀ w, w < 29 →
    (D0.getD v 0).testBit w = (decide (w ≠ v) && !((NN.getD v []).contains w)) := by decide +kernel

theorem main (M : List (List ℕ)) (hl : M.length = 29)
    (hM : ∀ v : ℕ, v < 29 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 29 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 14 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  classical
  have needy_lt : ∀ v ∈ needy, v < 29 := by decide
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
  obtain ⟨i, hP, hQ, h3, h7, hdisj⟩ := chk_sound a 8 dom0 tree cert ha
  set P := (pairs.getD i dflt).1
  set Q := (pairs.getD i dflt).2.1
  have succ : ∀ S : ℕ, Works a S → ∀ v, v < 29 → S.testBit v = true →
      ∃ w ∈ M.getD v [], S.testBit w = true := by
    intro S hS v hv hvS
    rcases hS v hv hvS with ⟨w, hw, hwS⟩ | ⟨hn, haS⟩
    · exact ⟨w, (hM v hv).1 w hw, hwS⟩
    · exact ⟨a v, (ha_mem v hn).1, haS⟩
  let sP : ℕ → ℕ := fun v => if h : ∃ w ∈ M.getD v [], P.testBit w = true then h.choose else 0
  let sQ : ℕ → ℕ := fun v => if h : ∃ w ∈ M.getD v [], Q.testBit w = true then h.choose else 0
  let p : ℕ → ℕ := fun m => Nat.rec 13 (fun _ x => sP x) m
  let q : ℕ → ℕ := fun m => Nat.rec 14 (fun _ x => sQ x) m
  have hpP : ∀ m, p m < 29 ∧ P.testBit (p m) = true := by
    intro m
    induction m with
    | zero => exact ⟨(by decide : 13 < 29), h3⟩
    | succ m ih =>
      have h := succ P hP (p m) ih.1 ih.2
      show sP (p m) < 29 ∧ P.testBit (sP (p m)) = true
      simp only [sP, dif_pos h]
      exact ⟨((hM (p m) ih.1).2.1 _ h.choose_spec.1).1, h.choose_spec.2⟩
  have hqQ : ∀ m, q m < 29 ∧ Q.testBit (q m) = true := by
    intro m
    induction m with
    | zero => exact ⟨(by decide : 14 < 29), h7⟩
    | succ m ih =>
      have h := succ Q hQ (q m) ih.1 ih.2
      show sQ (q m) < 29 ∧ Q.testBit (sQ (q m)) = true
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

end PEqualNP.Outside.L_lib_31214

theorem PEqualNP.Outside.L_lib_31214 : (
  let N : List (List ℕ) := [[1, 2, 3], [0, 2, 8], [0, 1, 9], [1, 4], [2, 5], [1, 6], [2, 7], [1, 2], [0, 2], [0, 10], [1, 11], [0, 12], [1, 13], [0, 14], [1, 15], [0, 16], [1, 17], [0, 18], [1, 19], [0, 20], [1, 21], [0, 22], [1, 23], [0, 24], [1, 25], [0, 26], [1, 27], [0, 28], [0, 1]]
  ∀ M : List (List ℕ), M.length = 29 →
    (∀ v : ℕ, v < 29 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 29 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 14 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hl hM
  exact PEqualNP.Outside.L_lib_31214.main M hl hM
