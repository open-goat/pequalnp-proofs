import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30466

def NN : List (List ℕ) := [[2, 6], [8, 14], [3, 10], [1, 4], [1, 11], [0, 15], [2, 7], [3, 9], [0, 5], [2, 3], [3, 4], [1, 12], [8, 13], [1, 8], [5, 8], [0, 2]]

def needy : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

inductive Nd where
  | l : ℕ → Nd
  | n : ℕ → List (ℕ × Nd) → Nd

def pairs : List (ℕ × ℕ × List (ℕ × ℕ)) := [
(25291, 40244, [(14, 25291)]),
(8907, 56628, [(1, 8907)]),
(49190, 15321, [(2, 49190)]),
(16418, 15197, [(5, 16418)]),
(17131, 48404, [(8, 48404)]),
(50214, 15321, [(10, 50214)]),
(49186, 15321, [(15, 49186)]),
(49194, 16213, [(15, 49194)]),
(33483, 15668, [(1, 33483), (5, 15668)]),
(9935, 55600, [(1, 9935), (15, 55600)]),
(1562, 14629, [(1, 1562), (2, 14629)]),
(58059, 7476, [(14, 58059), (5, 7476)]),
(16426, 16341, [(5, 16426)]),
(17130, 15637, [(5, 17130)]),
(24610, 7129, [(5, 24610)]),
(26319, 39216, [(14, 26319), (15, 39216)]),
(17462, 48073, [(5, 17462), (3, 48073)]),
(17974, 47425, [(5, 17974), (6, 47425)]),
(17974, 47553, [(5, 17974), (7, 47553)]),
(17462, 48065, [(5, 17462), (9, 48065)]),
(16402, 47404, [(14, 16402), (3, 47404)]),
(16402, 48428, [(14, 16402), (3, 48428)]),
(34358, 31177, [(1, 34358), (3, 31177)]),
(2050, 45349, [(1, 2050), (2, 45349)]),
(3090, 61740, [(1, 3090), (3, 61740)]),
(12290, 50633, [(1, 12290), (3, 50633)]),
(18, 48428, [(1, 18), (3, 48428)]),
(17974, 47361, [(5, 17974), (0, 47361)]),
(19147, 46388, [(14, 19147), (4, 46388)]),
(18434, 45356, [(14, 18434), (3, 45356)]),
(29387, 36148, [(14, 29387), (11, 36148)]),
(28674, 33068, [(14, 28674), (3, 33068)]),
(49386, 16149, [(15, 49386)]),
(49706, 15701, [(15, 49706)]),
(25295, 40240, [(14, 25295), (15, 40240)]),
(18123, 47412, [(14, 18123), (2, 47412)]),
(17426, 47404, [(14, 17426), (3, 47404)]),
(57378, 7129, [(15, 57378)]),
(50742, 14793, [(3, 14793)]),
(50230, 15305, [(3, 15305)]),
(3090, 45412, [(1, 3090), (2, 45412)]),
(3090, 45988, [(1, 3090), (2, 45988)]),
(8911, 56624, [(1, 8911), (15, 56624)]),
(49702, 15833, [(2, 49702)]),
(17426, 47461, [(14, 17426), (2, 47461)]),
(17426, 48100, [(14, 17426), (2, 48100)]),
(18450, 46380, [(14, 18450), (3, 46380)]),
(1034, 47412, [(1, 1034), (2, 47412)]),
(49206, 15817, [(2, 49206), (3, 15817)]),
(51766, 13769, [(2, 51766), (3, 13769)]),
(28690, 34092, [(14, 28690), (3, 34092)])]

def D0 : List ℕ := [65466, 48893, 64499, 65509, 63469, 32734, 65339, 64887, 65246, 65011, 64487, 59389, 52991, 57085, 48863, 32762]

set_option maxRecDepth 100000 in
def tree : Nd :=
  .n 3 [(193, .l 38),
  (36, .n 14 [(713, .l 0),
  (2, .l 0),
  (4, .n 1 [(193, .l 1),
  (4, .n 15 [(2, .l 6),
  (8, .l 7),
  (6416, .l 9),
  (32, .l 6),
  (192, .l 32),
  (512, .l 33),
  (1024, .l 34),
  (8192, .l 37),
  (16384, .l 6)]),
  (8, .l 1),
  (16, .l 24),
  (4128, .n 5 [(16386, .l 3),
  (1044, .n 15 [(16386, .l 6),
  (8, .l 7),
  (6416, .l 15),
  (32, .l 6),
  (192, .l 32),
  (512, .l 33),
  (1024, .l 34),
  (8192, .l 37)]),
  (8, .l 12),
  (192, .l 13),
  (6400, .n 15 [(16386, .l 6),
  (8, .l 7),
  (6416, .l 15),
  (32, .l 6),
  (192, .l 32),
  (512, .l 33),
  (1024, .l 34),
  (8192, .l 37)]),
  (512, .l 13),
  (8192, .l 14)]),
  (512, .l 1),
  (1024, .l 24),
  (2048, .l 24),
  (8192, .l 1),
  (32768, .n 5 [(16386, .l 3),
  (1044, .l 8),
  (8, .l 12),
  (192, .l 13),
  (6400, .l 8),
  (512, .l 13),
  (8192, .l 8)])]),
  (16, .l 20),
  (1024, .l 36),
  (2048, .l 29),
  (4096, .l 31),
  (8192, .l 0),
  (32768, .n 1 [(193, .l 1),
  (4, .n 5 [(16386, .l 3),
  (1044, .l 11),
  (8, .l 12),
  (192, .l 13),
  (6400, .l 11),
  (512, .l 13),
  (8192, .l 14)]),
  (8, .l 1),
  (16, .l 24),
  (4128, .n 5 [(16386, .l 3),
  (1044, .l 11),
  (8, .l 12),
  (192, .l 13),
  (6400, .l 11),
  (512, .l 13),
  (8192, .l 14)]),
  (512, .l 1),
  (1024, .l 24),
  (2048, .l 24),
  (8192, .l 1),
  (32768, .n 5 [(16386, .l 3),
  (1044, .l 8),
  (8, .l 12),
  (192, .l 13),
  (6400, .l 8),
  (512, .l 13),
  (8192, .l 8)])])]),
  (256, .l 38),
  (512, .l 39),
  (1024, .n 14 [(713, .l 0),
  (2, .l 0),
  (4, .n 1 [(193, .l 1),
  (4, .n 15 [(2, .l 6),
  (8, .l 7),
  (6416, .l 9),
  (32, .l 6),
  (192, .l 32),
  (512, .l 33),
  (1024, .l 34),
  (8192, .l 37),
  (16384, .l 6)]),
  (8, .l 1),
  (16, .l 26),
  (32, .n 5 [(16386, .l 3),
  (1044, .n 15 [(16386, .l 6),
  (8, .l 7),
  (6416, .l 15),
  (32, .l 6),
  (192, .l 32),
  (512, .l 33),
  (1024, .l 34),
  (8192, .l 37)]),
  (8, .l 12),
  (192, .l 13),
  (6400, .n 15 [(16386, .l 6),
  (8, .l 7),
  (6416, .l 15),
  (32, .l 6),
  (192, .l 32),
  (512, .l 33),
  (1024, .l 34),
  (8192, .l 37)]),
  (512, .l 13),
  (8192, .l 14)]),
  (512, .l 1),
  (1024, .n 5 [(16386, .l 3),
  (1044, .n 15 [(2, .l 6),
  (8, .l 7),
  (6416, .l 9),
  (32, .l 6),
  (192, .l 32),
  (512, .l 33),
  (1024, .l 34),
  (8192, .l 37),
  (16384, .l 6)]),
  (8, .l 12),
  (192, .l 13),
  (6400, .n 15 [(2, .l 6),
  (8, .l 7),
  (6416, .l 9),
  (32, .l 6),
  (192, .l 32),
  (512, .l 33),
  (1024, .l 34),
  (8192, .l 37),
  (16384, .l 6)]),
  (512, .l 13),
  (8192, .l 14)]),
  (2048, .n 5 [(16386, .l 3),
  (1044, .n 15 [(16386, .l 6),
  (8, .l 7),
  (6416, .l 15),
  (32, .l 6),
  (192, .l 32),
  (512, .l 33),
  (1024, .l 34),
  (8192, .l 37)]),
  (8, .l 12),
  (192, .l 13),
  (6400, .n 15 [(16386, .l 6),
  (8, .l 7),
  (6416, .l 15),
  (32, .l 6),
  (192, .l 32),
  (512, .l 33),
  (1024, .l 34),
  (8192, .l 37)]),
  (512, .l 13),
  (8192, .l 14)]),
  (4096, .l 25),
  (8192, .l 1),
  (32768, .n 5 [(16386, .l 3),
  (1044, .l 8),
  (8, .l 12),
  (192, .l 13),
  (6400, .l 8),
  (512, .l 13),
  (8192, .l 8)])]),
  (16, .l 21),
  (1024, .n 2 [(1, .l 44),
  (16386, .l 2),
  (16, .l 35),
  (32, .l 2),
  (64, .l 44),
  (128, .l 45),
  (12544, .l 35),
  (512, .l 43),
  (2048, .l 35),
  (32768, .l 2)]),
  (2048, .l 46),
  (4096, .l 50),
  (8192, .l 0),
  (32768, .n 1 [(193, .l 1),
  (4, .n 5 [(16386, .l 3),
  (1044, .l 11),
  (8, .l 12),
  (192, .l 13),
  (6400, .l 11),
  (512, .l 13),
  (8192, .l 14)]),
  (8, .l 1),
  (16, .l 26),
  (32, .n 5 [(16386, .l 3),
  (1044, .l 11),
  (8, .l 12),
  (192, .l 13),
  (6400, .l 11),
  (512, .l 13),
  (8192, .l 14)]),
  (512, .l 1),
  (1024, .n 5 [(16386, .l 3),
  (1044, .l 11),
  (8, .l 12),
  (192, .l 13),
  (6400, .l 11),
  (512, .l 13),
  (8192, .l 14)]),
  (2048, .n 5 [(16386, .l 3),
  (1044, .l 11),
  (8, .l 12),
  (192, .l 13),
  (6400, .l 11),
  (512, .l 13),
  (8192, .l 14)]),
  (4096, .l 25),
  (8192, .l 1),
  (32768, .n 5 [(16386, .l 3),
  (1044, .l 8),
  (8, .l 12),
  (192, .l 13),
  (6400, .l 8),
  (512, .l 13),
  (8192, .l 8)])])]),
  (2048, .l 38),
  (12288, .l 38),
  (16384, .n 1 [(193, .l 1),
  (4, .l 22),
  (8, .l 1),
  (16, .l 22),
  (32, .l 22),
  (512, .l 1),
  (1024, .l 22),
  (2048, .l 24),
  (4096, .l 25),
  (8192, .l 1),
  (32768, .l 22)]),
  (32768, .n 14 [(713, .l 0),
  (2, .l 0),
  (4, .n 1 [(193, .l 1),
  (4, .n 5 [(16386, .l 3),
  (1044, .l 16),
  (8, .l 12),
  (192, .l 13),
  (6400, .n 15 [(2, .l 6),
  (8, .l 7),
  (6416, .l 9),
  (32, .l 6),
  (192, .l 32),
  (512, .l 33),
  (1024, .l 34),
  (8192, .l 37),
  (16384, .l 6)]),
  (512, .l 13),
  (8192, .l 14)]),
  (8, .l 1),
  (16, .l 24),
  (32, .n 5 [(16386, .l 3),
  (1044, .l 16),
  (8, .l 12),
  (192, .l 13),
  (6400, .n 15 [(16386, .l 6),
  (8, .l 7),
  (6416, .l 15),
  (32, .l 6),
  (192, .l 32),
  (512, .l 33),
  (1024, .l 34),
  (8192, .l 37)]),
  (512, .l 13),
  (8192, .l 14)]),
  (512, .l 1),
  (1024, .l 24),
  (2048, .l 24),
  (4096, .l 25),
  (8192, .l 1),
  (32768, .n 5 [(16386, .l 3),
  (1044, .l 8),
  (8, .l 12),
  (192, .l 13),
  (6400, .l 8),
  (512, .l 13),
  (8192, .l 8)])]),
  (16, .l 20),
  (1024, .l 36),
  (2048, .l 29),
  (4096, .l 31),
  (8192, .l 0),
  (32768, .n 1 [(193, .l 1),
  (4, .n 5 [(16386, .l 3),
  (1044, .l 11),
  (8, .l 12),
  (192, .l 13),
  (6400, .l 11),
  (512, .l 13),
  (8192, .l 14)]),
  (8, .l 1),
  (16, .l 24),
  (32, .n 5 [(16386, .l 3),
  (1044, .l 11),
  (8, .l 12),
  (192, .l 13),
  (6400, .l 11),
  (512, .l 13),
  (8192, .l 14)]),
  (512, .l 1),
  (1024, .l 24),
  (2048, .l 24),
  (4096, .l 25),
  (8192, .l 1),
  (32768, .n 5 [(16386, .l 3),
  (1044, .l 8),
  (8, .l 12),
  (192, .l 13),
  (6400, .l 8),
  (512, .l 13),
  (8192, .l 8)])])])]

def closedS (rel : List (ℕ × ℕ)) (S : ℕ) : Bool :=
  (List.range 16).all (fun v => !S.testBit v || (NN.getD v []).any (fun w => S.testBit w) ||
    (needy.contains v && rel.contains (v, S)))

def dflt : ℕ × ℕ × List (ℕ × ℕ) := (0, 0, [])

def baseOK (e : ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  closedS e.2.2 e.1 && closedS e.2.2 e.2.1 && e.1.testBit 1 && e.2.1.testBit 8 && (e.1 &&& e.2.1) == 0

theorem base : ∀ i, i < 51 → baseOK (pairs.getD i dflt) = true := by decide +kernel

def leafOK (dom : ℕ → ℕ) (rel : List (ℕ × ℕ)) : Bool :=
  rel.all (fun c => (dom c.1 &&& c.2) == dom c.1)

def upd (dom : ℕ → ℕ) (v ws : ℕ) : ℕ → ℕ :=
  fun u => if u = v then dom v &&& ws else dom u

def cov : List (ℕ × Nd) → ℕ
  | [] => 0
  | c :: cs => c.1 ||| cov cs

def chk : ℕ → (ℕ → ℕ) → Nd → Bool
  | 0, _, _ => false
  | _ + 1, dom, Nd.l i => decide (i < 51) && leafOK dom (pairs.getD i dflt).2.2
  | f + 1, dom, Nd.n v ch => needy.contains v && (dom v &&& cov ch) == dom v &&
        ch.all (fun c => chk f (upd dom v c.1) c.2)

def Works (a : ℕ → ℕ) (S : ℕ) : Prop :=
  ∀ v, v < 16 → S.testBit v = true →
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
      (pairs.getD i dflt).1.testBit 1 = true ∧ (pairs.getD i dflt).2.1.testBit 8 = true ∧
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

theorem D0spec : ∀ v, v < 16 → ∀ w, w < 16 →
    (D0.getD v 0).testBit w = (decide (w ≠ v) && !((NN.getD v []).contains w)) := by decide +kernel

theorem main (M : List (List ℕ)) (hl : M.length = 16)
    (hM : ∀ v : ℕ, v < 16 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  classical
  have needy_lt : ∀ v ∈ needy, v < 16 := by decide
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
  have succ : ∀ S : ℕ, Works a S → ∀ v, v < 16 → S.testBit v = true →
      ∃ w ∈ M.getD v [], S.testBit w = true := by
    intro S hS v hv hvS
    rcases hS v hv hvS with ⟨w, hw, hwS⟩ | ⟨hn, haS⟩
    · exact ⟨w, (hM v hv).1 w hw, hwS⟩
    · exact ⟨a v, (ha_mem v hn).1, haS⟩
  let sP : ℕ → ℕ := fun v => if h : ∃ w ∈ M.getD v [], P.testBit w = true then h.choose else 0
  let sQ : ℕ → ℕ := fun v => if h : ∃ w ∈ M.getD v [], Q.testBit w = true then h.choose else 0
  let p : ℕ → ℕ := fun m => Nat.rec 1 (fun _ x => sP x) m
  let q : ℕ → ℕ := fun m => Nat.rec 8 (fun _ x => sQ x) m
  have hpP : ∀ m, p m < 16 ∧ P.testBit (p m) = true := by
    intro m
    induction m with
    | zero => exact ⟨(by decide : 1 < 16), h3⟩
    | succ m ih =>
      have h := succ P hP (p m) ih.1 ih.2
      show sP (p m) < 16 ∧ P.testBit (sP (p m)) = true
      simp only [sP, dif_pos h]
      exact ⟨((hM (p m) ih.1).2.1 _ h.choose_spec.1).1, h.choose_spec.2⟩
  have hqQ : ∀ m, q m < 16 ∧ Q.testBit (q m) = true := by
    intro m
    induction m with
    | zero => exact ⟨(by decide : 8 < 16), h7⟩
    | succ m ih =>
      have h := succ Q hQ (q m) ih.1 ih.2
      show sQ (q m) < 16 ∧ Q.testBit (sQ (q m)) = true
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

end PEqualNP.Outside.L_lib_30466

theorem PEqualNP.Outside.L_lib_30466 : (
  let N : List (List ℕ) := [[2, 6], [8, 14], [3, 10], [1, 4], [1, 11], [0, 15], [2, 7], [3, 9], [0, 5], [2, 3], [3, 4], [1, 12], [8, 13], [1, 8], [5, 8], [0, 2]]
  ∀ M : List (List ℕ), M.length = 16 →
    (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hl hM
  exact PEqualNP.Outside.L_lib_30466.main M hl hM
