import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30872

def NN : List (List ℕ) := [[1, 11], [2, 12], [3, 4], [4, 5, 17], [5, 6, 17], [13, 14], [7, 8], [8, 15], [9, 10], [10, 16], [0, 1], [1, 2], [2, 3], [6, 7, 14], [6, 7], [8, 9], [0, 10], [13, 14]]

def needy : List ℕ := [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17]

inductive Nd where
  | l : ℕ → Nd
  | n : ℕ → List (ℕ × Nd) → Nd

def pairs : List (ℕ × ℕ × List (ℕ × ℕ)) := [
(112298, 2389, [(8, 2389)]),
(112298, 149845, [(8, 149845)]),
(176810, 85333, [(9, 176810)]),
(111275, 150868, [(10, 150868)]),
(248471, 13672, [(10, 13672)]),
(151594, 76629, [(14, 151594)]),
(176266, 84853, [(15, 176266)]),
(242314, 19829, [(16, 242314)]),
(3, 32764, [(1, 3), (10, 32764)]),
(228095, 34048, [(7, 228095), (10, 34048)]),
(195327, 66816, [(9, 195327), (10, 66816)]),
(13482, 68437, [(7, 13482)]),
(2262, 768, [(7, 2262), (9, 768)]),
(3, 31612, [(1, 3), (9, 31612)]),
(143434, 19893, [(6, 143434)]),
(67671, 29608, [(6, 67671), (9, 29608)]),
(12394, 150933, [(6, 12394)]),
(84015, 9040, [(14, 84015), (9, 9040)]),
(20538, 9024, [(14, 20538), (9, 9024)]),
(116911, 9040, [(15, 116911), (9, 9040)]),
(53434, 9024, [(15, 53434), (9, 9024)]),
(116975, 768, [(15, 116975), (9, 768)]),
(54442, 76629, [(15, 54442)]),
(68183, 30120, [(6, 68183), (10, 30120)]),
(118955, 143188, [(15, 118955), (10, 143188)]),
(13418, 215957, [(6, 13418)]),
(20586, 207765, [(6, 20586)]),
(100951, 21928, [(6, 100951), (10, 21928)]),
(67671, 30632, [(6, 67671), (10, 30632)]),
(51374, 205649, [(15, 51374), (0, 205649)]),
(49326, 207697, [(15, 49326), (11, 207697)]),
(49334, 211785, [(15, 49334), (11, 211785)]),
(51374, 10064, [(15, 51374), (10, 10064)]),
(53434, 10048, [(15, 53434), (10, 10048)]),
(51438, 1792, [(15, 51438), (10, 1792)])]

def D0 : List ℕ := [260092, 258041, 262115, 131015, 130959, 237535, 261695, 228991, 260351, 195071, 261116, 260089, 258035, 237375, 245567, 228607, 195582, 106495]

set_option maxRecDepth 100000 in
def tree : Nd :=
  .n 15 [(65537, .n 9 [(1, .n 10 [(2068, .l 3),
  (4136, .l 4),
  (64, .l 3),
  (128, .n 6 [(67605, .l 23),
  (2, .l 14),
  (4104, .l 14),
  (32, .l 16),
  (512, .l 23),
  (1024, .l 25),
  (8192, .l 14),
  (16384, .l 26),
  (32768, .l 27),
  (131072, .l 14)]),
  (256, .l 3),
  (512, .l 24),
  (8192, .l 4),
  (16384, .l 3),
  (32768, .n 6 [(100885, .n 7 [(215637, .l 9),
  (12330, .l 9),
  (1024, .l 11)]),
  (4106, .l 14),
  (32, .l 16),
  (1024, .l 25),
  (8192, .l 14),
  (16384, .l 26),
  (131072, .l 14)]),
  (65536, .l 10),
  (131072, .l 3)]),
  (163842, .l 2),
  (2052, .n 10 [(2068, .l 3),
  (4136, .l 4),
  (64, .l 3),
  (128, .n 6 [(67605, .l 23),
  (2, .l 14),
  (4104, .l 14),
  (32, .l 16),
  (512, .l 23),
  (1024, .l 25),
  (8192, .l 14),
  (16384, .l 26),
  (32768, .l 27),
  (131072, .l 14)]),
  (256, .l 3),
  (512, .l 24),
  (8192, .l 4),
  (16384, .l 3),
  (32768, .n 6 [(100885, .n 7 [(215637, .l 9),
  (12330, .l 9),
  (1024, .l 11)]),
  (4106, .l 14),
  (32, .l 16),
  (1024, .l 25),
  (8192, .l 14),
  (16384, .l 26),
  (131072, .l 14)]),
  (65536, .l 10),
  (131072, .l 3)]),
  (4136, .l 2),
  (16, .l 19),
  (64, .l 19),
  (128, .l 2),
  (256, .l 19),
  (8192, .l 2),
  (16384, .n 10 [(2068, .l 3),
  (4136, .l 4),
  (64, .l 3),
  (128, .n 6 [(67605, .l 15),
  (2, .l 14),
  (4104, .l 14),
  (32, .l 16),
  (512, .l 23),
  (1024, .l 25),
  (8192, .l 14),
  (16384, .l 26),
  (32768, .l 27),
  (131072, .l 14)]),
  (256, .l 3),
  (512, .l 24),
  (8192, .l 4),
  (16384, .l 3),
  (32768, .n 6 [(67605, .l 15),
  (2, .l 14),
  (4104, .l 14),
  (32, .l 16),
  (33280, .n 7 [(215637, .l 9),
  (12330, .l 9),
  (1024, .l 11)]),
  (1024, .l 25),
  (8192, .l 14),
  (16384, .l 26),
  (131072, .l 14)]),
  (65536, .l 10),
  (131072, .l 3)])]),
  (130, .l 6),
  (4, .n 10 [(2052, .l 3),
  (4136, .l 4),
  (16, .l 3),
  (64, .l 3),
  (128, .n 6 [(67605, .l 23),
  (2, .l 14),
  (4104, .l 14),
  (32, .l 16),
  (512, .l 23),
  (1024, .l 25),
  (8192, .l 14),
  (16384, .l 26),
  (32768, .l 27),
  (131072, .l 14)]),
  (256, .l 3),
  (512, .l 32),
  (8192, .l 4),
  (16384, .l 3),
  (32768, .n 9 [(1, .n 6 [(100885, .n 7 [(215637, .l 9),
  (12330, .l 9),
  (1024, .l 11)]),
  (4106, .l 14),
  (32, .l 16),
  (1024, .l 25),
  (8192, .l 14),
  (16384, .l 26),
  (131072, .l 14)]),
  (163842, .l 2),
  (2052, .n 6 [(100885, .n 7 [(215637, .l 9),
  (12330, .l 9),
  (1024, .l 11)]),
  (4106, .l 14),
  (32, .l 16),
  (1024, .l 25),
  (8192, .l 14),
  (16384, .l 26),
  (131072, .l 14)]),
  (4136, .l 2),
  (16, .l 19),
  (64, .l 19),
  (128, .l 2),
  (256, .l 19),
  (8192, .l 2),
  (16384, .n 6 [(67605, .l 15),
  (2, .l 14),
  (4104, .l 14),
  (32, .l 16),
  (33280, .n 7 [(215637, .l 9),
  (12330, .l 9),
  (1024, .l 11)]),
  (1024, .l 25),
  (8192, .l 14),
  (16384, .l 26),
  (131072, .l 14)])]),
  (65536, .n 9 [(1, .l 10),
  (163842, .l 2),
  (2052, .l 10),
  (4136, .l 2),
  (16, .l 10),
  (64, .l 10),
  (128, .l 2),
  (256, .l 19),
  (8192, .l 2),
  (16384, .l 10)]),
  (131072, .l 3)]),
  (8, .l 6),
  (16, .n 10 [(2068, .l 3),
  (4136, .l 4),
  (64, .l 3),
  (128, .n 6 [(67605, .l 23),
  (2, .l 14),
  (4104, .l 14),
  (32, .l 16),
  (512, .l 23),
  (1024, .l 25),
  (8192, .l 14),
  (16384, .l 26),
  (32768, .l 27),
  (131072, .l 14)]),
  (256, .l 3),
  (512, .l 33),
  (8192, .l 4),
  (16384, .l 3),
  (32768, .n 9 [(1, .n 6 [(100885, .n 7 [(215637, .l 9),
  (12330, .l 9),
  (1024, .l 11)]),
  (4106, .l 14),
  (32, .l 16),
  (1024, .l 25),
  (8192, .l 14),
  (16384, .l 26),
  (131072, .l 14)]),
  (163842, .l 2),
  (2052, .n 6 [(100885, .n 7 [(215637, .l 9),
  (12330, .l 9),
  (1024, .l 11)]),
  (4106, .l 14),
  (32, .l 16),
  (1024, .l 25),
  (8192, .l 14),
  (16384, .l 26),
  (131072, .l 14)]),
  (4136, .l 2),
  (16, .n 6 [(100885, .n 7 [(215637, .l 9),
  (12330, .l 9),
  (1024, .l 11)]),
  (4106, .l 14),
  (32, .l 16),
  (1024, .l 25),
  (8192, .l 14),
  (16384, .l 26),
  (131072, .l 14)]),
  (64, .l 20),
  (128, .l 2),
  (256, .l 20),
  (8192, .l 2),
  (16384, .n 6 [(67605, .l 15),
  (2, .l 14),
  (4104, .l 14),
  (32, .l 16),
  (33280, .n 7 [(215637, .l 9),
  (12330, .l 9),
  (1024, .l 11)]),
  (1024, .l 25),
  (8192, .l 14),
  (16384, .l 26),
  (131072, .l 14)])]),
  (65536, .n 9 [(1, .l 10),
  (163842, .l 2),
  (2052, .l 10),
  (4136, .l 2),
  (16, .l 10),
  (64, .l 10),
  (128, .l 2),
  (256, .l 20),
  (8192, .l 2),
  (16384, .l 10)]),
  (131072, .l 3)]),
  (16416, .l 22),
  (64, .n 10 [(2068, .l 3),
  (4136, .l 4),
  (64, .l 3),
  (128, .n 6 [(67605, .l 23),
  (2, .l 14),
  (4104, .l 14),
  (32, .l 16),
  (512, .l 23),
  (1024, .l 25),
  (8192, .l 14),
  (16384, .l 26),
  (32768, .l 27),
  (131072, .l 14)]),
  (256, .l 3),
  (512, .l 34),
  (8192, .l 4),
  (16384, .l 3),
  (32768, .n 9 [(1, .n 6 [(100885, .n 7 [(215637, .l 9),
  (12330, .l 9),
  (1024, .l 11)]),
  (4106, .l 14),
  (32, .l 16),
  (1024, .l 25),
  (8192, .l 14),
  (16384, .l 26),
  (131072, .l 14)]),
  (163842, .l 2),
  (2052, .n 6 [(100885, .n 7 [(215637, .l 9),
  (12330, .l 9),
  (1024, .l 11)]),
  (4106, .l 14),
  (32, .l 16),
  (1024, .l 25),
  (8192, .l 14),
  (16384, .l 26),
  (131072, .l 14)]),
  (4136, .l 2),
  (16, .n 6 [(100885, .n 7 [(215637, .l 9),
  (12330, .l 9),
  (1024, .l 11)]),
  (4106, .l 14),
  (32, .l 16),
  (1024, .l 25),
  (8192, .l 14),
  (16384, .l 26),
  (131072, .l 14)]),
  (64, .n 6 [(100885, .n 14 [(67589, .l 17),
  (42, .l 5),
  (16, .l 18),
  (42752, .n 7 [(215637, .l 9),
  (12330, .l 9),
  (1024, .l 11)]),
  (4096, .l 5),
  (131072, .l 5)]),
  (4106, .l 14),
  (32, .l 16),
  (1024, .l 25),
  (8192, .l 14),
  (16384, .l 26),
  (131072, .l 14)]),
  (128, .l 2),
  (256, .l 21),
  (8192, .l 2),
  (16384, .n 6 [(67605, .l 15),
  (2, .l 14),
  (4104, .l 14),
  (32, .l 16),
  (33280, .n 7 [(215637, .l 9),
  (12330, .l 9),
  (1024, .l 11)]),
  (1024, .l 25),
  (8192, .l 14),
  (16384, .l 26),
  (131072, .l 14)])]),
  (65536, .n 9 [(1, .l 10),
  (163842, .l 2),
  (2052, .l 10),
  (4136, .l 2),
  (16, .l 10),
  (64, .l 10),
  (128, .l 2),
  (256, .l 21),
  (8192, .l 2),
  (16384, .l 10)]),
  (131072, .l 3)]),
  (1024, .l 22),
  (2048, .n 10 [(2052, .l 3),
  (4136, .l 4),
  (16, .l 3),
  (64, .l 3),
  (128, .n 6 [(67605, .l 23),
  (2, .l 14),
  (4104, .l 14),
  (32, .l 16),
  (512, .l 23),
  (1024, .l 25),
  (8192, .l 14),
  (16384, .l 26),
  (32768, .l 27),
  (131072, .l 14)]),
  (256, .l 3),
  (512, .l 32),
  (8192, .l 4),
  (16384, .l 3),
  (32768, .n 9 [(1, .n 6 [(100885, .n 7 [(215637, .l 9),
  (12330, .l 9),
  (1024, .l 11)]),
  (4106, .l 14),
  (32, .l 16),
  (1024, .l 25),
  (8192, .l 14),
  (16384, .l 26),
  (131072, .l 14)]),
  (163842, .l 2),
  (2052, .n 6 [(100885, .n 7 [(215637, .l 9),
  (12330, .l 9),
  (1024, .l 11)]),
  (4106, .l 14),
  (32, .l 16),
  (1024, .l 25),
  (8192, .l 14),
  (16384, .l 26),
  (131072, .l 14)]),
  (4136, .l 2),
  (16, .l 19),
  (64, .l 19),
  (128, .l 2),
  (256, .l 19),
  (8192, .l 2),
  (16384, .n 6 [(67605, .l 15),
  (2, .l 14),
  (4104, .l 14),
  (32, .l 16),
  (33280, .n 7 [(215637, .l 9),
  (12330, .l 9),
  (1024, .l 11)]),
  (1024, .l 25),
  (8192, .l 14),
  (16384, .l 26),
  (131072, .l 14)])]),
  (65536, .n 9 [(1, .l 10),
  (163842, .l 2),
  (2052, .l 10),
  (4136, .l 2),
  (16, .l 10),
  (64, .l 10),
  (128, .l 2),
  (256, .l 19),
  (8192, .l 2),
  (16384, .l 10)]),
  (131072, .l 3)]),
  (4096, .l 6),
  (139264, .l 6)]

def closedS (rel : List (ℕ × ℕ)) (S : ℕ) : Bool :=
  (List.range 18).all (fun v => !S.testBit v || (NN.getD v []).any (fun w => S.testBit w) ||
    (needy.contains v && rel.contains (v, S)))

def dflt : ℕ × ℕ × List (ℕ × ℕ) := (0, 0, [])

def baseOK (e : ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  closedS e.2.2 e.1 && closedS e.2.2 e.2.1 && e.1.testBit 1 && e.2.1.testBit 8 && (e.1 &&& e.2.1) == 0

theorem base : ∀ i, i < 35 → baseOK (pairs.getD i dflt) = true := by decide +kernel

def leafOK (dom : ℕ → ℕ) (rel : List (ℕ × ℕ)) : Bool :=
  rel.all (fun c => (dom c.1 &&& c.2) == dom c.1)

def upd (dom : ℕ → ℕ) (v ws : ℕ) : ℕ → ℕ :=
  fun u => if u = v then dom v &&& ws else dom u

def cov : List (ℕ × Nd) → ℕ
  | [] => 0
  | c :: cs => c.1 ||| cov cs

def chk : ℕ → (ℕ → ℕ) → Nd → Bool
  | 0, _, _ => false
  | _ + 1, dom, Nd.l i => decide (i < 35) && leafOK dom (pairs.getD i dflt).2.2
  | f + 1, dom, Nd.n v ch => needy.contains v && (dom v &&& cov ch) == dom v &&
        ch.all (fun c => chk f (upd dom v c.1) c.2)

def Works (a : ℕ → ℕ) (S : ℕ) : Prop :=
  ∀ v, v < 18 → S.testBit v = true →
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
theorem cert : chk 9 dom0 tree = true := by decide +kernel

theorem needy_card : ∀ v ∈ needy, ((NN.getD v []).toFinset).card ≤ 2 := by decide

theorem D0spec : ∀ v, v < 18 → ∀ w, w < 18 →
    (D0.getD v 0).testBit w = (decide (w ≠ v) && !((NN.getD v []).contains w)) := by decide +kernel

theorem main (M : List (List ℕ)) (hl : M.length = 18)
    (hM : ∀ v : ℕ, v < 18 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  classical
  have needy_lt : ∀ v ∈ needy, v < 18 := by decide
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
  obtain ⟨i, hP, hQ, h3, h7, hdisj⟩ := chk_sound a 9 dom0 tree cert ha
  set P := (pairs.getD i dflt).1
  set Q := (pairs.getD i dflt).2.1
  have succ : ∀ S : ℕ, Works a S → ∀ v, v < 18 → S.testBit v = true →
      ∃ w ∈ M.getD v [], S.testBit w = true := by
    intro S hS v hv hvS
    rcases hS v hv hvS with ⟨w, hw, hwS⟩ | ⟨hn, haS⟩
    · exact ⟨w, (hM v hv).1 w hw, hwS⟩
    · exact ⟨a v, (ha_mem v hn).1, haS⟩
  let sP : ℕ → ℕ := fun v => if h : ∃ w ∈ M.getD v [], P.testBit w = true then h.choose else 0
  let sQ : ℕ → ℕ := fun v => if h : ∃ w ∈ M.getD v [], Q.testBit w = true then h.choose else 0
  let p : ℕ → ℕ := fun m => Nat.rec 1 (fun _ x => sP x) m
  let q : ℕ → ℕ := fun m => Nat.rec 8 (fun _ x => sQ x) m
  have hpP : ∀ m, p m < 18 ∧ P.testBit (p m) = true := by
    intro m
    induction m with
    | zero => exact ⟨(by decide : 1 < 18), h3⟩
    | succ m ih =>
      have h := succ P hP (p m) ih.1 ih.2
      show sP (p m) < 18 ∧ P.testBit (sP (p m)) = true
      simp only [sP, dif_pos h]
      exact ⟨((hM (p m) ih.1).2.1 _ h.choose_spec.1).1, h.choose_spec.2⟩
  have hqQ : ∀ m, q m < 18 ∧ Q.testBit (q m) = true := by
    intro m
    induction m with
    | zero => exact ⟨(by decide : 8 < 18), h7⟩
    | succ m ih =>
      have h := succ Q hQ (q m) ih.1 ih.2
      show sQ (q m) < 18 ∧ Q.testBit (sQ (q m)) = true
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

end PEqualNP.Outside.L_lib_30872

theorem PEqualNP.Outside.L_lib_30872 : (
  let N : List (List ℕ) := [[1, 11], [2, 12], [3, 4], [4, 5, 17], [5, 6, 17], [13, 14], [7, 8], [8, 15], [9, 10], [10, 16], [0, 1], [1, 2], [2, 3], [6, 7, 14], [6, 7], [8, 9], [0, 10], [13, 14]]
  ∀ M : List (List ℕ), M.length = 18 →
    (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hl hM
  exact PEqualNP.Outside.L_lib_30872.main M hl hM
