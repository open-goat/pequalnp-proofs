import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29469

def NN : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [0, 18], [0, 1]]

def needy : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]

inductive Nd where
  | l : ℕ → Nd
  | n : ℕ → List (ℕ × Nd) → Nd

def pairs : List (ℕ × ℕ × List (ℕ × ℕ)) := [
(262145, 262142, [(0, 262145), (17, 262142)]),
(131073, 393214, [(0, 131073)]),
(174753, 349526, [(0, 174753)]),
(174593, 349674, [(0, 174593)]),
(174721, 349546, [(0, 174721)]),
(174753, 349530, [(0, 174753)]),
(174761, 349526, [(0, 174761)]),
(3, 524284, [(1, 3), (18, 524284)]),
(5, 524282, [(2, 5)]),
(131077, 393210, [(2, 131077)]),
(174757, 349530, [(2, 174757)]),
(174725, 349546, [(2, 174725)]),
(174597, 349674, [(2, 174597)]),
(174769, 349510, [(0, 174769), (2, 349510)]),
(13, 524274, [(3, 13), (1, 524274)]),
(21, 524266, [(4, 21)]),
(131093, 393194, [(4, 131093)]),
(163861, 355178, [(4, 163861)]),
(174741, 349546, [(4, 174741)]),
(53, 524234, [(5, 53), (3, 524234)]),
(174773, 349506, [(1, 349506)]),
(174765, 349522, [(1, 349522)]),
(29, 436962, [(4, 29), (1, 436962)]),
(174773, 349514, [(3, 349514)]),
(174733, 349554, [(3, 174733), (1, 349554)]),
(45, 436930, [(5, 45), (1, 436930)]),
(524207, 80, [(6, 80)]),
(524183, 104, [(4, 524183), (6, 104)]),
(436867, 124, [(1, 436867), (6, 124)]),
(524191, 96, [(4, 524191), (6, 96)]),
(524063, 224, [(4, 524063), (7, 224)]),
(524055, 232, [(4, 524055), (7, 232)]),
(524075, 212, [(5, 524075), (7, 212)]),
(523907, 380, [(1, 523907), (8, 380)]),
(174723, 376, [(1, 174723), (8, 376)]),
(174755, 344, [(1, 174755), (8, 344)]),
(523435, 852, [(7, 523435), (9, 852)]),
(349463, 744, [(4, 349463), (9, 744)]),
(523551, 736, [(4, 523551), (9, 736)]),
(523543, 744, [(4, 523543), (9, 744)]),
(522883, 1404, [(1, 522883), (10, 1404)]),
(174723, 1400, [(1, 174723), (10, 1400)]),
(174755, 1368, [(1, 174755), (10, 1368)]),
(520875, 3412, [(9, 520875), (11, 3412)]),
(349463, 2792, [(4, 349463), (11, 2792)]),
(521503, 2784, [(4, 521503), (11, 2784)]),
(521495, 2792, [(4, 521495), (11, 2792)]),
(518787, 5500, [(1, 518787), (12, 5500)]),
(174723, 5496, [(1, 174723), (12, 5496)]),
(174755, 5464, [(1, 174755), (12, 5464)]),
(510635, 13652, [(11, 510635), (13, 13652)]),
(349463, 10984, [(4, 349463), (13, 10984)]),
(513311, 10976, [(4, 513311), (13, 10976)]),
(513303, 10984, [(4, 513303), (13, 10984)]),
(502403, 21884, [(1, 502403), (14, 21884)]),
(174723, 21880, [(1, 174723), (14, 21880)]),
(174755, 21848, [(1, 174755), (14, 21848)]),
(469675, 54608, [(13, 469675), (15, 54608)]),
(349463, 43752, [(4, 349463), (15, 43752)]),
(480535, 43752, [(4, 480535), (15, 43752)]),
(469675, 54612, [(13, 469675), (15, 54612)]),
(436927, 87360, [(16, 87360)]),
(174763, 87376, [(16, 87376)]),
(436867, 87420, [(1, 436867), (16, 87420)]),
(174723, 87416, [(1, 174723), (16, 87416)]),
(174755, 87384, [(1, 174755), (16, 87384)]),
(305855, 218432, [(15, 305855), (17, 218432)]),
(344065, 180222, [(0, 344065), (17, 180222)]),
(349185, 175102, [(0, 349185), (17, 175102)]),
(349441, 174846, [(0, 349441), (17, 174846)]),
(349463, 174824, [(4, 349463), (17, 174824)]),
(305835, 218448, [(15, 305835), (17, 218448)]),
(305835, 218452, [(15, 305835), (17, 218452)]),
(262149, 218458, [(2, 262149), (17, 218458)]),
(327685, 185690, [(2, 327685), (17, 185690)]),
(344069, 177498, [(2, 344069), (17, 177498)]),
(348165, 175450, [(2, 348165), (17, 175450)]),
(349189, 174938, [(2, 349189), (17, 174938)]),
(349445, 174786, [(2, 349445), (1, 174786), (17, 174786)]),
(327701, 185706, [(4, 327701), (17, 185706)]),
(344085, 177514, [(4, 344085), (17, 177514)]),
(348181, 175466, [(4, 348181), (17, 175466)]),
(349205, 174954, [(4, 349205), (17, 174954)]),
(349461, 174786, [(4, 349461), (1, 174786), (17, 174786)]),
(262197, 262082, [(5, 262197), (1, 262082), (17, 262082)]),
(327733, 196546, [(5, 327733), (1, 196546), (17, 196546)]),
(344117, 180162, [(5, 344117), (1, 180162), (17, 180162)]),
(348213, 176066, [(5, 348213), (1, 176066), (17, 176066)]),
(349237, 175042, [(5, 349237), (1, 175042), (17, 175042)]),
(349493, 174786, [(5, 349493), (1, 174786), (17, 174786)]),
(262167, 488, [(4, 262167), (8, 488)]),
(262167, 1512, [(4, 262167), (10, 1512)]),
(522519, 1768, [(4, 522519), (8, 522519), (10, 1768)]),
(262167, 5608, [(4, 262167), (12, 5608)]),
(517399, 6888, [(4, 517399), (10, 517399), (12, 6888)]),
(434199, 7488, [(4, 434199), (12, 7488)]),
(262167, 27624, [(4, 262167), (14, 27624)]),
(496919, 27368, [(4, 496919), (12, 496919), (14, 27368)]),
(499735, 23872, [(4, 499735), (14, 23872)]),
(426007, 30016, [(4, 426007), (14, 30016)]),
(262167, 109544, [(4, 262167), (16, 109544)]),
(414999, 109288, [(4, 414999), (14, 414999), (16, 109288)]),
(434199, 89408, [(4, 434199), (16, 89408)]),
(426007, 95552, [(4, 426007), (16, 95552)]),
(393239, 120128, [(4, 393239), (16, 120128)]),
(23, 524264, [(4, 23), (18, 524264)]),
(174723, 349564, [(1, 174723), (18, 349564)])]

def D0 : List ℕ := [524280, 524273, 524259, 524231, 524175, 524063, 523839, 523391, 522495, 520703, 517119, 509951, 495615, 466943, 409599, 294911, 65535, 131070, 262140]

set_option maxRecDepth 100000 in
def tree : Nd :=
  .n 0 [(262144, .l 0),
  (262136, .n 0 [(131072, .l 1),
  (131064, .n 0 [(32768, .l 2),
  (98296, .n 0 [(8192, .l 2),
  (90104, .n 0 [(2048, .l 2),
  (88056, .n 0 [(512, .l 3),
  (87544, .n 0 [(128, .l 4),
  (87416, .n 0 [(32, .l 5),
  (87384, .n 0 [(8, .l 6),
  (87376, .n 1 [(1, .l 7),
  (524272, .n 2 [(1, .l 8),
  (524258, .n 2 [(131072, .l 9),
  (393186, .n 2 [(32768, .l 10),
  (360418, .n 2 [(8192, .l 10),
  (352226, .n 2 [(2048, .l 11),
  (350178, .n 2 [(512, .l 12),
  (349666, .n 2 [(128, .l 11),
  (349538, .n 2 [(32, .l 10),
  (349506, .n 0 [(16, .l 13),
  (87360, .n 3 [(5, .l 14),
  (524226, .n 4 [(5, .l 15),
  (524170, .n 4 [(131072, .l 16),
  (393098, .n 4 [(32768, .l 17),
  (360330, .n 4 [(8192, .l 18),
  (352138, .n 4 [(2048, .l 18),
  (350090, .n 4 [(512, .l 18),
  (349578, .n 4 [(128, .l 18),
  (349450, .n 5 [(21, .l 19),
  (524042, .n 1 [(349504, .l 20),
  (174768, .n 1 [(16, .l 21),
  (174752, .n 4 [(8, .l 22),
  (349442, .n 3 [(349506, .l 23),
  (174720, .n 1 [(32, .l 24),
  (174720, .n 5 [(8, .l 25),
  (524034, .n 6 [(16, .l 26),
  (523823, .n 6 [(8, .l 27),
  (523815, .n 6 [(4, .l 28),
  (523811, .n 6 [(32, .l 29),
  (523779, .n 7 [(96, .l 30),
  (523295, .n 7 [(8, .l 31),
  (523287, .n 7 [(20, .l 32),
  (523267, .n 8 [(84, .l 33),
  (522411, .n 8 [(32, .l 34),
  (522379, .n 8 [(8, .l 35),
  (522371, .n 9 [(340, .l 36),
  (520363, .n 9 [(128, .l 37),
  (520235, .n 9 [(32, .l 38),
  (520203, .n 9 [(8, .l 39),
  (520195, .n 10 [(340, .l 40),
  (516779, .n 10 [(32, .l 41),
  (516747, .n 10 [(8, .l 42),
  (516739, .n 11 [(1364, .l 43),
  (508587, .n 11 [(640, .l 44),
  (507947, .n 11 [(32, .l 45),
  (507915, .n 11 [(8, .l 46),
  (507907, .n 12 [(1364, .l 47),
  (494251, .n 12 [(32, .l 48),
  (494219, .n 12 [(8, .l 49),
  (494211, .n 13 [(5460, .l 50),
  (461483, .n 13 [(2688, .l 51),
  (458795, .n 13 [(32, .l 52),
  (458763, .n 13 [(8, .l 53),
  (458755, .n 14 [(5460, .l 54),
  (404139, .n 14 [(32, .l 55),
  (404107, .n 14 [(8, .l 56),
  (404099, .n 15 [(21840, .l 57),
  (273071, .n 15 [(10912, .l 58),
  (262159, .n 15 [(8, .l 59),
  (262151, .n 15 [(4, .l 60),
  (262147, .n 16 [(21824, .l 61),
  (43711, .n 16 [(16, .l 62),
  (43695, .n 16 [(4, .l 63),
  (43691, .n 16 [(32, .l 64),
  (43659, .n 16 [(8, .l 65),
  (43651, .n 17 [(87360, .l 66),
  (43710, .n 0 [(81920, .l 67),
  (5440, .n 0 [(5120, .l 68),
  (320, .n 0 [(256, .l 69),
  (64, .n 17 [(43680, .l 70),
  (30, .n 17 [(8, .l 70),
  (22, .n 17 [(16, .l 71),
  (6, .n 17 [(4, .l 72),
  (2, .n 2 [(262144, .l 73),
  (87362, .n 2 [(65536, .l 74),
  (21826, .n 2 [(16384, .l 75),
  (5442, .n 2 [(4096, .l 76),
  (1346, .n 2 [(1024, .l 77),
  (322, .n 2 [(256, .l 78),
  (66, .n 4 [(327680, .l 79),
  (21762, .n 4 [(16384, .l 80),
  (5378, .n 4 [(4096, .l 81),
  (1282, .n 4 [(1024, .l 82),
  (258, .n 4 [(256, .l 83),
  (2, .n 5 [(262144, .l 84),
  (261890, .n 5 [(65536, .l 85),
  (196354, .n 5 [(16384, .l 86),
  (179970, .n 5 [(4096, .l 87),
  (175874, .n 5 [(1024, .l 88),
  (174850, .n 5 [(256, .l 89),
  (174594, .n 8 [(128, .l 90),
  (522243, .n 10 [(128, .l 91),
  (516611, .n 10 [(512, .l 92),
  (516099, .n 12 [(128, .l 93),
  (494083, .n 12 [(512, .l 94),
  (493571, .n 12 [(2048, .l 95),
  (491523, .n 14 [(128, .l 96),
  (403971, .n 14 [(512, .l 97),
  (403459, .n 14 [(2048, .l 98),
  (401411, .n 14 [(8192, .l 99),
  (393219, .n 16 [(128, .l 100),
  (43523, .n 16 [(512, .l 101),
  (43011, .n 16 [(2048, .l 102),
  (40963, .n 16 [(8192, .l 103),
  (32771, .n 16 [(32768, .l 104),
  (3, .n 18 [(174784, .l 105),
  (87356, .l 106)])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])])]

def closedS (rel : List (ℕ × ℕ)) (S : ℕ) : Bool :=
  (List.range 19).all (fun v => !S.testBit v || (NN.getD v []).any (fun w => S.testBit w) ||
    (needy.contains v && rel.contains (v, S)))

def dflt : ℕ × ℕ × List (ℕ × ℕ) := (0, 0, [])

def baseOK (e : ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  closedS e.2.2 e.1 && closedS e.2.2 e.2.1 && e.1.testBit 0 && e.2.1.testBit 6 && (e.1 &&& e.2.1) == 0

theorem base : ∀ i, i < 107 → baseOK (pairs.getD i dflt) = true := by decide +kernel

def leafOK (dom : ℕ → ℕ) (rel : List (ℕ × ℕ)) : Bool :=
  rel.all (fun c => (dom c.1 &&& c.2) == dom c.1)

def upd (dom : ℕ → ℕ) (v ws : ℕ) : ℕ → ℕ :=
  fun u => if u = v then dom v &&& ws else dom u

def cov : List (ℕ × Nd) → ℕ
  | [] => 0
  | c :: cs => c.1 ||| cov cs

def chk : ℕ → (ℕ → ℕ) → Nd → Bool
  | 0, _, _ => false
  | _ + 1, dom, Nd.l i => decide (i < 107) && leafOK dom (pairs.getD i dflt).2.2
  | f + 1, dom, Nd.n v ch => needy.contains v && (dom v &&& cov ch) == dom v &&
        ch.all (fun c => chk f (upd dom v c.1) c.2)

def Works (a : ℕ → ℕ) (S : ℕ) : Prop :=
  ∀ v, v < 19 → S.testBit v = true →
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
      (pairs.getD i dflt).1.testBit 0 = true ∧ (pairs.getD i dflt).2.1.testBit 6 = true ∧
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
theorem cert : chk 118 dom0 tree = true := by decide +kernel

theorem needy_card : ∀ v ∈ needy, ((NN.getD v []).toFinset).card ≤ 2 := by decide

theorem D0spec : ∀ v, v < 19 → ∀ w, w < 19 →
    (D0.getD v 0).testBit w = (decide (w ≠ v) && !((NN.getD v []).contains w)) := by decide +kernel

theorem main (M : List (List ℕ)) (hl : M.length = 19)
    (hM : ∀ v : ℕ, v < 19 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  classical
  have needy_lt : ∀ v ∈ needy, v < 19 := by decide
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
  obtain ⟨i, hP, hQ, h3, h7, hdisj⟩ := chk_sound a 118 dom0 tree cert ha
  set P := (pairs.getD i dflt).1
  set Q := (pairs.getD i dflt).2.1
  have succ : ∀ S : ℕ, Works a S → ∀ v, v < 19 → S.testBit v = true →
      ∃ w ∈ M.getD v [], S.testBit w = true := by
    intro S hS v hv hvS
    rcases hS v hv hvS with ⟨w, hw, hwS⟩ | ⟨hn, haS⟩
    · exact ⟨w, (hM v hv).1 w hw, hwS⟩
    · exact ⟨a v, (ha_mem v hn).1, haS⟩
  let sP : ℕ → ℕ := fun v => if h : ∃ w ∈ M.getD v [], P.testBit w = true then h.choose else 0
  let sQ : ℕ → ℕ := fun v => if h : ∃ w ∈ M.getD v [], Q.testBit w = true then h.choose else 0
  let p : ℕ → ℕ := fun m => Nat.rec 0 (fun _ x => sP x) m
  let q : ℕ → ℕ := fun m => Nat.rec 6 (fun _ x => sQ x) m
  have hpP : ∀ m, p m < 19 ∧ P.testBit (p m) = true := by
    intro m
    induction m with
    | zero => exact ⟨(by decide : 0 < 19), h3⟩
    | succ m ih =>
      have h := succ P hP (p m) ih.1 ih.2
      show sP (p m) < 19 ∧ P.testBit (sP (p m)) = true
      simp only [sP, dif_pos h]
      exact ⟨((hM (p m) ih.1).2.1 _ h.choose_spec.1).1, h.choose_spec.2⟩
  have hqQ : ∀ m, q m < 19 ∧ Q.testBit (q m) = true := by
    intro m
    induction m with
    | zero => exact ⟨(by decide : 6 < 19), h7⟩
    | succ m ih =>
      have h := succ Q hQ (q m) ih.1 ih.2
      show sQ (q m) < 19 ∧ Q.testBit (sQ (q m)) = true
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

end PEqualNP.Outside.L_lib_29469

theorem PEqualNP.Outside.L_lib_29469 : (
  let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [0, 18], [0, 1]]
  ∀ M : List (List ℕ), M.length = 19 →
    (∀ v : ℕ, v < 19 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 19 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hl hM
  exact PEqualNP.Outside.L_lib_29469.main M hl hM
