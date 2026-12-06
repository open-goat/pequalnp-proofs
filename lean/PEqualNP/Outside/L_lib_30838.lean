import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30838_aux

def base : List (List ℕ) :=
  [[1, 2], [2, 11], [3, 13], [4, 5], [5, 6], [6, 7], [7, 14], [8, 9], [9, 15],
    [10, 17], [0, 18], [2, 12], [2, 3], [3, 4], [7, 8], [9, 16], [9, 10], [0, 10],
    [0, 19], [1, 20], [0, 1]]

-- A mask describes a set of vertices. A requirement at a vertex with no base
-- edge inside its set is that its extra edge must stay inside the set.
def needy (mask : ℕ) : List ℕ :=
  (List.range 21).filter fun v =>
    mask.testBit v && !(base.getD v []).any mask.testBit

def requirements (a b : ℕ) : List (ℕ × ℕ) :=
  (needy a).map (fun v => (v, a)) ++ (needy b).map (fun v => (v, b))

def separated (a b : ℕ) : Bool :=
  a.testBit 4 && b.testBit 8 && ((a &&& b) == 0)

def Fits (d f : ℕ → ℕ) : Prop :=
  ∀ v, (d v).testBit (f v) = true

def restrict (d : ℕ → ℕ) (v mask : ℕ) (inside : Bool) (u : ℕ) : ℕ :=
  if u = v then
    let intersection := d u &&& mask
    if inside then intersection else d u ^^^ intersection
  else d u

lemma fits_restrict {d f : ℕ → ℕ} (hd : Fits d f) {v mask : ℕ} {inside : Bool}
    (h : mask.testBit (f v) = inside) : Fits (restrict d v mask inside) f := by
  intro u
  by_cases huv : u = v
  · subst u
    cases inside <;> simp [restrict, hd v, h]
  · simp [restrict, huv, hd u]

-- A leaf names a pair of sets and checks that all choices still allowed meet
-- their requirements. An internal node splits one row of choices by a mask.
def check (pairs : Array (ℕ × ℕ)) (tree : Array (ℕ ⊕ (ℕ × ℕ × ℕ))) :
    ℕ → ℕ → (ℕ → ℕ) → Bool
  | 0, _, _ => false
  | fuel + 1, i, d =>
    match tree[i]? with
    | none => false
    | some (.inl k) =>
      match pairs[k]? with
      | none => false
      | some (a, b) =>
        separated a b && (requirements a b).all
          (fun (v, mask) => (d v &&& mask) == d v)
    | some (.inr (v, mask, right)) =>
      check pairs tree fuel (i + 1) (restrict d v mask true) &&
        check pairs tree fuel right (restrict d v mask false)

lemma check_sound (pairs : Array (ℕ × ℕ)) (tree : Array (ℕ ⊕ (ℕ × ℕ × ℕ)))
    (f : ℕ → ℕ) (fuel i : ℕ) (d : ℕ → ℕ)
    (hc : check pairs tree fuel i d = true) (hd : Fits d f) :
    ∃ a b : ℕ, separated a b = true ∧
      ∀ r ∈ requirements a b, r.2.testBit (f r.1) = true := by
  induction fuel generalizing i d with
  | zero => simp [check] at hc
  | succ fuel ih =>
    cases ht : tree[i]? with
    | none => simp [check, ht] at hc
    | some node =>
      cases node with
      | inl k =>
        cases hp : pairs[k]? with
        | none => simp [check, ht, hp] at hc
        | some ab =>
          obtain ⟨a, b⟩ := ab
          simp only [check, ht, hp, Bool.and_eq_true] at hc
          refine ⟨a, b, hc.1, ?_⟩
          rintro ⟨v, mask⟩ hr
          have h := List.all_eq_true.mp hc.2 (v, mask) hr
          have he : d v &&& mask = d v := beq_iff_eq.mp h
          have hb := congrArg (fun m : ℕ => m.testBit (f v)) he
          simpa [hd v] using hb
      | inr branch =>
        obtain ⟨v, mask, right⟩ := branch
        simp only [check, ht, Bool.and_eq_true] at hc
        cases he : mask.testBit (f v) with
        | false => exact ih right _ hc.2 (fits_restrict hd he)
        | true => exact ih (i + 1) _ hc.1 (fits_restrict hd he)

def first (v : ℕ) : ℕ := (base.getD v []).getD 0 0
def second (v : ℕ) : ℕ := (base.getD v []).getD 1 0

def initial (v : ℕ) : ℕ :=
  if v < 21 then (2 ^ 21 - 1) ^^^ (2 ^ v ||| 2 ^ first v ||| 2 ^ second v) else 1

lemma extraEdge {a b v : ℕ} (R : List ℕ) (hCard : 3 ≤ R.toFinset.card)
    (hRange : ∀ w ∈ R, w < 21 ∧ w ≠ v) :
    ∃ w ∈ R, w < 21 ∧ w ≠ v ∧ w ≠ a ∧ w ≠ b := by
  by_contra! h
  have hSub : R.toFinset ⊆ {a, b} := by
    intro w hw
    have hwR := List.mem_toFinset.mp hw
    have hr := hRange w hwR
    by_cases ha : w = a
    · simp [ha]
    · have hb := h w hwR hr.1 hr.2 ha
      simp [hb]
  have hle := Finset.card_le_card hSub
  have hu : ({a, b} : Finset ℕ).card ≤ 2 := by
    simpa using Finset.card_insert_le a ({b} : Finset ℕ)
  omega

lemma chooseEdges (M : List (List ℕ))
    (hM : ∀ v < 21, (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card) :
    ∃ f : ℕ → ℕ, Fits initial f ∧ ∀ v < 21, f v ∈ M.getD v [] := by
  have he (v : ℕ) :
      ∃ w, (initial v).testBit w = true ∧ (v < 21 → w ∈ M.getD v []) := by
    by_cases hv : v < 21
    · obtain ⟨w, hw, hlt, hne, ha, hb⟩ := extraEdge
        (a := first v) (b := second v) (M.getD v []) (hM v hv).2 (hM v hv).1
      refine ⟨w, ?_, fun _ => hw⟩
      rw [initial, ite_eq_left hv, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
      simp [hlt, Ne.symm hne, Ne.symm ha, Ne.symm hb]
    · exact ⟨0, by simp [initial, hv], fun hn => (hv hn).elim⟩
  choose f hf hm using he
  exact ⟨f, hf, hm⟩

def vertices (mask : ℕ) : Finset ℕ :=
  (Finset.range 21).filter fun v => mask.testBit v = true

lemma closed (M : List (List ℕ))
    (hBase : ∀ v < 21, ∀ w ∈ base.getD v [], w ∈ M.getD v [])
    (hRange : ∀ v < 21, ∀ w ∈ M.getD v [], w < 21)
    (f : ℕ → ℕ) (hf : ∀ v < 21, f v ∈ M.getD v [])
    (mask : ℕ) (hmask : ∀ v ∈ needy mask, mask.testBit (f v) = true) :
    ∀ v ∈ vertices mask, ∃ w ∈ vertices mask, w ∈ M.getD v [] := by
  intro v hv
  have ⟨hvRange, hvMask⟩ : v < 21 ∧ mask.testBit v = true := by
    simpa [vertices] using hv
  by_cases h : (base.getD v []).any mask.testBit = true
  · obtain ⟨w, hw, hbit⟩ := List.any_eq_true.mp h
    have hwM := hBase v hvRange w hw
    exact ⟨w, by simp [vertices, hRange v hvRange w hwM, hbit], hwM⟩
  · have hnone : (base.getD v []).any mask.testBit = false := Bool.eq_false_iff.mpr h
    have hvneedy : v ∈ needy mask := by
      rw [needy, List.mem_filter]
      refine ⟨List.mem_range.mpr hvRange, ?_⟩
      rw [hvMask, hnone]
      rfl
    have hwM := hf v hvRange
    exact ⟨f v, by simp [vertices, hRange v hvRange (f v) hwM, hmask v hvneedy], hwM⟩

lemma walkOfClosed (M : List (List ℕ)) (S : Finset ℕ) {s : ℕ} (hs : s ∈ S)
    (hS : ∀ v ∈ S, ∃ w ∈ S, w ∈ M.getD v []) :
    ∃ p : ℕ → ℕ, p 0 = s ∧ (∀ i, p i ∈ S) ∧
      ∀ i, p (i + 1) ∈ M.getD (p i) [] := by
  classical
  let next (v : {v : ℕ // v ∈ S}) : {w : ℕ // w ∈ S} :=
    ⟨Classical.choose (hS v.1 v.2), (Classical.choose_spec (hS v.1 v.2)).1⟩
  let walk : ℕ → {v : ℕ // v ∈ S} := Nat.rec ⟨s, hs⟩ (fun _ v => next v)
  refine ⟨fun i => (walk i).1, rfl, fun i => (walk i).2, fun i => ?_⟩
  exact (Classical.choose_spec (hS (walk i).1 (walk i).2)).2

lemma walksOfMasks (M : List (List ℕ)) {a b : ℕ}
    (hab : separated a b = true)
    (ha : ∀ v ∈ vertices a, ∃ w ∈ vertices a, w ∈ M.getD v [])
    (hb : ∀ v ∈ vertices b, ∃ w ∈ vertices b, w ∈ M.getD v []) :
    ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  simp only [separated, Bool.and_eq_true, beq_iff_eq] at hab
  have h4 : 4 ∈ vertices a := by simp [vertices, hab.1.1]
  have h8 : 8 ∈ vertices b := by simp [vertices, hab.1.2]
  obtain ⟨p, hp, hpa, hpe⟩ := walkOfClosed M _ h4 ha
  obtain ⟨q, hq, hqb, hqe⟩ := walkOfClosed M _ h8 hb
  refine ⟨p, q, hp, hq, fun i => ⟨hpe i, hqe i⟩, ?_⟩
  intro i j hij
  have hpa' : a.testBit (p i) = true := (Finset.mem_filter.mp (hpa i)).2
  have hqb' : b.testBit (p i) = true := by
    rw [hij]
    exact (Finset.mem_filter.mp (hqb j)).2
  have hzero := congrArg (fun m : ℕ => m.testBit (p i)) hab.2
  simp [hpa', hqb'] at hzero

-- The candidate pairs of disjoint vertex sets, represented as masks.
def pairs : Array (ℕ × ℕ) :=
  List.toArray [
    (139989, 1957162), (1192637, 904514), (1204821, 892330), (1982143, 115008),
    (1718975, 378176), (16624, 2080527), (1948927, 148224), (24700, 2072451),
    (1196789, 900362), (1210961, 886190), (24696, 2072455), (48, 2097103),
    (1204437, 892714), (1981695, 115456), (145983, 1951168), (1073877, 1023274),
    (2079999, 17152), (1204985, 892166), (162558, 1934593), (30846, 2066305),
    (16504, 2080647), (1866879, 230272), (8244, 2088907), (1187893, 909258),
    (139837, 1957314), (8957, 2088194), (146161, 1950990), (1850559, 246592),
    (1188405, 908746), (1965298, 131853), (123989, 1973162), (1961042, 136109),
    (1965146, 132005), (910422, 1186729), (1958994, 138157), (1961044, 136107),
    (1056821, 1040330), (8949, 2088202), (369916, 1727235), (1981118, 116033),
    (1989338, 107813), (156372, 1940779), (1850431, 246720), (892122, 1205029),
    (908410, 1188741), (801522, 1295629), (131769, 1965382), (1729276, 367875),
    (1956950, 140201), (1710778, 386373), (1975036, 122115), (1965308, 131843),
    (24663, 2072488), (2059351, 37800), (156757, 1940394), (255061, 1842090),
    (531130, 1566021), (1302613, 794538), (385109, 1712042), (1826901, 270250),
    (1858266, 238885), (1942780, 154371), (133819, 1963332), (932594, 1164557),
    (1957112, 140039), (1955066, 142085), (908402, 1188749), (1965138, 132013),
    (1863764, 233387), (278206, 1818945), (112895, 1984256), (516341, 1580810),
    (107772, 1989379), (1302781, 794370), (1997394, 99757), (131801, 1965350),
    (653567, 1443584), (1947903, 149248), (4280, 2092871)
  ]

-- A branch gives a vertex, a mask, and the index of the outside branch.
-- The inside branch is the next entry. A leaf gives an index in pairs.
def caseTree : Array (ℕ ⊕ (ℕ × ℕ × ℕ)) :=
  List.toArray [
    .inr (5, 1957130, 2), .inl 0, .inr (11, 902466, 4), .inl 1,
    .inr (14, 1188437, 6), .inl 2, .inr (16, 49472, 8), .inl 3,
    .inr (18, 116032, 10), .inl 4, .inr (5, 16, 12), .inl 11,
    .inr (20, 902592, 14), .inl 14, .inr (12, 1953218, 16), .inl 24,
    .inr (3, 908738, 18), .inl 28, .inr (7, 16496, 20), .inl 5,
    .inr (9, 16640, 22), .inl 16, .inr (13, 1180549, 24), .inl 44,
    .inr (14, 40, 132), .inr (12, 2068355, 27), .inl 7, .inr (2, 2072451, 29),
    .inl 10, .inr (3, 900354, 31), .inl 8, .inr (0, 2066304, 33),
    .inl 19, .inr (13, 2072455, 35), .inl 20, .inr (17, 99200, 37),
    .inl 21, .inr (13, 32, 71), .inr (7, 891994, 40), .inl 43,
    .inr (5, 892682, 42), .inl 12, .inr (9, 114944, 44), .inl 13,
    .inr (3, 909250, 46), .inl 23, .inr (9, 801010, 48), .inl 45,
    .inr (9, 1857754, 50), .inl 60, .inr (5, 1023242, 52), .inl 15,
    .inr (3, 1040322, 54), .inl 36, .inr (3, 2088194, 56), .inl 37,
    .inr (7, 1965170, 58), .inl 29, .inr (17, 1858266, 60), .inl 40,
    .inr (0, 116032, 62), .inl 39, .inr (17, 801522, 64), .inl 63,
    .inr (5, 1940747, 66), .inl 41, .inr (3, 2088899, 68), .inl 22,
    .inr (0, 146160, 70), .inl 26, .inl 75, .inr (0, 131768, 73),
    .inl 46, .inr (17, 1579706, 75), .inl 49, .inr (9, 530618, 77),
    .inl 56, .inr (7, 4152, 79), .inl 78, .inr (17, 16448, 109),
    .inr (7, 1850431, 82), .inl 27, .inr (5, 1940747, 84), .inl 41,
    .inr (5, 1850399, 86), .inl 42, .inr (7, 98304, 100), .inr (17, 17152, 89),
    .inl 6, .inr (3, 131845, 91), .inl 29, .inr (0, 146160, 93),
    .inl 26, .inr (9, 8437, 95), .inl 37, .inr (13, 1196837, 97),
    .inl 43, .inr (9, 801010, 99), .inl 45, .inl 63,
    .inr (5, 892682, 102), .inl 12, .inr (9, 114944, 104), .inl 13,
    .inr (9, 1073365, 106), .inl 15, .inr (3, 909250, 108), .inl 23,
    .inl 45, .inr (0, 116032, 111), .inl 39, .inr (3, 1950982, 113),
    .inl 26, .inr (5, 8212, 115), .inl 22, .inr (7, 1965170, 117),
    .inl 29, .inr (5, 892682, 119), .inl 12, .inr (9, 114944, 121),
    .inl 13, .inr (3, 909250, 123), .inl 23, .inr (9, 801010, 125),
    .inl 45, .inr (5, 1023242, 127), .inl 15, .inr (3, 1040322, 129),
    .inl 36, .inr (17, 25300, 131), .inl 41, .inl 63,
    .inr (2, 132001, 134), .inl 32, .inr (0, 140200, 136), .inl 48,
    .inr (12, 904306, 138), .inl 66, .inr (12, 1961042, 140), .inl 67,
    .inr (14, 6144, 146), .inr (0, 1210960, 143), .inl 9, .inr (17, 31486, 145),
    .inl 18, .inl 19, .inr (11, 1958994, 148), .inl 31,
    .inr (0, 1186728, 150), .inl 33, .inr (1, 1958992, 152), .inl 34,
    .inr (0, 16464, 378), .inr (2, 892162, 155), .inl 17, .inr (3, 900354, 157),
    .inl 8, .inr (5, 512, 237), .inr (7, 1204309, 160), .inl 12,
    .inr (17, 17152, 162), .inl 6, .inr (13, 1196837, 164), .inl 43,
    .inr (0, 131768, 166), .inl 46, .inr (17, 1850046, 168), .inl 39,
    .inr (7, 1850431, 170), .inl 27, .inr (18, 107772, 172), .inl 38,
    .inr (20, 894204, 174), .inl 61, .inr (14, 8279, 176), .inl 52,
    .inr (20, 912468, 178), .inl 35, .inr (10, 106748, 180), .inl 72,
    .inr (20, 4096, 188), .inr (1, 131841, 183), .inl 51, .inr (13, 1955140, 185),
    .inl 62, .inr (13, 131847, 187), .inl 64, .inl 65,
    .inr (16, 47359, 190), .inl 70, .inr (17, 64, 224), .inr (12, 363779, 193),
    .inl 47, .inr (3, 1164549, 195), .inl 63, .inr (14, 1981010, 197),
    .inl 74, .inr (9, 1841578, 199), .inl 55, .inr (9, 8277, 213),
    .inr (12, 2084098, 202), .inl 25, .inr (3, 2088194, 204), .inl 37,
    .inr (16, 1237245, 206), .inl 73, .inr (10, 148224, 208), .inl 77,
    .inr (16, 450805, 210), .inl 71, .inr (18, 16062, 212), .inl 69,
    .inl 76, .inr (14, 140373, 215), .inl 54, .inr (16, 1237077, 217),
    .inl 57, .inr (10, 148224, 219), .inl 77, .inr (16, 319573, 221),
    .inl 58, .inr (18, 8106, 223), .inl 59, .inl 76,
    .inr (14, 1850495, 226), .inl 21, .inr (9, 1841578, 228), .inl 55,
    .inr (16, 1237077, 230), .inl 57, .inr (10, 148224, 232), .inl 77,
    .inr (16, 319573, 234), .inl 58, .inr (18, 8106, 236), .inl 59,
    .inl 76, .inr (3, 909250, 239), .inl 23, .inr (5, 8197, 277),
    .inr (3, 1040322, 242), .inl 36, .inr (17, 115648, 244), .inl 42,
    .inr (0, 116032, 246), .inl 39, .inr (3, 1950982, 248), .inl 26,
    .inr (5, 8212, 250), .inl 22, .inr (17, 25300, 252), .inl 41,
    .inr (14, 107605, 254), .inl 30, .inr (13, 1957190, 256), .inl 46,
    .inr (17, 1858266, 258), .inl 40, .inr (7, 891994, 260), .inl 43,
    .inr (9, 114944, 262), .inl 13, .inr (9, 37288, 264), .inl 53,
    .inr (9, 1857754, 266), .inl 60, .inr (12, 2084098, 268), .inl 25,
    .inr (12, 928498, 270), .inl 63, .inr (20, 680700, 272), .inl 47,
    .inr (14, 8279, 274), .inl 52, .inr (20, 912468, 276), .inl 35,
    .inl 68, .inr (9, 1073365, 279), .inl 15, .inr (14, 140373, 281),
    .inl 54, .inr (14, 98304, 323), .inr (17, 1842090, 284), .inl 30,
    .inr (20, 912468, 286), .inl 35, .inr (9, 1841578, 288), .inl 55,
    .inr (7, 1981567, 290), .inl 13, .inr (17, 17152, 292), .inl 6,
    .inr (18, 107772, 294), .inl 38, .inr (13, 1196837, 296), .inl 43,
    .inr (0, 131768, 298), .inl 46, .inr (17, 1850046, 300), .inl 39,
    .inr (16, 1237077, 302), .inl 57, .inr (20, 894204, 304), .inl 61,
    .inr (10, 106748, 306), .inl 72, .inr (10, 148224, 308), .inl 77,
    .inr (16, 319573, 310), .inl 58, .inr (20, 4096, 318), .inr (1, 131841, 313),
    .inl 51, .inr (13, 1955140, 315), .inl 62, .inr (13, 131847, 317),
    .inl 64, .inl 65, .inr (16, 47359, 320), .inl 70,
    .inr (18, 8106, 322), .inl 59, .inl 76, .inr (17, 99200, 325),
    .inl 21, .inr (9, 37288, 327), .inl 53, .inr (9, 65536, 357),
    .inr (7, 1981567, 330), .inl 13, .inr (17, 17152, 332), .inl 6,
    .inr (18, 107772, 334), .inl 38, .inr (13, 1196837, 336), .inl 43,
    .inr (0, 131768, 338), .inl 46, .inr (17, 1850046, 340), .inl 39,
    .inr (20, 894204, 342), .inl 61, .inr (14, 8279, 344), .inl 52,
    .inr (20, 912468, 346), .inl 35, .inr (20, 815188, 348), .inl 68,
    .inr (12, 363779, 350), .inl 47, .inr (3, 1164549, 352), .inl 63,
    .inr (16, 47359, 354), .inl 70, .inr (10, 106748, 356), .inl 72,
    .inl 74, .inr (12, 797426, 359), .inl 45, .inr (13, 230693, 361),
    .inl 60, .inr (0, 131768, 363), .inl 46, .inr (17, 1850046, 365),
    .inl 39, .inr (7, 1850431, 367), .inl 27, .inr (12, 1993298, 369),
    .inl 74, .inr (20, 680700, 371), .inl 47, .inr (14, 8279, 373),
    .inl 52, .inr (20, 912468, 375), .inl 35, .inr (13, 1955140, 377),
    .inl 62, .inl 68, .inr (17, 31486, 380), .inl 18,
    .inr (14, 14462, 382), .inl 19, .inr (20, 912468, 384), .inl 35,
    .inr (17, 98560, 428), .inr (14, 1850495, 387), .inl 21, .inr (7, 1850431, 389),
    .inl 27, .inr (17, 1842090, 391), .inl 30, .inr (5, 1850399, 393),
    .inl 42, .inr (9, 1841578, 395), .inl 55, .inr (16, 1237077, 397),
    .inl 57, .inr (7, 98304, 423), .inr (18, 107772, 400), .inl 38,
    .inr (13, 1196837, 402), .inl 43, .inr (20, 894204, 404), .inl 61,
    .inr (10, 106748, 406), .inl 72, .inr (10, 148224, 408), .inl 77,
    .inr (16, 319573, 410), .inl 58, .inr (20, 4096, 418), .inr (1, 131841, 413),
    .inl 51, .inr (13, 1955140, 415), .inl 62, .inr (13, 131847, 417),
    .inl 64, .inl 65, .inr (16, 47359, 420), .inl 70,
    .inr (18, 8106, 422), .inl 59, .inl 76, .inr (5, 892682, 425),
    .inl 12, .inr (9, 114944, 427), .inl 13, .inl 15,
    .inr (14, 107605, 430), .inl 30, .inr (0, 116032, 432), .inl 39,
    .inr (9, 37288, 434), .inl 53, .inr (20, 815188, 436), .inl 68,
    .inr (12, 118019, 438), .inl 50, .inl 74
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma allCovered : check pairs caseTree 51 0 initial = true := by
  rfl

end PEqualNP.Outside.L_lib_30838_aux

open PEqualNP.Outside.L_lib_30838_aux

theorem PEqualNP.Outside.L_lib_30838 :
  let N : List (List ℕ) := [[1, 2], [2, 11], [3, 13], [4, 5], [5, 6], [6, 7], [7, 14], [8, 9], [9, 15], [10, 17], [0, 18], [2, 12], [2, 3], [3, 4], [7, 8], [9, 16], [9, 10], [0, 10], [0, 19], [1, 20], [0, 1]]
  ∀ M : List (List ℕ), M.length = 21 →
    (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  intro M _ hM
  obtain ⟨f, hf, hExtra⟩ := chooseEdges M (fun v hv => (hM v hv).2)
  obtain ⟨a, b, hab, hReq⟩ := check_sound pairs caseTree f 51 0 initial allCovered hf
  have hBase : ∀ v < 21, ∀ w ∈ base.getD v [], w ∈ M.getD v [] :=
    fun v hv => (hM v hv).1
  have hRange : ∀ v < 21, ∀ w ∈ M.getD v [], w < 21 :=
    fun v hv w hw => ((hM v hv).2.1 w hw).1
  refine walksOfMasks M hab
    (closed M hBase hRange f hExtra a ?_) (closed M hBase hRange f hExtra b ?_)
  · intro v hv
    exact hReq (v, a) (List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
  · intro v hv
    exact hReq (v, b) (List.mem_append_right _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
