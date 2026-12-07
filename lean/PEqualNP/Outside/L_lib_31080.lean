import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31080

def NN : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [20, 21], [21, 22], [22, 23], [23, 24], [24, 25], [25, 26], [26, 27], [27, 28], [28, 29], [29, 30], [30, 31], [31, 32], [32, 33], [33, 34], [34, 35], [0, 35], [0, 1]]

def needy : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]

inductive Nd where
  | l : ℕ → ℕ → Nd
  | n : ℕ → ℕ → Nd → Nd → Nd
  | r : Nd

def NNL : List (ℕ × List ℕ) := [(0, [1, 2]), (1, [2, 3]), (2, [3, 4]), (3, [4, 5]), (4, [5, 6]), (5, [6, 7]), (6, [7, 8]), (7, [8, 9]), (8, [9, 10]), (9, [10, 11]), (10, [11, 12]), (11, [12, 13]), (12, [13, 14]), (13, [14, 15]), (14, [15, 16]), (15, [16, 17]), (16, [17, 18]), (17, [18, 19]), (18, [19, 20]), (19, [20, 21]), (20, [21, 22]), (21, [22, 23]), (22, [23, 24]), (23, [24, 25]), (24, [25, 26]), (25, [26, 27]), (26, [27, 28]), (27, [28, 29]), (28, [29, 30]), (29, [30, 31]), (30, [31, 32]), (31, [32, 33]), (32, [33, 34]), (33, [34, 35]), (34, [0, 35]), (35, [0, 1])]

def D0 : List ℕ := [68719476728, 68719476721, 68719476707, 68719476679, 68719476623, 68719476511, 68719476287, 68719475839, 68719474943, 68719473151, 68719469567, 68719462399, 68719448063, 68719419391, 68719362047, 68719247359, 68719017983, 68718559231, 68717641727, 68715806719, 68712136703, 68704796671, 68690116607, 68660756479, 68602036223, 68484595711, 68249714687, 67779952639, 66840428543, 64961380351, 61203283967, 53687091199, 38654705663, 8589934591, 17179869182, 34359738364]

def F : ℕ := 68719476735

theorem NNL_mem : ∀ v, v < 36 → (v, NN.getD v []) ∈ NNL := by decide +kernel

def relOK (dom : List ℕ) (S : ℕ) : Bool :=
  NNL.all (fun c => !S.testBit c.1 || c.2.any (fun w => S.testBit w) ||
    (needy.contains c.1 && (dom.getD c.1 0 &&& S) == dom.getD c.1 0))

def leafOK (dom : List ℕ) (P Q : ℕ) : Bool :=
  relOK dom P && relOK dom Q && P.testBit 0 && Q.testBit 8 && (P &&& Q) == 0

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
  ∀ v, v < 36 → S.testBit v = true →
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

theorem needy_lt0 : ∀ v ∈ needy, v < 36 := by decide

def Good (dom : List ℕ) : Prop :=
  ∀ a : ℕ → ℕ, (∀ v ∈ needy, (dom.getD v 0).testBit (a v) = true) →
    ∃ P Q : ℕ, Works a P ∧ Works a Q ∧
      P.testBit 0 = true ∧ Q.testBit 8 = true ∧ (P &&& Q) = 0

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
    chk refs dom t = true → dom.length = 36 → (∀ v ∈ needy, (dom.getD v 0).testBit (a v) = true) →
    ∃ P Q : ℕ, Works a P ∧ Works a Q ∧
      P.testBit 0 = true ∧ Q.testBit 8 = true ∧ (P &&& Q) = 0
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

theorem D0spec : ∀ v, v < 36 → ∀ w, w < 36 →
    (D0.getD v 0).testBit w = (decide (w ≠ v) && !((NN.getD v []).contains w)) := by decide +kernel


def D2 : List ℕ := [F, F, F, F, 661, F, F, F, F, 68719473387, F, 68719463147, F, 68719422187, F, 68719258347, F, 68718602987, F, 68715981547, F, 68705495787, F, 68663552747, F, 68495780587, F, 67824691947, F, 65140337387, F, 54402919147, F, F, 34359737706, F]

set_option maxRecDepth 100000 in
def t2 : Nd :=
  (.n 27 22593317505 (.l 22727535253 45991941482) (.n 9 17179869184 (.l 22906491541 45812985194) (.n 9
 4294967296 (.l 22906491541 45812985194) (.n 9 1073741824 (.l 22906491541 45812985194) (.n 9 268435456 (.l
 22817014421 45812987242) (.n 9 67108864 (.l 22906491541 45812985194) (.n 9 16777216 (.l 22906491541
 45812985194) (.n 9 4194304 (.l 22906491541 45812985194) (.n 9 1376256 (.l 22906491541 45812985194) (.n 9 16384
 (.l 22906491541 45812985194) (.n 9 4096 (.l 22906491541 45812985194) (.n 11 22906471041 (.l 22906489493
 45812987242) (.n 11 16384 (.l 22906489493 45812987242) (.n 13 22900902529 (.l 22906481301 45812995434) (.n 13
 4194304 (.l 22906481301 45812995434) (.n 13 1048576 (.l 22906481301 45812995434) (.n 13 327680 (.l 22906481301
 45812995434) (.n 15 22906415745 (.l 22906448533 45813028202) (.n 17 22900943489 (.l 22906317461 45813159274)
 (.n 17 4194304 (.l 22906317461 45813159274) (.n 17 1048576 (.l 22906317461 45813159274) (.n 19 22901074561 (.l
 22905793173 45813683562) (.n 19 4194304 (.l 22905793173 45813683562) (.n 21 17179869184 (.l 22903696021
 45815780714) (.n 21 4294967296 (.l 22903696021 45815780714) (.n 21 1073741824 (.l 22903696021 45815780714) (.n
 21 268435456 (.l 22903696021 45815780714) (.n 21 67108864 (.l 22903696021 45815780714) (.n 21 16777216 (.l
 22903696021 45815780714) (.n 23 17179869184 (.l 22895307413 45824169322) (.n 23 4294967296 (.l 22895307413
 45824169322) (.n 23 1073741824 (.l 22895307413 45824169322) (.n 23 268435456 (.l 22895307413 45824169322) (.n
 23 67108864 (.l 22895307413 45824169322) (.n 25 17179869184 (.l 22861752981 45857723754) (.n 25 4294967296 (.l
 22861752981 45857723754) (.n 25 1073741824 (.l 22861752981 45857723754) (.n 25 268435456 (.l 22861752981
 45857723754) (.n 25 536870912 (.l 23130188437 45320852842) (.n 29 178956929 (.l 22190664341 46528812394) (.n
 29 17179869184 (.l 22190664341 46528812394) (.n 29 4294967296 (.l 22190664341 46528812394) (.n 25 2147483648
 (.l 23667059349 43710240106) (.n 27 2147483648 (.l 23801277077 43844457834) (.n 31 715827841 (.l 20043180693
 48676296042) (.n 31 17179869184 (.l 20043180693 48676296042) (.n 25 8589934592 (.l 25814542997 37267789162)
 (.n 27 8589934592 (.l 25948760725 37402006890) (.n 29 8589934592 (.l 26485631637 37938877802) (.n 34
 8589934592 (.l 37223049963 31496426752) (.n 34 2147483648 (.l 35075566315 33643910400) (.n 34 536870912 (.l
 34538695403 32033297664) (.n 34 134217728 (.l 34404477675 31630644480) (.n 34 33554432 (.l 45779430123
 22940046592) (.n 34 8388608 (.l 45804595947 22914880768) (.n 34 2097152 (.l 45810887403 22908589312) (.n 34
 2048 (.l 45812982507 22906494208) (.n 34 8192 (.l 45812976363 22906500352) (.n 34 524288 (.l 45812460267
 22907016448) (.n 34 131072 (.l 45812853483 22906623232) (.n 34 32768 (.l 45812951787 22906524928) (.l
 45812984469 22906492266))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c2 : chk [] D2 t2 = true := by decide +kernel

theorem g2 : Good D2 := fun a ha => chk_sound a [] refs_nil t2 D2 c2 (by decide) ha

def D3 : List ℕ := [F, F, F, F, F, F, 45812984405, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 45099952879, F, F, F, F, F, F, F, F, F, F, F, F, 22914880938, F]

set_option maxRecDepth 100000 in
def t3 : Nd :=
  (.n 34 8388608 (.l 45099952879 23267202304) (.l 45812984405 22906492330))

set_option maxRecDepth 100000 in
theorem c3 : chk [] D3 t3 = true := by decide +kernel

theorem g3 : Good D3 := fun a ha => chk_sound a [] refs_nil t3 D3 c3 (by decide) ha

def D4 : List ℕ := [F, F, F, F, F, F, 45812984405, F, F, F, F, 34359741099, F, F, F, F, F, F, F, F, F, 45099952879, F, F, F, F, F, F, F, F, F, F, F, F, 34359735562, F]

set_option maxRecDepth 100000 in
def t4 : Nd :=
  (.n 34 10 .r (.l 34359741099 34359735552))

set_option maxRecDepth 100000 in
theorem c4 : chk [D3] D4 t4 = true := by decide +kernel

theorem g4 : Good D4 := fun a ha => chk_sound a [D3] (refs_cons g3 refs_nil) t4 D4 c4 (by decide) ha

def D8 : List ℕ := [F, F, F, 48676296010, F, F, 30064771157, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 55118837674, F, F, F, F]

set_option maxRecDepth 100000 in
def t8 : Nd :=
  (.n 31 17179869184 (.l 20043180725 48676296010) (.l 30064771157 37938968490))

set_option maxRecDepth 100000 in
theorem c8 : chk [] D8 t8 = true := by decide +kernel

theorem g8 : Good D8 := fun a ha => chk_sound a [] refs_nil t8 D8 c8 (by decide) ha

def D7 : List ℕ := [F, F, F, 48676296010, F, F, 30064771157, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 55834492843, F, F, F, F]

set_option maxRecDepth 100000 in
def t7 : Nd :=
  (.n 31 715827745 (.l 2863311541 48676296010) .r)

set_option maxRecDepth 100000 in
theorem c7 : chk [D8] D7 t7 = true := by decide +kernel

theorem g7 : Good D7 := fun a ha => chk_sound a [D8] (refs_cons g8 refs_nil) t7 D7 c7 (by decide) ha

def D11 : List ℕ := [F, F, F, F, F, F, 8589934679, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 20043180799, F, 8589934679, F, 68003648936]

set_option maxRecDepth 100000 in
def t11 : Nd :=
  (.n 35 8589934592 (.l 20043180799 48676295936) (.l 8589934679 59413714344))

set_option maxRecDepth 100000 in
theorem c11 : chk [] D11 t11 = true := by decide +kernel

theorem g11 : Good D11 := fun a ha => chk_sound a [] refs_nil t11 D11 c11 (by decide) ha

def D10 : List ℕ := [F, F, F, F, F, F, 8589934679, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 20043180799, F, 8589934679, F, 67287908264]

set_option maxRecDepth 100000 in
def t10 : Nd :=
  (.n 35 8589934592 .r (.l 8589934679 58697973672))

set_option maxRecDepth 100000 in
theorem c10 : chk [D11] D10 t10 = true := by decide +kernel

theorem g10 : Good D10 := fun a ha => chk_sound a [D11] (refs_cons g11 refs_nil) t10 D10 c10 (by decide) ha

def D9 : List ℕ := [F, F, F, 58697886602, F, F, 8589934677, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 20043180799, F, 8589934711, F, 67287908264]

set_option maxRecDepth 100000 in
def t9 : Nd :=
  (.n 33 32 (.l 8589934709 58697886602) .r)

set_option maxRecDepth 100000 in
theorem c9 : chk [D10] D9 t9 = true := by decide +kernel

theorem g9 : Good D9 := fun a ha => chk_sound a [D10] (refs_cons g10 refs_nil) t9 D9 c9 (by decide) ha

def D6 : List ℕ := [F, 58697886626, F, 67287821194, F, F, 8589934677, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 20043180715, F, 8589934719, F, 67287908264]

set_option maxRecDepth 100000 in
def t6 : Nd :=
  (.n 33 8 (.l 8589934685 58697886626) (.n 3 8589934850 .r .r))

set_option maxRecDepth 100000 in
theorem c6 : chk [D7, D9] D6 t6 = true := by decide +kernel

theorem g6 : Good D6 := fun a ha => chk_sound a [D7, D9] (refs_cons g7 (refs_cons g9 refs_nil)) t6 D6 c6 (by decide) ha

def D5 : List ℕ := [F, 58697886626, F, 67287821194, F, F, 8589934685, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 20043180715, F, 8589934719, F, 67287908264]

set_option maxRecDepth 100000 in
def t5 : Nd :=
  (.n 6 8 (.l 93 58697886626) .r)

set_option maxRecDepth 100000 in
theorem c5 : chk [D6] D5 t5 = true := by decide +kernel

theorem g5 : Good D5 := fun a ha => chk_sound a [D6] (refs_cons g6 refs_nil) t5 D5 c5 (by decide) ha

def D17 : List ℕ := [F, F, F, 48676296010, F, F, 32212254805, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 43668387754, F, 55834492843, F, F, F, F]

set_option maxRecDepth 100000 in
def t17 : Nd :=
  (.n 6 2147483648 (.l 25048383573 43668387754) .r)

set_option maxRecDepth 100000 in
theorem c17 : chk [D7] D17 t17 = true := by decide +kernel

theorem g17 : Good D17 := fun a ha => chk_sound a [D7] (refs_cons g7 refs_nil) t17 D17 c17 (by decide) ha

def D16 : List ℕ := [F, F, F, 44381328714, F, F, 32212254805, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 65145847723, F, 55834492843, F, F, F, F]

set_option maxRecDepth 100000 in
def t16 : Nd :=
  (.n 29 178956833 (.l 715827893 46528812362) (.n 29 17179869184 (.l 17895697077 46528812362) (.n 29 4294967296
 (.l 22190664373 46528812362) .r)))

set_option maxRecDepth 100000 in
theorem c16 : chk [D17] D16 t16 = true := by decide +kernel

theorem g16 : Good D16 := fun a ha => chk_sound a [D17] (refs_cons g17 refs_nil) t16 D16 c16 (by decide) ha

def D15 : List ℕ := [F, F, F, 44381328714, F, F, 32749125717, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 45320852906, F, 65145847723, F, 55834492843, F, F, F, F]

set_option maxRecDepth 100000 in
def t15 : Nd :=
  (.n 6 536870912 (.l 23353884757 45320852906) .r)

set_option maxRecDepth 100000 in
theorem c15 : chk [D16] D15 t15 = true := by decide +kernel

theorem g15 : Good D15 := fun a ha => chk_sound a [D16] (refs_cons g16 refs_nil) t15 D15 c15 (by decide) ha

def D14 : List ℕ := [F, F, F, 43307586890, F, F, 32749125717, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 67914170283, F, 65145847723, F, 55834492843, F, F, F, F]

set_option maxRecDepth 100000 in
def t14 : Nd :=
  (.n 27 44739105 (.l 178956981 45991941450) (.n 27 17179869184 (.l 17358826165 45991941450) (.n 27 4294967296
 (.l 21653793461 45991941450) (.n 27 1073741824 (.l 22727535285 45991941450) .r))))

set_option maxRecDepth 100000 in
theorem c14 : chk [D15] D14 t14 = true := by decide +kernel

theorem g14 : Good D14 := fun a ha => chk_sound a [D15] (refs_cons g15 refs_nil) t14 D14 c14 (by decide) ha

def D13 : List ℕ := [F, F, F, 43307586890, F, F, 32883343445, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 45689951658, F, 67914170283, F, 65145847723, F, 55834492843, F, F, F, F]

set_option maxRecDepth 100000 in
def t13 : Nd :=
  (.n 6 134217728 (.l 23018340437 45689951658) .r)

set_option maxRecDepth 100000 in
theorem c13 : chk [D14] D13 t13 = true := by decide +kernel

theorem g13 : Good D13 := fun a ha => chk_sound a [D14] (refs_cons g14 refs_nil) t13 D13 c13 (by decide) ha

def D12 : List ℕ := [F, F, F, 43039151434, F, F, 32883343445, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 68518150059, F, 67914170283, F, 65145847723, F, 55834492843, F, F, F, F]

set_option maxRecDepth 100000 in
def t12 : Nd :=
  (.n 25 11184673 (.l 44739253 45857723722) (.n 25 17179869184 (.l 17224608437 45857723722) (.n 25 4294967296
 (.l 21519575733 45857723722) (.n 25 1073741824 (.l 22593317557 45857723722) (.n 25 268435456 (.l 22861753013
 45857723722) .r)))))

set_option maxRecDepth 100000 in
theorem c12 : chk [D13] D12 t12 = true := by decide +kernel

theorem g12 : Good D12 := fun a ha => chk_sound a [D13] (refs_cons g13 refs_nil) t12 D12 c12 (by decide) ha

def D18 : List ℕ := [F, F, F, F, F, F, 19998441559, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 22861753045, F, F, F, F, F, 19998441559, F, F, F, 51518461352]

set_option maxRecDepth 100000 in
def t18 : Nd :=
  (.n 35 11408506880 (.l 22861753045 45857723648) (.l 19998441559 48699889064))

set_option maxRecDepth 100000 in
theorem c18 : chk [] D18 t18 = true := by decide +kernel

theorem g18 : Good D18 := fun a ha => chk_sound a [] refs_nil t18 D18 c18 (by decide) ha

def D20 : List ℕ := [F, 1610612739, F, F, F, F, 27917287509, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 28096244480, F, F, 61919112107, F, 6442450945, F, 28096244480, F]

set_option maxRecDepth 100000 in
def t20 : Nd :=
  (.n 30 1 (.l 1610612739 28096244480) (.n 6 2147483648 (.l 6442451029 61919112106) (.n 32 1 (.l 5905580035
 28096244648) (.l 25769803861 41696974250))))

set_option maxRecDepth 100000 in
theorem c20 : chk [] D20 t20 = true := by decide +kernel

theorem g20 : Good D20 := fun a ha => chk_sound a [] refs_nil t20 D20 c20 (by decide) ha

def D21 : List ℕ := [F, 35791394114, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 30780598973, F, 54402919085, F, F, F, F]

set_option maxRecDepth 100000 in
def t21 : Nd :=
  (.n 31 34359738368 (.l 30780598973 37938877762) (.l 20043180717 48676296002))

set_option maxRecDepth 100000 in
theorem c21 : chk [] D21 t21 = true := by decide +kernel

theorem g21 : Good D21 := fun a ha => chk_sound a [] refs_nil t21 D21 c21 (by decide) ha

def D22 : List ℕ := [F, F, F, F, F, 40087715903, 45812285525, F, F, F, F, F, F, F, F, 28630362944, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 40087715903, F, 34357030314, F]

set_option maxRecDepth 100000 in
def t22 : Nd :=
  (.n 34 11450449920 (.l 40087715903 28630362944) (.l 45812285525 22906580394))

set_option maxRecDepth 100000 in
theorem c22 : chk [] D22 t22 = true := by decide +kernel

theorem g22 : Good D22 := fun a ha => chk_sound a [] refs_nil t22 D22 c22 (by decide) ha

def D23 : List ℕ := [F, 45812985202, F, F, F, F, 93, F, F, 685, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t23 : Nd :=
  (.n 1 32 (.l 93 45812984738) (.l 685 45812985170))

set_option maxRecDepth 100000 in
theorem c23 : chk [] D23 t23 = true := by decide +kernel

theorem g23 : Good D23 := fun a ha => chk_sound a [] refs_nil t23 D23 c23 (by decide) ha

def D19 : List ℕ := [F, 45812984818, F, 45810189194, F, 45634027818, 11453245513, F, F, 68719473419, F, 68719464363, F, 68719423403, F, 68719258539, F, 68718690219, F, 68716068779, F, 68705517483, F, 68664950699, F, 68501372843, F, 67824692139, F, 65140337323, 61919112107, 54402919083, 41518016523, 11453246187, 28633114890, 67287908264]

set_option maxRecDepth 100000 in
def t19 : Nd :=
  (.n 11 22906143361 (.l 22906489557 45812987178) (.n 9 22548578305 (.l 22906491605 45812985130) (.n 9 335544320
 (.l 22906471125 45812995370) (.n 9 16777216 (.l 22906471125 45812995370) (.n 9 4194304 (.l 22906471125
 45812995370) (.n 9 1048576 (.l 22906471125 45812995370) (.n 9 262144 (.l 22906491605 45812985130) (.n 9 65536
 (.l 22906491605 45812985130) (.n 9 16384 (.l 22906491605 45812985130) (.n 9 4096 (.l 22906491605 45812985130)
 (.n 6 2048 (.l 22906494037 45812982698) (.n 11 262144 (.l 22906489557 45812987178) (.n 11 65536 (.l
 22906489557 45812987178) (.n 11 16384 (.l 22906489557 45812987178) (.n 6 8192 (.l 22906499157 45812977066) (.n
 9 8192 (.l 22906499797 45812976938) (.n 13 22900902529 (.l 22906481365 45812995370) (.n 13 5505024 (.l
 22906481365 45812995370) (.n 13 65536 (.l 22906481365 45812995370) (.n 6 32768 (.l 22906519637 45812954538)
 (.n 9 32768 (.l 22906520277 45812952362) (.n 15 22906153601 (.l 22906448597 45813028138) (.n 15 262144 (.l
 22906448597 45813028138) (.n 6 131072 (.l 22906601557 45812864426) (.n 9 131072 (.l 22906602197 45812864298)
 (.n 17 22884166273 (.l 22906317525 45813159210) (.n 17 16777216 (.l 22906317525 45813159210) (.n 17 4194304
 (.l 22906317525 45813159210) (.n 17 1048576 (.l 22906317525 45813159210) (.n 6 524288 (.l 22906929237
 45812503978) (.n 9 524288 (.l 22906929877 45812503850) (.n 15 524288 (.l 22906710741 45812503850) (.n 19
 22901074561 (.l 22905793237 45813683498) (.n 19 4194304 (.l 22905793237 45813683498) (.n 6 2097152 (.l
 22908239957 45811062186) (.n 9 2097152 (.l 22908240597 45811062058) (.n 15 2097152 (.l 22907235029
 45810930986) (.n 21 22884821633 (.l 22903696085 45815780650) (.n 21 16777216 (.l 22903696085 45815780650) (.n
 6 8388608 (.l 22913482837 45805295018) (.n 9 8388608 (.l 22914859733 45804606762) (.n 23 22551374465 (.l
 22895307477 45824169258) (.n 23 268435456 (.l 22895307477 45824169258) (.n 23 67108864 (.l 22895307477
 45824169258) (.n 6 33554432 (.l 22934454357 45780129194) (.n 9 33554432 (.l 22934454997 45782226218) (.n 25
 22828198529 (.l 22861753045 45857723690) (.n 6 134217728 (.l 23018340437 45681563050) (.n 9 134217728 (.l
 23018341077 45681562922) (.n 27 22593317505 (.l 22727535317 45991941418) (.n 6 536870912 (.l 23353884757
 45320852906) (.n 15 32 (.l 33733345373 43936) (.n 27 32 (.l 29326573661 178957216) (.n 29 128 (.l 27917287517
 894784928) (.n 29 32 (.l 27917287517 894784928) (.n 29 2048 (.l 27917287517 894786816) (.n 29 40960 (.l
 27917287517 894825728) (.n 29 131072 (.l 27917287517 894915840) (.n 29 524288 (.l 27917287517 895309056) (.n
 29 2097152 (.l 27917287517 896881920) (.n 29 8388608 (.l 27917287517 903173376) (.n 29 33554432 (.l
 27917287517 928339200) (.n 29 134217728 (.l 27917287517 1029002496) (.n 29 512 (.l 27917287517 894785440) (.n
 32 134217728 (.l 62277025899 5905579904) (.n 32 33554432 (.l 62277025899 5771362176) (.n 32 8388608 (.l
 62277025899 5737807744) (.n 32 2097152 (.l 62277025899 5729419136) (.n 32 524288 (.l 62277025899 5727321984)
 (.n 32 131072 (.l 62277025899 5726797696) (.n 32 32768 (.l 62277025899 5726666624) (.n 32 8192 (.l 62277025899
 5726633856) (.n 32 536870912 (.l 62277025899 6442450816) (.n 32 2048 (.l 62277025899 5726625664) (.n 34
 536870912 (.l 45097156715 23622276352) (.n 34 134217728 (.l 45097156715 23622276352) (.n 34 8192 (.l
 45097156715 23622317312) (.n 34 131072 (.l 45097156715 23622276352) (.n 34 524288 (.l 45097156715 23622276352)
 (.n 34 2097152 (.l 45097156715 23622276352) (.n 34 8388608 (.l 45097156715 23622276352) (.n 34 33554432 (.l
 45097156715 23622276352) (.n 34 32768 (.l 45097156715 23622309120) (.n 34 2048 (.l 45097156715 23622319360)
 (.n 6 2147483648 (.n 27 10 (.l 24964497493 34538695594) (.n 27 34359738368 (.l 29259464789 34538695594) (.n 29
 34359738378 (.l 24696062037 35254523306) (.n 29 8589934592 (.l 24696062037 43844457898) (.n 1 45097156864 (.l
 22190664429 46528812290) (.n 1 64 (.l 22190664365 46528812370) (.n 1 16 (.l 22190664365 46528812370) (.n 3
 8589934592 .r (.n 3 34359738368 .r (.n 5 34359738368 (.l 22190664405 46528812330) (.n 3 2147483906 (.l
 22190664437 46528812298) (.n 5 8589934592 (.l 22190664405 46528812330) (.n 1 32 (.l 22190664333 46528812386)
 (.n 5 2147483906 (.l 22190664405 46528812330) (.n 1 178956928 (.l 22011707437 46618291074) (.n 32 8 (.l
 62992853589 5726623146) (.n 32 34359738370 (.l 28633115221 40086361514) (.n 34 10 (.l 45812984405 22906492330)
 .r)))))))))))))))))) (.n 31 160 (.l 25769803869 3042268576) (.n 32 2147483648 (.l 60129542251 8589934464) (.n
 34 2147483648 (.l 42949673067 25053975808) (.n 6 8589934592 (.n 33 2863311360 (.l 11453246037 57266230698) (.n
 15 34359738378 (.l 31585861717 34359782314) (.n 29 2 (.l 31138512981 35254523306) (.n 29 34359738368 (.l
 31138512981 35254523306) (.n 31 8 (.l 31138512981 37402006954) (.n 31 2 (.l 31138512981 37402006954) (.n 31
 34359738368 (.l 31138512981 37402006954) (.n 1 42949673216 (.l 20043180781 48676295938) (.n 1 64 .r (.n 1 16
 (.l 20043180717 48676296018) (.n 33 8 .r (.n 5 34359738368 .r (.n 3 8589934850 .r (.n 33 32 .r (.n 5 8 .r (.n
 5 8589934850 (.l 20043180757 48676295978) (.n 33 128 (.l 20043180599 14316557696) .r))))))))))))))))) (.n 1
 37223049472 (.l 22906491997 45812984738) (.n 1 160 (.l 93 57266230690) (.n 1 512 (.l 93 45812984738) (.n 9 8
 .r (.n 3 8388608 (.l 22909288461 45634028402) (.n 3 33554432 (.l 22917677069 45634028402) (.n 3 134217728 (.l
 22995970061 45634028370) (.n 27 8 (.l 21653793453 46528812370) (.n 3 536870912 (.l 23085449229 45276113906)
 (.n 5 536870912 (.l 23085449269 45276113802) (.n 29 9 (.l 17895697069 48676296018) (.n 29 17179869184 (.l
 17895697069 48676296018) (.n 29 4294967296 (.l 22190664405 46528812330) (.n 3 2147483648 (.l 23622320141
 43665501010) (.n 5 2147483648 (.l 23622320181 43844458442) (.n 31 17179869193 (.l 20043180717 48676296018) (.n
 1 8589934592 (.l 22906491997 45812984738) (.n 3 8589934592 (.l 25769803789 37223050066) (.n 5 8589934592 (.l
 25769803829 37223050186) (.n 33 2863311489 (.l 11453246165 57266230570) (.n 33 40 (.l 11453246125 57266230610)
 (.n 3 34359738368 (.l 34359738381 11453246290) (.n 5 34359738368 (.l 34359738421 11453246410) (.n 34
 8589934592 (.l 37223049911 31496426816) (.l 45812984533
 22906492202))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c19 : chk [D16, D20, D21, D6, D22, D7, D9, D10, D23] D19 t19 = true := by decide +kernel

theorem g19 : Good D19 := fun a ha => chk_sound a [D16, D20, D21, D6, D22, D7, D9, D10, D23] (refs_cons g16 (refs_cons g20 (refs_cons g21 (refs_cons g6 (refs_cons g22 (refs_cons g7 (refs_cons g9 (refs_cons g10 (refs_cons g23 refs_nil))))))))) t19 D19 c19 (by decide) ha

def D25 : List ℕ := [F, F, F, F, F, F, 22892511319, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 22903696085, F, 22892511319, F, F, F, F, F, F, F, F, F, F, F, 45835354024]

set_option maxRecDepth 100000 in
def t25 : Nd :=
  (.n 35 11450449920 (.l 22903696085 45815780608) (.l 22892511319 45826965416))

set_option maxRecDepth 100000 in
theorem c25 : chk [] D25 t25 = true := by decide +kernel

theorem g25 : Good D25 := fun a ha => chk_sound a [] refs_nil t25 D25 c25 (by decide) ha

def D26 : List ℕ := [F, F, F, F, F, F, 22902997079, F, F, F, F, F, F, F, F, F, F, F, F, 22905793237, F, 22902997079, F, F, F, F, F, F, F, F, F, F, F, F, F, 45818576808]

set_option maxRecDepth 100000 in
def t26 : Nd :=
  (.n 35 11452547072 (.l 22905793237 45813683456) (.l 22902997079 45816479656))

set_option maxRecDepth 100000 in
theorem c26 : chk [] D26 t26 = true := by decide +kernel

theorem g26 : Good D26 := fun a ha => chk_sound a [] refs_nil t26 D26 c26 (by decide) ha

def D27 : List ℕ := [F, 34359738370, F, F, F, F, 45812983901, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 34359737770, F]

set_option maxRecDepth 100000 in
def t27 : Nd :=
  (.n 6 8 (.l 21474836589 46528812418) (.n 34 11453245448 (.l 34359738371 34359672152) (.l 45812983893
 22906492330)))

set_option maxRecDepth 100000 in
theorem c27 : chk [] D27 t27 = true := by decide +kernel

theorem g27 : Good D27 := fun a ha => chk_sound a [] refs_nil t27 D27 c27 (by decide) ha

def D29 : List ℕ := [F, 34359738706, F, F, F, 22906503213, F, F, F, F, F, F, F, 45812951898, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t29 : Nd :=
  (.n 13 8 (.l 10925 57266230610) (.l 22906503213 45812951890))

set_option maxRecDepth 100000 in
theorem c29 : chk [] D29 t29 = true := by decide +kernel

theorem g29 : Good D29 := fun a ha => chk_sound a [] refs_nil t29 D29 c29 (by decide) ha

def D28 : List ℕ := [F, 338, F, F, F, 178955048, F, 32928080047, F, F, F, 68719463291, F, 68719422459, F, 68719258619, F, 68718603259, F, 68715981819, F, 68705496059, F, 68663553019, F, 68495785899, F, 67869431594, F, 65498251179, F, 54671354795, F, F, 34359738154, F]

set_option maxRecDepth 100000 in
def t28 : Nd :=
  (.n 11 22817013801 (.l 22817016493 45812987218) (.n 7 40 (.l 173 45812988754) (.n 13 22817016489 (.l
 22817024685 45812995410) (.n 15 10921 (.l 43693 45813028178) (.n 31 715827753 (.l 2863311533 48676296018) (.n
 34 2 (.l 45812984493 22906492242) (.n 7 2 (.l 215 34359738152) (.n 11 67108864 (.l 22906473133 45813003602)
 (.n 11 16777216 (.l 22900902573 45812995410) (.n 11 4194304 (.l 22906473133 45812995410) (.n 11 1048576 (.l
 22906473133 45812995410) (.n 11 262144 (.l 22906473133 45812995410) (.n 11 65536 (.l 22906473133 45812995410)
 (.n 11 16384 (.l 22906489517 45812987218) (.n 5 8192 (.l 22906495021 45812976466) (.n 13 67108864 (.l
 22884133549 45813028178) (.n 13 16777216 (.l 22900910765 45813028178) (.n 13 4194304 (.l 22905105069
 45813028178) (.n 7 8192 (.l 22906499245 45812976466) (.n 13 1048576 (.l 22906153645 45813028178) (.n 13 262144
 (.l 22906415789 45813028178) (.n 13 65536 (.l 22906481325 45812995410) (.n 5 32768 .r (.n 15 22548578304 (.l
 22548621997 45813159250) (.n 15 268435456 (.l 22817057453 45813159250) (.n 15 67108864 (.l 22884166317
 45813159250) (.n 15 16777216 (.l 22900943533 45813159250) (.n 15 4194304 (.l 22905137837 45813159250) (.n 7
 32768 (.l 22906519725 45812951890) (.n 15 1048576 (.l 22906186413 45813159250) (.n 15 262144 (.l 22906448557
 45813028178) (.n 5 131072 (.l 22906535981 45812853586) (.n 17 22548621993 (.l 22548753069 45813683538) (.n 17
 268435456 (.l 22817188525 45813683538) (.n 17 67108864 (.l 22884297389 45813683538) (.n 17 16777216 (.l
 22901074605 45813683538) (.n 17 4194304 (.l 22905268909 45813683538) (.n 17 1048576 (.l 22906317485
 45813159250) (.n 5 524288 (.l 22906667053 45812460370) (.n 7 131072 (.l 22906601645 45812853586) (.n 7 524288
 (.l 22906929325 45812504402) (.n 19 174761 (.l 699053 57266230610) (.n 21 22884821673 (.l 22886918829
 45815780690) (.n 19 17179869184 (.l 17180568237 45815780690) (.n 19 4294967296 (.l 21475535533 45815780690)
 (.n 19 1073741824 (.l 22549277357 45815780690) (.n 19 268435456 (.l 22817712813 45815780690) (.n 19 67108864
 (.l 22884821677 45815780690) (.n 19 16777216 (.l 22901598893 45815780690) (.n 25 21486021289 (.l 21519575725
 45857723730) (.n 31 17179869312 (.l 20043180717 48676296018) (.n 7 8589934592 (.l 25769803989 37491485482) (.n
 19 4194304 (.l 22905793197 45813683538) (.n 5 2097152 (.l 22907191341 45810890066) (.n 7 2097152 (.l
 22908240045 45810887506) (.n 21 16777216 (.l 22903696045 45815780690) (.n 5 8388608 (.l 22909288493
 45804598610) (.n 7 8388608 (.l 22913482925 45804596050) (.n 23 2796201 (.l 11184813 45824169298) (.n 23
 17179869184 (.l 17191053997 45824169298) (.n 23 4294967296 (.l 21486021293 45824169298) (.n 23 1073741824 (.l
 22559763117 45824169298) (.n 23 268435456 (.l 22828198573 45824169298) (.n 23 67108864 (.l 22895307437
 45824169298) (.n 5 33554432 (.l 22917677101 45779432786) (.n 7 33554432 (.l 22934454445 45779430226) (.n 25
 1073741824 (.l 22593317549 45857723730) (.n 25 268435456 (.l 22861753005 45857723730) (.n 5 134217728 (.l
 22951231533 45678769490) (.n 7 134217728 (.l 23018340565 45689952042) (.n 27 17179869184 (.l 22727535277
 45991941458) (.n 27 4294967296 (.l 22727535277 45991941458) (.n 27 1073741824 (.l 22727535277 45991941458) (.n
 7 536870912 (.l 23353884885 45320853290) (.n 29 178956969 (.l 715827885 57266230610) (.n 29 17179869184 (.l
 17895697069 50823779666) (.n 29 8589934592 (.l 23622320301 43844457810) (.n 29 4294967296 (.l 22190664365
 46528812370) (.l 24696062165
 35254523690)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c28 : chk [D29] D28 t28 = true := by decide +kernel

theorem g28 : Good D28 := fun a ha => chk_sound a [D29] (refs_cons g29 refs_nil) t28 D28 c28 (by decide) ha

def D30 : List ℕ := [F, F, F, F, F, F, 22906437719, F, F, F, F, F, F, 22906481365, F, 22906437719, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 45813071784]

set_option maxRecDepth 100000 in
def t30 : Nd :=
  (.n 35 11453235200 (.l 22906481365 45812995328) (.l 22906437719 45813039016))

set_option maxRecDepth 100000 in
theorem c30 : chk [] D30 t30 = true := by decide +kernel

theorem g30 : Good D30 := fun a ha => chk_sound a [] refs_nil t30 D30 c30 (by decide) ha

def D32 : List ℕ := [F, 57266232194, F, F, F, 22906489399, 11453243477, F, F, F, F, 22906489399, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 11453246207, F, 68719476648]

set_option maxRecDepth 100000 in
def t32 : Nd :=
  (.n 35 11453243392 (.l 22906489599 45812987136) (.n 33 2863308841 (.l 11453243517 57266232194) (.n 33 128 (.l
 22906489399 11453248960) (.n 33 2560 (.l 11453246037 57266230698) (.l 11453243479 57266233256)))))

set_option maxRecDepth 100000 in
theorem c32 : chk [] D32 t32 = true := by decide +kernel

theorem g32 : Good D32 := fun a ha => chk_sound a [] refs_nil t32 D32 c32 (by decide) ha

def D34 : List ℕ := [F, F, F, 45812982730, F, 2080, F, F, F, 45812986826, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t34 : Nd :=
  (.n 9 4096 (.l 22906491605 45812985130) (.l 22906492981 45812982730))

set_option maxRecDepth 100000 in
theorem c34 : chk [] D34 t34 = true := by decide +kernel

theorem g34 : Good D34 := fun a ha => chk_sound a [] refs_nil t34 D34 c34 (by decide) ha

def D35 : List ℕ := [F, F, F, 45812976586, F, 8224, F, F, F, F, F, 45812992970, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t35 : Nd :=
  (.n 11 16384 (.l 22906489557 45812987178) (.l 22906495029 45812976586))

set_option maxRecDepth 100000 in
theorem c35 : chk [] D35 t35 = true := by decide +kernel

theorem g35 : Good D35 := fun a ha => chk_sound a [] refs_nil t35 D35 c35 (by decide) ha

def D36 : List ℕ := [F, F, F, 45812952010, F, 32800, F, F, F, F, F, F, F, 45813017546, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t36 : Nd :=
  (.n 13 65536 (.l 22906481365 45812995370) (.l 22906503221 45812952010))

set_option maxRecDepth 100000 in
theorem c36 : chk [] D36 t36 = true := by decide +kernel

theorem g36 : Good D36 := fun a ha => chk_sound a [] refs_nil t36 D36 c36 (by decide) ha

def D37 : List ℕ := [F, 45813030658, F, F, F, F, F, F, F, F, F, F, F, F, F, 22906448385, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 45813028264]

set_option maxRecDepth 100000 in
def t37 : Nd :=
  (.n 1 2560 (.l 22906448387 45813028264) (.l 22906448557 45813028098))

set_option maxRecDepth 100000 in
theorem c37 : chk [] D37 t37 = true := by decide +kernel

theorem g37 : Good D37 := fun a ha => chk_sound a [] refs_nil t37 D37 c37 (by decide) ha

def D38 : List ℕ := [F, F, F, 45812854666, F, 213024, F, F, F, F, F, F, F, F, F, 45813116810, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t38 : Nd :=
  (.n 15 262144 (.l 22906448597 45813028138) (.l 22906617909 45812854666))

set_option maxRecDepth 100000 in
theorem c38 : chk [] D38 t38 = true := by decide +kernel

theorem g38 : Good D38 := fun a ha => chk_sound a [] refs_nil t38 D38 c38 (by decide) ha

def D39 : List ℕ := [F, F, F, 45812461450, F, 852000, F, F, F, F, F, F, F, F, F, F, F, 45813510026, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t39 : Nd :=
  (.n 17 1048576 (.l 22906317525 45813159210) (.l 22906994741 45812461450))

set_option maxRecDepth 100000 in
theorem c39 : chk [] D39 t39 = true := by decide +kernel

theorem g39 : Good D39 := fun a ha => chk_sound a [] refs_nil t39 D39 c39 (by decide) ha

def D40 : List ℕ := [F, F, F, 45810888586, F, 3145760, F, F, F, F, F, F, F, F, F, F, F, F, F, 45815082890, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t40 : Nd :=
  (.n 19 4194304 (.l 22905793237 45813683498) (.l 22908239925 45810888586))

set_option maxRecDepth 100000 in
theorem c40 : chk [] D40 t40 = true := by decide +kernel

theorem g40 : Good D40 := fun a ha => chk_sound a [] refs_nil t40 D40 c40 (by decide) ha

def D41 : List ℕ := [F, F, F, 45804596106, F, 12582944, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 45821373322, F, F, F, F, F, F, F, F, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t41 : Nd :=
  (.n 21 16777216 (.l 22903696085 45815780650) (.l 22913482805 45804596106))

set_option maxRecDepth 100000 in
theorem c41 : chk [] D41 t41 = true := by decide +kernel

theorem g41 : Good D41 := fun a ha => chk_sound a [] refs_nil t41 D41 c41 (by decide) ha

def D42 : List ℕ := [F, F, F, 45779430282, F, 50331680, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 45846539146, F, F, F, F, F, F, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t42 : Nd :=
  (.n 23 67108864 (.l 22895307477 45824169258) (.l 22934454325 45779430282))

set_option maxRecDepth 100000 in
theorem c42 : chk [] D42 t42 = true := by decide +kernel

theorem g42 : Good D42 := fun a ha => chk_sound a [] refs_nil t42 D42 c42 (by decide) ha

def D43 : List ℕ := [F, F, F, 45689952202, F, 134217760, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 45958387658, F, F, F, F, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t43 : Nd :=
  (.n 25 268435456 (.l 22861753045 45857723690) (.l 22951231541 45689952202))

set_option maxRecDepth 100000 in
theorem c43 : chk [] D43 t43 = true := by decide +kernel

theorem g43 : Good D43 := fun a ha => chk_sound a [] refs_nil t43 D43 c43 (by decide) ha

def D44 : List ℕ := [F, 46528812418, F, F, F, 22190664245, 27917287509, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 39549490602, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t44 : Nd :=
  (.n 29 4294967296 (.l 22190664245 46528812418) (.l 27917287509 35254523306))

set_option maxRecDepth 100000 in
theorem c44 : chk [] D44 t44 = true := by decide +kernel

theorem g44 : Good D44 := fun a ha => chk_sound a [] refs_nil t44 D44 c44 (by decide) ha

def D45 : List ℕ := [F, 46528812418, F, F, F, 22190664245, 19327352917, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 48139425194, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t45 : Nd :=
  (.n 29 8589934592 (.l 23622320213 43665544618) .r)

set_option maxRecDepth 100000 in
theorem c45 : chk [D44] D45 t45 = true := by decide +kernel

theorem g45 : Good D45 := fun a ha => chk_sound a [D44] (refs_cons g44 refs_nil) t45 D45 c45 (by decide) ha

def D47 : List ℕ := [F, F, F, F, F, F, 45812984405, F, F, F, F, F, F, F, F, 45768289007, F, F, F, F, F, 45099952879, F, 45108341487, F, F, F, F, F, F, F, F, F, F, 22948566442, F]

set_option maxRecDepth 100000 in
def t47 : Nd :=
  (.n 34 33554432 (.l 45108341487 23275590912) (.n 34 131072 (.l 45768289007 22928905472) .r))

set_option maxRecDepth 100000 in
theorem c47 : chk [D3] D47 t47 = true := by decide +kernel

theorem g47 : Good D47 := fun a ha => chk_sound a [D3] (refs_cons g3 refs_nil) t47 D47 c47 (by decide) ha

def D46 : List ℕ := [F, F, F, F, F, F, 45812984405, F, F, F, F, F, F, F, F, 45768289007, F, F, F, 45097855727, F, 45099952879, F, 45108341487, F, F, F, F, F, F, F, F, F, F, 22950663594, F]

set_option maxRecDepth 100000 in
def t46 : Nd :=
  (.n 34 2097152 (.l 45097855727 23265105152) .r)

set_option maxRecDepth 100000 in
theorem c46 : chk [D47] D46 t46 = true := by decide +kernel

theorem g46 : Good D46 := fun a ha => chk_sound a [D47] (refs_cons g47 refs_nil) t46 D46 c46 (by decide) ha

def D49 : List ℕ := [F, F, F, F, F, F, 2133, F, F, F, F, 45675973291, F, F, F, F, F, F, F, F, F, 68705495723, F, 68663574443, F, 45673174954, F, 67824713643, F, 65140342699, F, 54402940843, F, F, 34359735562, F]

set_option maxRecDepth 100000 in
def t49 : Nd :=
  (.n 21 22901598721 (.l 22903695957 45815780778) (.n 11 8388608 (.l 22909290581 45805295018) (.n 21 134217728
 (.l 22954027093 45681563562) (.n 23 2795521 (.l 11184213 57266231210) (.n 23 22951231488 (.l 22962415701
 45689952170) (.n 23 512 (.l 11184725 57266230698) (.n 23 67108864 (.l 22895306837 45824169898) (.n 11 33554432
 (.l 22984788053 45645223338) (.n 21 33554432 (.l 22987582037 45648008618) (.n 27 44738561 (.l 22727534677
 45991941546) (.n 27 17179869184 (.l 17358825557 45991942058) (.n 27 4294967296 (.l 21653792853 45991942058)
 (.n 27 1073741824 (.l 22727534677 45991941546) (.n 11 536870912 (.l 23085451349 45276125098) (.n 21 536870912
 (.l 23088244821 45278910378) (.n 29 178956801 (.l 715827797 57266230698) (.n 29 17179869184 (.l 17895696469
 46528812970) (.n 29 4294967296 (.l 22190663765 46528812970) (.n 11 2147483648 (.l 23622322261 43665504170) (.n
 31 715827713 (.l 2863311445 57266230698) (.n 31 17179869184 (.l 20043180117 48676296618) (.n 11 8589934592 (.l
 25769805909 37223061418) .r))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c49 : chk [D4] D49 t49 = true := by decide +kernel

theorem g49 : Good D49 := fun a ha => chk_sound a [D4] (refs_cons g4 refs_nil) t49 D49 c49 (by decide) ha

def D48 : List ℕ := [F, F, F, 45812812682, F, 45812985642, 2133, 34359713983, F, F, F, 68719462955, F, 68719427499, F, 68719280043, F, 68718624683, F, 68716003243, F, 68705495723, F, 68663574443, F, 68495802283, F, 67824713643, F, 65140342699, F, 54402940843, F, F, 34359735562, F]

set_option maxRecDepth 100000 in
def t48 : Nd :=
  (.n 25 22828197889 (.l 22861752405 45857723818) (.n 11 1 .r (.n 11 17179869184 (.l 22906473045 45812987306)
 (.n 11 4294967296 (.l 22906473045 45812987306) (.n 11 1073741824 (.l 22906473045 45812987306) (.n 11 268435456
 (.l 22906473045 45812987306) (.n 11 88080384 (.l 22906473045 45812987306) (.n 11 1048576 (.l 22906473045
 45812987306) (.n 11 262144 (.l 22906473045 45812987306) (.n 11 81920 (.l 22906488917 45812987306) (.n 11
 134217728 (.l 22951233621 45678778282) (.n 13 23040690177 (.l 23040698453 45678778282) (.n 11 32768 (.l
 22906505301 45812955050) (.n 15 23018350593 (.l 23018383445 45678811050) (.n 15 16777216 (.l 22900942933
 45813028778) (.n 15 4194304 (.l 22905137237 45813028778) (.n 15 1048576 (.l 22906185813 45813028778) (.n 15
 262144 (.l 22906447957 45813028778) (.n 11 131072 (.l 22906538069 45812864938) (.n 11 32 .r (.n 5 8192 .r (.n
 5 32768 (.l 22906511413 45812813706) (.n 5 131072 (.l 22906576949 45812813706) (.n 7 32768 (.l 22906642645
 45812813610) (.n 7 131072 (.l 22906642645 45812813610) (.n 7 8192 (.l 22906642645 45812813610) (.n 13 512 (.l
 10837 57266230698) (.n 15 512 (.l 43605 57266230698) (.n 13 131072 (.l 22906546773 45812864426) (.n 17
 23018383361 (.l 23018514517 45689952170) (.n 17 16777216 (.l 22901074005 45813159850) (.n 17 512 (.l
 34359541951 177920) (.n 17 4194304 (.l 22905268309 45813159850) (.n 17 1048576 (.l 22906316885 45813159850)
 (.n 13 524288 (.l 22906677845 45812471210) (.n 11 524288 (.l 22906833493 45812299178) (.n 19 174593 (.l
 22884821589 45832557994) (.n 19 22548578304 (.l 22549276757 45813684138) (.n 19 268435456 (.l 22817712213
 45813684138) (.n 19 88080384 (.l 22905792597 45813684138) (.n 11 2097152 (.l 22907193941 45810898346)
 .r)))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c48 : chk [D49, D35] D48 t48 = true := by decide +kernel

theorem g48 : Good D48 := fun a ha => chk_sound a [D49, D35] (refs_cons g49 (refs_cons g35 refs_nil)) t48 D48 c48 (by decide) ha

def D52 : List ℕ := [F, F, F, 45813028170, F, F, 22906536021, F, F, F, F, F, F, F, F, 45813115818, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t52 : Nd :=
  (.n 15 262144 (.l 22906448565 45813028170) (.l 22906536021 45812853674))

set_option maxRecDepth 100000 in
theorem c52 : chk [] D52 t52 = true := by decide +kernel

theorem g52 : Good D52 := fun a ha => chk_sound a [] refs_nil t52 D52 c52 (by decide) ha

def D51 : List ℕ := [F, F, F, 34404521290, F, F, 22906536021, F, F, F, F, F, F, F, F, 68719258539, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t51 : Nd :=
  (.n 15 513 (.l 43701 57310664010) (.n 15 17179869184 (.l 17179912885 45814076746) (.n 15 4294967296 (.l
 21474880181 45814076746) (.n 15 1073741824 (.l 22548622005 45814076746) (.n 15 268435456 (.l 22817057461
 45814076746) (.n 15 67108864 (.l 22884166325 45814076746) (.n 15 16777216 (.l 22900943541 45814076746) (.n 15
 4194304 (.l 22905137845 45814076746) (.n 15 1048576 (.l 22906186421 45813028170) .r)))))))))

set_option maxRecDepth 100000 in
theorem c51 : chk [D52] D51 t51 = true := by decide +kernel

theorem g51 : Good D51 := fun a ha => chk_sound a [D52] (refs_cons g52 refs_nil) t51 D51 c51 (by decide) ha

def D50 : List ℕ := [F, 45812984818, F, 34404482378, F, F, 172117, 45812983983, F, 45812982442, F, 68719462571, F, 68719422123, F, 68719258539, F, 68718602987, 68717813887, 68715981483, 68712833151, 68705845163, 68693958783, 68663552683, 68613218431, 68495780523, 68294451327, 67824691883, 67019382911, 65140337323, 62187547263, 55834574763, 42860194431, 11453246123, 34359735594, 45812984744]

set_option maxRecDepth 100000 in
def t50 : Nd :=
  (.n 17 43009 (.l 22906316885 45813159850) (.n 29 178956801 (.l 22190664277 46528812458) (.n 29 17179869184 (.l
 22190663765 46528812970) (.n 27 44739073 (.l 22727535189 45991941546) (.n 27 17179869184 (.l 22727534677
 45991942058) (.n 25 11184641 (.l 22861752917 45857723818) (.n 30 40 (.l 24338147413 35791394730) (.n 30 2 (.l
 24338147413 35791394730) (.n 30 34359738368 (.l 24338147413 35791394730) (.n 28 32 (.l 23264403541
 45455073194) (.n 28 8 (.l 23264403541 45455073194) (.n 28 2 (.l 23264403541 45455073194) (.n 28 34359738368
 (.l 23264403541 45455073194) (.n 26 32 (.l 22995968085 45723508650) (.n 26 8 (.l 22995968085 45723508650) (.n
 26 2 (.l 22995968085 45723508650) (.n 26 34359738368 (.l 22995968085 45723508650) (.n 24 40 (.l 23264403541
 45119528874) (.n 24 2 (.l 22928859221 45790617514) (.n 24 34359738368 (.l 22928859221 45790617514) (.n 22 32
 (.l 22912082005 45807394730) (.n 22 8 (.l 22995968085 45639622570) (.n 22 2 (.l 22912082005 45807394730) (.n
 22 34359738368 (.l 22912082005 45807394730) (.n 34 40 (.l 45812983893 22906492842) (.n 34 2 (.l 45812983893
 22906492842) (.n 33 2863311361 (.l 11453246037 57266230698) (.n 11 1 (.l 34359741103 34359735632) (.n 19
 174593 (.l 698965 45813683626) (.n 11 34359738368 (.l 34359741103 34359735632) (.n 11 8 (.l 34359741103
 34359735632) (.n 11 2 (.l 34359741103 34359735632) (.n 9 8 (.l 45812981845 936) (.n 9 34359738368 (.l
 22906576981 45812810666) (.n 9 2 (.l 45812981845 938) (.n 7 34359738368 (.l 34359738581 34359738112) (.n 27
 4294967296 (.l 22727534677 45991942058) (.n 27 1073741824 (.l 22727534677 45991942058) (.n 28 10737418240 (.l
 23264405589 45455071146) (.n 17 17179869184 (.l 17180043861 45813159338) (.n 17 4294967296 (.l 21475011157
 45813159338) (.n 29 4294967296 (.l 22190663765 46528812970) (.n 31 715827201 (.l 2863310933 48676296618) (.n
 31 17179869696 (.l 20043180629 48676296106) (.n 17 1431306240 (.l 22906317397 45813159338) (.n 17 34359738368
 (.l 34359913045 14316557738) (.n 17 8589934592 (.l 30064945237 37938878378) (.n 17 2147483648 (.l 24696236117
 43844458410) (.n 17 536870912 (.l 23354058837 45320853418) (.n 19 22900899840 (.l 22905792597 45813684138) (.n
 19 4194304 (.l 22905792597 45813684138) (.n 25 57176752128 (.l 57221488725 11497988010) (.n 20 524288 (.l
 46080895743 1922304) (.n 22 2097152 (.l 45810887403 7689472) (.n 26 524288 (.l 46080895743 90002688) (.n 24
 2097152 (.l 45810887403 24466688) (.n 30 536870912 (.l 45276113643 1968526592) (.n 32 536870912 (.l
 45276113643 6263493888) (.n 32 2147483648 (.l 43665500907 7874106624) (.n 34 134217728 (.l 45678766827
 23040709888) (.n 21 698881 (.l 2796117 45815780778) (.n 21 17179869184 (.l 17182664789 45815781290) (.n 21
 4294967296 (.l 21477632085 45815781290) (.n 21 8589934592 (.l 30067566677 37938878378) (.n 21 1073741824 (.l
 22551373909 45815781290) (.n 21 268435456 (.l 22903695445 45815781290) (.n 21 2147483648 (.l 24698857557
 43710240682) (.n 21 536870912 (.l 23356680277 45320853418) (.n 23 2796033 (.l 11184725 45824169386) (.n 23
 17179869184 (.l 17191053397 45824169898) (.n 23 4294967296 (.l 21486020693 45824169898) (.n 23 1073741824 (.l
 22559762517 45824169898) (.n 23 268435456 (.l 22895306837 45824169898) (.n 23 34359738368 (.l 34370923093
 14316557738) (.n 23 2147483648 (.l 24707246165 43676686250) (.n 23 536870912 (.l 23365068885 45320853418) (.n
 23 8589934592 (.l 30075955285 37972432810) (.n 17 2097152 (.l 22908414037 45811062698) (.n 21 83886080 (.l
 22903695445 45815781290) (.n 25 8589934592 (.l 30109509717 37938878378) (.n 25 536870912 (.l 23398623317
 45320853418) (.n 18 36507222058 (.l 22906841173 45812635562) (.n 18 536870912 (.l 22906841173 45812635562) (.n
 18 134217728 (.l 22906841173 45812635562) (.n 18 8589934592 (.l 22906841173 45812635562) (.n 18 1073741824 (.l
 21922228309 46708119466) (.n 20 34359738410 (.l 24342339669 34361139114) (.n 20 8589934592 (.l 22907889749
 45811586986) (.n 20 536870912 (.l 22907889749 45811586986) (.n 20 134217728 (.l 22907889749 45811586986) (.n
 20 2147483648 (.l 22907889749 45811586986) (.n 22 8589934592 (.l 22912084053 45807392682) (.n 22 536870912 (.l
 22912084053 45807392682) (.n 22 134217728 (.l 22912084053 45807392682) (.n 22 2147483648 (.l 22912084053
 45807392682) (.n 9 8589934592 (.l 22906595413 45812810666) (.n 9 536870912 (.l 22906595413 45812810666) (.n 9
 134217728 (.l 22906579029 45812810666) (.n 9 2147483648 (.l 22906595413 45812810666) (.n 11 8589934592 (.l
 22906593365 45812812714) (.n 11 536870912 (.l 22906593365 45812812714) (.n 11 134217728 (.l 22906576981
 45812812714) (.n 11 2147483648 (.l 22906593365 45812812714) (.n 11 1073741824 (.l 21922226261 46707772330) (.n
 24 8589934592 (.l 22928861269 45656397738) (.n 24 536870912 (.l 22928861269 45656397738) (.n 24 134217728 (.l
 22928861269 45790615466) (.n 25 2147483648 (.l 25009236053 43710240682) (.n 29 8589934592 (.l 30780598357
 37938878378) (.n 27 8589934592 (.l 30243727445 37938878378) (.n 27 2147483648 (.l 24875018325 43844458410) (.n
 17 8388608 (.l 22909460565 45805819306) (.n 18 102760448 (.l 34122410581 34597066154) (.n 24 2147483648 (.l
 22928859221 45119528874) (.n 11 67108864 (.l 22844973141 45835357098) (.n 11 8388608 (.l 22906576981
 45810191274) (.n 11 2097152 (.l 22906576981 45812288426) (.n 11 524288 (.l 22906576981 45812813738) (.n 20
 8388608 (.l 22907887701 45811589034) (.n 18 8388608 (.l 22906839125 45812637610) (.n 11 1048576 (.l
 22905528405 45813337002) (.n 22 67108864 (.l 22844975701 45840946602) (.n 26 536870912 (.l 22995968085
 45723508650) (.n 18 268435456 (.l 33398893141 35165394346) (.n 9 33554432 (.l 22906576981 45812810666) (.n 11
 33554432 (.l 22906576981 45801803690) (.n 20 33554432 (.l 22907887701 45803200426) (.n 11 4194304 (.l
 22902382677 45814385578) (.n 18 4194304 (.l 22902644821 45814734762) (.n 22 33554432 (.l 22912084565
 45807392170) (.n 23 134217728 (.l 24573028949 34415662506) (.n 18 16777216 (.l 22822953045 45818929066) (.n 26
 8589934592 (.l 22995968085 43039154090) (.n 26 2147483648 (.l 22995968085 45186637738) (.n 26 1073741824 (.l
 21922228821 46260377002) (.n 11 16777216 (.l 21475270741 45823822762) (.n 11 268435456 (.l 21475270741
 45991594922) (.n 30 8589934592 (.l 24338147925 44381328810) (.n 26 4294967296 (.l 18701003349 47334118826) (.n
 11 4294967296 (.l 17291976789 48586820522) (.n 32 42 (.l 28633115221 40086361514) (.n 32 34359738368 (.l
 28633115221 40086361514) (.n 26 17179869184 (.l 5816101461 51629086122) (.n 11 17179869184 (.l 112631893
 51539611562) (.n 35 2048 (.l 22895305391 45824171264) (.n 35 512 (.l 11453245615 57266231040) (.n 34
 8589934592 (.l 34404477675 32972821760) (.n 34 2147483648 (.l 34404477675 28677854464) (.n 34 536870912 (.l
 34404477675 28677854464) (.n 34 2097152 (.l 45810363115 22908589312) (.n 34 524288 (.l 45812460267
 22907016448) (.n 34 8388608 (.l 45801974507 22914880768) (.n 1 2048 (.l 22906492931 45812982760) (.n 17
 134217728 (.l 24629127765 34405176746) (.n 3 2048 (.l 22906492941 45812982770) (.n 23 67108864 (.l 22895307349
 45824169386) (.n 11 344064 (.l 22906489525 45812987210) (.n 21 134217728 (.l 28859607125 34373719978) (.n 21
 33554432 (.l 28691834965 34373719978) (.n 6 8192 (.l 22906499157 45812977066) (.n 17 33554432 (.l 28622094421
 34363242410) (.n 13 512 (.l 22906568789 34359752618) (.n 34 8192 (.l 45812973653 22906501034) (.n 13 129 (.l
 45768256213 22940210432) (.n 13 42949672992 (.l 22906568789 42949687210) (.n 13 2 (.l 22906568789 34359752618)
 (.n 13 8 (.l 22906568789 34359752618) (.n 35 8192 (.l 166655 48676304128) (.n 1 8192 (.l 22906494979
 45812976552) (.n 3 8192 (.l 22906499085 45812976626) (.n 13 17179869184 (.l 17179880117 45814306122) (.n 13
 4294967296 (.l 21474847413 45814306122) (.n 13 1073741824 (.l 22548589237 45814306122) (.n 13 268435456 (.l
 22817024693 45814306122) (.n 13 67108864 (.l 22884133557 45814306122) (.n 13 16777216 (.l 22900910773
 45814306122) (.n 13 4194304 (.l 22905105077 45814306122) (.n 13 1048576 (.l 22906153653 45813257546) (.n 13
 262144 (.l 22906415797 45812995402) (.n 13 65536 (.l 22906481333 45812995402) (.n 6 32768 (.l 22906519637
 45812951978) (.n 35 32768 (.l 11453213355 57266263296) (.n 1 32768 (.l 22906519555 45812952488) (.n 3 32768
 (.l 22906519565 45812952050)
 .r))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c50 : chk [D51] D50 t50 = true := by decide +kernel

theorem g50 : Good D50 := fun a ha => chk_sound a [D51] (refs_cons g51 refs_nil) t50 D50 c50 (by decide) ha

def D54 : List ℕ := [F, F, F, 43039151434, F, F, 32916897877, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 45782226346, F, 68518150059, F, 67914170283, F, 65145847723, F, 55834492843, F, F, F, F]

set_option maxRecDepth 100000 in
def t54 : Nd :=
  (.n 6 33554432 (.l 22934454357 45782226346) .r)

set_option maxRecDepth 100000 in
theorem c54 : chk [D12] D54 t54 = true := by decide +kernel

theorem g54 : Good D54 := fun a ha => chk_sound a [D12] (refs_cons g12 refs_nil) t54 D54 c54 (by decide) ha

def D53 : List ℕ := [F, F, F, 42972042570, F, F, 32925286485, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 45805295018, F, 68669145003, F, 68518150059, F, 67914170283, F, 65145847723, F, 55834492843, F, F, F, F]

set_option maxRecDepth 100000 in
def t53 : Nd :=
  (.n 6 8388608 (.l 22913482837 45805295018) (.n 23 22886918689 (.l 22895307445 45824169290) .r))

set_option maxRecDepth 100000 in
theorem c53 : chk [D54] D53 t53 = true := by decide +kernel

theorem g53 : Good D53 := fun a ha => chk_sound a [D54] (refs_cons g54 refs_nil) t53 D53 c53 (by decide) ha

def D57 : List ℕ := [F, 338, F, F, F, 178955048, F, 32928080047, F, F, F, 68719463291, F, 68719422459, F, 68719258619, F, 68718603259, F, 68715981819, F, 68705496059, F, 68663553019, F, 68495785899, F, 67914170283, F, 65498251179, F, 54671354795, F, F, 34359738154, F]

set_option maxRecDepth 100000 in
def t57 : Nd :=
  (.n 27 44739241 (.l 22727535277 45991941458) .r)

set_option maxRecDepth 100000 in
theorem c57 : chk [D28] D57 t57 = true := by decide +kernel

theorem g57 : Good D57 := fun a ha => chk_sound a [D28] (refs_cons g28 refs_nil) t57 D57 c57 (by decide) ha

def D56 : List ℕ := [F, 2100050, F, F, F, 178955048, 93, 32928080047, F, F, F, 68719463291, F, 68719422459, F, 68719258619, F, 68718603259, F, 68715981819, F, 68705496059, F, 68663553019, F, 68495785899, F, 67914170283, F, 65498251179, F, 54671354795, F, F, 34359738154, F]

set_option maxRecDepth 100000 in
def t56 : Nd :=
  (.n 1 2099712 (.l 93 57267628962) .r)

set_option maxRecDepth 100000 in
theorem c56 : chk [D57] D56 t56 = true := by decide +kernel

theorem g56 : Good D56 := fun a ha => chk_sound a [D57] (refs_cons g57 refs_nil) t56 D56 c56 (by decide) ha

def D55 : List ℕ := [F, 45813686242, F, F, F, 178955048, 93, 32928080047, F, F, F, 68719463291, F, 68719422459, F, 68719258619, F, 68718603259, F, 68715981819, F, 68705496059, F, 68663553019, F, 68495785899, F, 67869431594, F, 65498251179, F, 54671354795, F, F, 34359738154, F]

set_option maxRecDepth 100000 in
def t55 : Nd :=
  (.n 1 160 (.l 93 45813247394) (.n 1 512 .r (.n 1 64 .r (.l 93 45813685506))))

set_option maxRecDepth 100000 in
theorem c55 : chk [D56, D28] D55 t55 = true := by decide +kernel

theorem g55 : Good D55 := fun a ha => chk_sound a [D56, D28] (refs_cons g56 (refs_cons g28 refs_nil)) t55 D55 c55 (by decide) ha

def D58 : List ℕ := [F, F, F, F, F, F, 35075563605, F, F, F, F, F, F, F, F, 45768289007, F, 45097331439, F, 45097855727, F, 45099952879, F, 45108341487, F, 34404477695, F, F, F, 52255432799, F, 37223049983, F, F, 34359694762, F]

set_option maxRecDepth 100000 in
def t58 : Nd :=
  (.n 31 160 (.l 52255432799 3579141024) (.n 34 2818572288 (.l 34404477695 29751596288) (.n 34 8589934592 (.l
 37223049951 31496426752) (.n 34 524288 (.l 45097331439 23264580864) .r))))

set_option maxRecDepth 100000 in
theorem c58 : chk [D46] D58 t58 = true := by decide +kernel

theorem g58 : Good D58 := fun a ha => chk_sound a [D46] (refs_cons g46 refs_nil) t58 D58 c58 (by decide) ha

def D61 : List ℕ := [F, F, F, 45804596106, F, 12582944, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 68705495947, F, F, F, F, F, F, F, F, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t61 : Nd :=
  (.n 21 22817013761 (.l 22886918869 45815780650) (.n 21 67108864 (.l 22886918869 45815780650) .r))

set_option maxRecDepth 100000 in
theorem c61 : chk [D41] D61 t61 = true := by decide +kernel

theorem g61 : Good D61 := fun a ha => chk_sound a [D41] (refs_cons g41 refs_nil) t61 D61 c61 (by decide) ha

def D60 : List ℕ := [F, 57980660674, F, 11453246346, F, 178954784, 8388677, 32928080047, F, F, F, 68719463291, F, 68719422459, F, 68719258619, F, 68718603259, F, 68715981819, F, 68705495723, F, 45843743402, F, 68495785899, F, 67914170283, F, 65162706859, F, 54402919339, F, 11541331883, 34359738154, 45835354024]

set_option maxRecDepth 100000 in
def t60 : Nd :=
  (.n 25 22825402369 (.l 22861752917 45857723818) (.n 23 134217728 (.l 22959620181 45692747690) (.n 23 512 (.l
 11184725 57266230698) (.n 27 41943041 (.l 178956373 57266231210) (.n 27 2795520 (.l 22727535189 45991941546)
 (.n 27 512 (.l 178956885 57266230698) (.n 27 17179869184 (.l 17358825557 45991942058) (.n 27 4294967296 (.l
 21653792853 45991942058) (.n 27 1073741824 (.l 22727534677 45991942058) (.n 29 178956801 (.l 715827797
 57266230698) (.n 23 536870912 (.l 23096633941 45320852906) (.n 29 17179869184 (.l 17895696469 46528812970) (.n
 29 4294967296 (.l 22190663765 46528812970) (.n 23 2147483648 (.l 23633504853 43676685738) (.n 31 713031681 (.l
 2863310933 57266231210) (.n 31 17179869184 (.l 20043180117 48676296618) (.n 23 8589934592 (.l 25778192469
 37269192618) (.n 33 2860515329 (.l 11453245525 57266231210) (.n 23 34359738368 (.l 51547996245 11499388842)
 (.n 21 537569962 (.l 22909288533 45636829098) (.n 21 33554432 (.l 22914793557 45804639658) (.n 21 34359738368
 (.l 22909288533 34362539946) (.n 21 134217728 (.l 22909288533 45771740586) (.n 21 8589934592 (.l 22909288533
 45100651946) (.n 21 2147483648 (.l 22926065749 45100651946) (.n 1 713031680 (.l 22903696045 45815780610) (.n 1
 64 .r (.n 23 8 (.l 8388701 57267628962) (.n 3 10770972672 (.l 22903696053 45815780618) (.n 3 671088640 (.l
 22903696085 45815780618) (.n 23 32 (.l 8388717 57267628930) (.n 5 134217728 (.l 22903696085 45815780650) (.n 5
 33554432 .r (.n 3 8388866 (.l 22903696053 45815780618) (.n 5 8388608 .r (.n 3 128 (.l 22903695925 45815780746)
 (.n 23 128 (.l 22937250317 13981088) .r)))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c60 : chk [D57, D42, D61, D25] D60 t60 = true := by decide +kernel

theorem g60 : Good D60 := fun a ha => chk_sound a [D57, D42, D61, D25] (refs_cons g57 (refs_cons g42 (refs_cons g61 (refs_cons g25 refs_nil)))) t60 D60 c60 (by decide) ha

def D62 : List ℕ := [F, 45813686242, F, F, F, 178955048, 2147483741, 32928080047, F, F, F, 68719463291, F, 68719422459, F, 68719258619, F, 68718603259, F, 68715981819, F, 68705496059, F, 68663553019, F, 68495785899, F, 67869431594, F, 44022718378, F, 54671354795, F, F, 34359738154, F]

set_option maxRecDepth 100000 in
def t62 : Nd :=
  (.n 6 2147483648 (.l 24696062037 44022718378) .r)

set_option maxRecDepth 100000 in
theorem c62 : chk [D55] D62 t62 = true := by decide +kernel

theorem g62 : Good D62 := fun a ha => chk_sound a [D55] (refs_cons g55 refs_nil) t62 D62 c62 (by decide) ha

def D63 : List ℕ := [F, 45813686242, F, 46528812874, F, 178955048, 11274289245, 22190661797, F, F, F, 68719463291, F, 68719422459, F, 68719258619, F, 68718603259, F, 68715981819, F, 68705496059, F, 68663553019, F, 68495785899, F, 45320853290, F, 65498251179, F, 36775660458, F, F, 34359738154, F]

set_option maxRecDepth 100000 in
def t63 : Nd :=
  (.n 6 8589934592 (.l 30064771157 37938880426) (.n 6 536870912 (.l 23353884757 45320853418) (.n 29 21653792769
 (.l 22190663861 46528812874) .r)))

set_option maxRecDepth 100000 in
theorem c63 : chk [D62] D63 t63 = true := by decide +kernel

theorem g63 : Good D63 := fun a ha => chk_sound a [D62] (refs_cons g62 refs_nil) t63 D63 c63 (by decide) ha

def D64 : List ℕ := [F, 57980660674, F, 11453246346, F, 178954784, 8388677, 32928080047, F, F, F, 68719463291, F, 68719422459, F, 68719258619, F, 68718603259, F, 68715981819, F, 68705495723, F, 68663552683, F, 68495785899, F, 67914170283, F, 65162706859, F, 54402919339, F, 11541331883, 34359738154, 45835354024]

set_option maxRecDepth 100000 in
def t64 : Nd :=
  (.n 23 22817013761 (.l 22892511317 45824170922) (.n 23 2097152 (.l 22559760469 45991943082) (.n 23 524288 (.l
 22895306837 45824169898) (.n 23 131072 (.l 22895306837 45824169898) (.n 23 32768 (.l 22895306837 45824169898)
 (.n 23 10240 (.l 22559762517 46092605354) .r))))))

set_option maxRecDepth 100000 in
theorem c64 : chk [D60] D64 t64 = true := by decide +kernel

theorem g64 : Good D64 := fun a ha => chk_sound a [D60] (refs_cons g60 refs_nil) t64 D64 c64 (by decide) ha

def D66 : List ℕ := [F, F, F, F, F, F, 45812984405, F, F, F, F, F, F, F, F, F, F, F, F, 34364631725, F, F, 34364631725, F, F, F, F, F, F, F, F, F, F, F, 34354844938, F]

set_option maxRecDepth 100000 in
def t66 : Nd :=
  (.n 34 10 (.l 45812984405 22906492330) (.l 34364631725 34354844928))

set_option maxRecDepth 100000 in
theorem c66 : chk [] D66 t66 = true := by decide +kernel

theorem g66 : Good D66 := fun a ha => chk_sound a [] refs_nil t66 D66 c66 (by decide) ha

def D69 : List ℕ := [F, 45657099106, F, 22556966925, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 23026728973, F, 68509065067, F, F, F, F, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t69 : Nd :=
  (.n 25 9 (.l 22590521357 45993339874) (.n 25 17179869184 (.l 22590521357 45993339874) (.n 25 4294967296 (.l
 22590521357 45993339874) (.n 25 1073741824 (.l 22590521357 45859122146) (.n 25 268435456 (.l 22858956813
 45859122146) (.l 23026728973 45692051298))))))

set_option maxRecDepth 100000 in
theorem c69 : chk [] D69 t69 = true := by decide +kernel

theorem g69 : Good D69 := fun a ha => chk_sound a [] refs_nil t69 D69 c69 (by decide) ha

def D68 : List ℕ := [F, 45657099106, F, 45832557898, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 22892511237, F, 68509065067, F, F, F, F, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t68 : Nd :=
  (.n 3 8388608 .r (.l 22895307445 45824169290))

set_option maxRecDepth 100000 in
theorem c68 : chk [D69] D68 t68 = true := by decide +kernel

theorem g68 : Good D68 := fun a ha => chk_sound a [D69] (refs_cons g69 refs_nil) t68 D68 c68 (by decide) ha

def D70 : List ℕ := [F, 45834657602, F, 45689952202, F, 43083891498, 11408506969, 33554645, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 68663552811, F, 68506965387, F, 67908599723, F, 65498251179, F, 55834574763, F, F, F, F]

set_option maxRecDepth 100000 in
def t70 : Nd :=
  (.n 25 1 (.l 33554645 46937058090) (.n 25 22817013760 (.l 22850568405 45863316266) (.n 5 134217728 .r (.n 6
 134217728 (.l 22951231573 45689951658) (.n 27 44738689 (.l 22727534805 45991941930) (.n 27 17179869184 (.l
 17347641557 45997533994) (.n 27 4294967296 (.l 21642608853 45997533994) (.n 27 1073741824 (.l 22716350677
 45997533994) (.n 6 536870912 (.l 23353884757 45326458794) (.n 29 17347641473 (.l 22179479765 46539300650) (.n
 29 8388608 (.l 27917287519 903173536) (.n 29 2097152 (.l 27917287519 901076384) (.n 29 524288 (.l 27917287519
 900552096) (.n 29 131072 (.l 27917287519 900421024) (.n 29 32768 (.l 29348941919 715828640) (.n 29 8192 (.l
 29348942943 715828128) (.n 29 2048 (.l 29348942943 715828128) (.n 29 4294967296 (.l 22179479765 46534404906)
 (.n 29 512 (.l 32212254845 1073045376) (.n 31 17895696513 (.l 20043180245 48676296490) (.n 6 2147483648 (.l
 24696062037 43844457898) (.n 31 512 (.l 25769803867 3584732064) (.n 6 8589934592 (.l 30064771157 37938877866)
 (.n 1 2099712 (.l 93 57267628802) (.n 1 8388608 (.l 93 57271823106) (.n 23 21474836489 (.l 21486021293
 46897911106) (.n 23 1409286144 (.l 22895307437 45824169282) (.l 22917677269
 45779430186))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c70 : chk [D43] D70 t70 = true := by decide +kernel

theorem g70 : Good D70 := fun a ha => chk_sound a [D43] (refs_cons g43 refs_nil) t70 D70 c70 (by decide) ha

def D71 : List ℕ := [F, F, F, F, F, F, 11442061397, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 11453071447, F, 57271997864]

set_option maxRecDepth 100000 in
def t71 : Nd :=
  (.n 33 2 (.l 11442061399 57271997864) (.l 11453071445 57266236330))

set_option maxRecDepth 100000 in
theorem c71 : chk [] D71 t71 = true := by decide +kernel

theorem g71 : Good D71 := fun a ha => chk_sound a [] refs_nil t71 D71 c71 (by decide) ha

def D72 : List ℕ := [F, 715131458, F, F, 45723505944, 45678767914, 11408506945, 11408507041, F, 68719473576, F, F, F, F, F, F, F, F, F, 68715992488, F, 68705496424, F, 68663563688, F, 68484595968, F, 67824691723, F, 65498251179, 61919112107, 54402919167, 7113539585, 8589934603, 28588376320, 45812984584]

set_option maxRecDepth 100000 in
def t72 : Nd :=
  (.n 35 512 (.l 11453245551 57266231040) (.n 35 2048 (.l 11408506987 57288600448) (.n 35 33554432 (.l
 11408507051 57299784960) (.n 35 8192 (.l 11408506987 57288600448) (.n 35 10485760 (.l 11408507051 57276716288)
 (.n 35 524288 (.l 11408507051 57266754816) (.n 35 131072 (.l 11408507051 57266361600) (.n 35 32768 (.l
 11408507051 57266263296) (.n 1 576 (.n 25 22817013760 (.l 22861753027 45857723672) (.n 6 134217728 (.l
 22951231573 45689951658) (.n 7 134217728 (.l 22951231661 45689953090) (.n 33 8 (.l 11453245613 57266231106)
 (.n 27 2048 (.l 68182605995 178957568) (.n 27 512 (.l 45634027691 178957056) (.n 27 34359738370 (.l
 28454158421 34583435178) (.n 34 134217728 (.l 45634027691 22995971328) (.n 27 1 (.l 34538695415 34180781312)
 (.n 35 134217728 (.l 11274289335 57400448256) (.n 27 17179869184 (.l 17358826179 47065683224) (.n 27
 4294967296 (.l 21653793475 45991941400) (.n 27 1073741824 (.l 22727535299 45991941400) (.n 4 536870912 (.l
 23085449237 45276113770) (.n 6 536870912 (.l 23085449301 45276116394) (.n 29 134217728 (.l 27917287509
 35388741546) (.n 29 33554432 (.l 27917287509 35288078250) (.n 29 8388608 (.l 27917287509 35262912426) (.n 29
 2097152 (.l 27917287509 35256620970) (.n 29 524288 (.l 27917287509 35255048106) (.n 29 131072 (.l 27917287509
 35254654890) (.n 29 32768 (.l 27917287509 35254556586) (.n 29 8192 (.l 27917287509 35254532010) (.n 29 2048
 (.l 27917287509 35254525866) (.n 29 512 (.l 27917287509 35254523818) (.n 34 536870912 (.l 45097156693
 23264406442) (.n 29 1 (.l 35075566327 33643910400) (.n 35 536870912 (.l 10916375211 57803101504) (.n 29
 17179869184 (.l 17895697091 46528812312) (.n 29 4294967296 (.l 22190664387 46528812312) (.n 6 2147483648 (.l
 23622320213 43844457898) (.n 31 35030827010 (.l 25769803861 37536224682) .r))))))))))))))))))))))))))))))))
 (.n 9 17179869184 (.l 21474837165 47222271234) (.n 9 4294967296 (.l 21474837165 47222271234) (.n 9 1073741824
 (.l 22548578989 46148529410) (.n 9 268435456 (.l 22817014445 45880093954) (.n 9 67108864 (.l 22884123309
 45812985090) (.n 9 16777216 (.l 22900900525 45812985090) (.n 9 4194304 (.l 22905094829 45812985090) (.n 9
 1048576 (.l 22906143405 45812985090) (.n 9 262144 (.l 22906405549 45812985090) (.n 9 65536 (.l 22906471085
 45812985090) (.n 9 16384 (.l 22906487469 45812985090) (.n 9 4096 (.l 22906491565 45812985090) (.n 1 2048 (.l
 22906492931 45812982696) (.n 19 22900899840 (.l 22901598893 45813683458) (.n 19 4194304 (.l 22905793197
 45813683458) (.n 1 2097152 (.l 22907191299 45810898344) (.n 21 22900899840 (.l 22903696045 45815780610) (.n 1
 8388608 (.l 22909288451 45804596584) (.n 23 17179869184 (.l 21486021293 47233455362) (.n 23 4294967296 (.l
 21486021293 47233455362) (.n 23 1073741824 (.l 22559763117 46159713538) (.n 23 268435456 (.l 22828198573
 45891278082) (.n 23 67108864 (.l 22895307437 45824169218) (.n 1 33554432 (.l 22917677059 45779441064) (.n 25
 17179869184 (.l 21519575725 47199900930) (.n 25 4294967296 (.l 21519575725 47199900930) (.n 25 1073741824 (.l
 22593317549 46126159106) (.n 25 268435456 (.l 22861753005 45857723650) (.n 6 134217728 (.l 23018340437
 45689951658) (.n 7 134217728 (.l 22951231701 45678767914) (.n 27 34404477450 (.l 32749125717 34628173738) (.n
 32 134217728 (.l 62813896875 5816102144) (.n 34 134217728 (.l 45634027691 22995971328) (.n 27 1 (.l 178957013
 28812072192) (.n 35 134217728 (.l 11274289323 57400448256) (.n 1 134217728 (.l 22951231491 45678777768) (.n 27
 17179869184 (.l 17358826157 49213166850) (.n 27 4294967296 (.l 21653793453 47065683202) (.n 27 1073741824 (.l
 22727535277 45991941378) (.n 6 536870912 (.l 23085449301 45276113834) (.n 32 536870912 (.l 27917287509
 40444450218) (.n 34 536870912 (.l 45097156693 23264417706)
 .r)))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c72 : chk [D11, D20] D72 t72 = true := by decide +kernel

theorem g72 : Good D72 := fun a ha => chk_sound a [D11, D20] (refs_cons g11 (refs_cons g20 refs_nil)) t72 D72 c72 (by decide) ha

def D73 : List ℕ := [F, 45770345442, F, 22909288461, F, 178955048, 28902948959, 32928080047, F, F, F, 68719463291, F, 68719422459, F, 68719258619, F, 68718603259, F, 68715981819, F, 169869736, F, 68663553019, F, 68495785899, F, 67869431594, F, 65498251179, F, 54671354795, F, F, 34359738154, F]

set_option maxRecDepth 100000 in
def t73 : Nd :=
  (.n 1 64 .r (.n 6 8 (.l 93 45812984738) (.n 21 33554432 (.l 22909288461 45805297570) (.n 21 134217728 (.l
 22909288461 45771743138) (.l 28902948951 3495336)))))

set_option maxRecDepth 100000 in
theorem c73 : chk [D28] D73 t73 = true := by decide +kernel

theorem g73 : Good D73 := fun a ha => chk_sound a [D28] (refs_cons g28 refs_nil) t73 D73 c73 (by decide) ha

def D77 : List ℕ := [F, 45812984818, F, 42952468810, F, 45812288298, 11453071425, 11453245611, F, 45812982282, F, 68719462699, F, 68719419691, F, 68719248171, F, 68718559530, F, 68715981483, F, 68706893739, F, 68669145003, F, 68518150059, F, 67914170283, F, 65145847723, F, 55834492843, F, 11450450091, 28722353450, 45812984232]

set_option maxRecDepth 100000 in
def t77 : Nd :=
  (.n 9 8 (.l 45812809813 936) (.n 11 8 (.l 34359562325 34359741866) (.n 13 8 (.l 34359562325 34359750058) (.n
 15 8 (.l 34359562325 34359782826) (.n 17 8 (.l 34359562325 34359913898) (.n 34 40 (.l 45812809813 22906580906)
 (.n 9 34359738368 (.l 34270262357 34359739306) (.n 17 2 (.l 34359562325 34359913898) (.n 9 2 (.l 45812809813
 938) (.n 11 2 (.l 34359562325 34359741866) (.n 35 2048 (.l 11453244079 57266232656) (.n 1 2048 (.l 22906493955
 45812982696) (.n 3 2048 (.l 22906493965 45812982770) (.n 11 1 (.l 22900902581 45817181514) (.n 11 17179869184
 (.l 22900902581 45817181514) (.n 11 4294967296 (.l 22900902581 45817181514) (.n 5 2048 (.l 22906494005
 45812982730) (.n 11 1342177280 (.l 22900902581 45817181514) (.n 7 2048 (.l 22906493141 45812982570) (.n 11
 89128960 (.l 22906489525 45812987210) (.n 11 262144 (.l 22906489525 45812987210) (.n 11 65536 (.l 22906489525
 45812987210) (.n 11 16384 (.l 22906489525 45812987210) (.n 7 8192 (.l 22906495189 45812976426) (.n 34 2 (.l
 45812809813 22906582954) (.n 13 1 (.l 34359749333 28722517248) (.n 13 2 (.l 28633104469 34359752106) (.n 15 1
 (.l 34359782101 28722550016) (.n 15 2 (.l 28633071701 34359782314) (.n 35 8192 (.l 11453235371 57266238804)
 (.n 1 8192 (.l 22906494979 45812977064) (.n 3 8192 (.l 22906494989 45812976626) (.n 13 22905094144 (.l
 22905105077 45812995402) (.n 13 1048576 (.l 22906153653 45812995402) (.n 13 262144 (.l 22906415797
 45812995402) (.n 13 65536 (.l 22906481333 45812995402) (.n 7 32768 (.l 22906503381 45812954922) (.n 35 32768
 (.l 11453202603 57266263380) (.n 1 32768 (.l 22906503171 45812952488) (.n 3 32768 (.l 22906503181 45812952050)
 (.n 15 17179869184 (.l 17179912885 45813028170) (.n 15 4294967296 (.l 21474880181 45813028170) (.n 15
 1073741824 (.l 22548622005 45813028170) (.n 15 268435456 (.l 22817057461 45813028170) (.n 15 67108864 (.l
 22884166325 45813028170) (.n 15 16777216 (.l 22900943541 45813028170) (.n 15 4194304 (.l 22905137845
 45813028170) (.n 15 1048576 (.l 22906186421 45813028170) (.n 15 262144 (.l 22906448565 45813028170) (.n 7
 131072 (.l 22906536149 45812864810) (.n 35 131072 (.l 11453071531 57266361684) (.n 1 131072 (.l 22906535939
 45812856744) (.n 3 131072 (.l 22906535949 45812853746) (.n 17 22817013760 (.l 22817188533 45813159242) (.n 17
 67108864 (.l 22884297397 45813159242) (.n 17 16777216 (.l 22901074613 45813159242) (.n 17 4194304 (.l
 22905268917 45813159242) (.n 17 1048576 (.l 22906317493 45813159242) (.n 6 524288 (.l 22906929237 45812503978)
 (.n 7 524288 (.l 22906929365 45812504362) (.n 19 34359738410 (.l 34269560917 34360612266) (.n 19 131072 (.l
 45812285547 1004800) (.n 19 32768 (.l 45812285547 699136) (.n 19 8192 (.l 45812285547 699136) (.n 19 2560 (.l
 45812285547 699136) (.n 34 524288 (.l 45812285547 22907016448) (.n 19 1 (.l 34360437461 28990330112) (.n 35
 524288 (.l 11452547243 57266754900) (.n 1 524288 (.l 22906667011 45812463528) (.n 3 524288 (.l 22906667021
 45812460530) (.n 19 22817013760 (.l 22817712821 45813683530) (.n 19 67108864 (.l 22884821685 45813683530) (.n
 19 16777216 (.l 22901598901 45813683530) (.n 19 4194304 (.l 22905793205 45813683530) (.n 6 2097152 (.l
 22908239957 45811062186) (.n 21 524288 (.l 45810188395 4019456) (.n 21 172032 (.l 45810188395 2796288) (.n 21
 2048 (.l 45810188395 2796288) (.n 21 512 (.l 45810188395 2796288) (.n 35 2097152 (.l 11451148971 57268327680)
 (.n 1 2097152 (.l 22907191299 45810890152) (.n 3 2097152 (.l 22907191309 45810887666) (.n 21 22884122625 (.l
 22886918837 45815780682) (.n 21 16777216 (.l 22903696053 45815780682)
 .r))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c77 : chk [D53] D77 t77 = true := by decide +kernel

theorem g77 : Good D77 := fun a ha => chk_sound a [D53] (refs_cons g53 refs_nil) t77 D77 c77 (by decide) ha

def D76 : List ℕ := [F, 45812984818, F, 42952468810, F, 45812288298, 11453071425, 11453245611, F, 45812982282, F, 68719462699, F, 68719419691, F, 68719248171, F, 68718559530, F, 68715981483, F, 68706893739, F, 68669145003, F, 68518150059, F, 67914170283, F, 65145847723, F, 55834492843, F, 11453246123, 28722353450, 45812984744]

set_option maxRecDepth 100000 in
def t76 : Nd :=
  (.n 33 2863136769 (.l 11453245525 57266231210) (.n 33 174592 (.l 11453246037 57266230698) (.n 35 512 (.l
 11453245691 57266231040) .r)))

set_option maxRecDepth 100000 in
theorem c76 : chk [D77] D76 t76 = true := by decide +kernel

theorem g76 : Good D76 := fun a ha => chk_sound a [D77] (refs_cons g77 refs_nil) t76 D76 c76 (by decide) ha

def D75 : List ℕ := [F, 45812984818, F, 34362534154, F, 45812288298, 11453071457, 11453245611, F, 45812982282, F, 68719462699, F, 68719419691, F, 68719248171, F, 68718559530, F, 68715981483, F, 68706893739, F, 68669145003, F, 68518150059, F, 67914170283, F, 65145847723, F, 55834492843, F, 11453246123, 28722353450, 45812984744]

set_option maxRecDepth 100000 in
def t75 : Nd :=
  (.n 6 32 (.l 117 57267629322) .r)

set_option maxRecDepth 100000 in
theorem c75 : chk [D76] D75 t75 = true := by decide +kernel

theorem g75 : Good D75 := fun a ha => chk_sound a [D76] (refs_cons g76 refs_nil) t75 D75 c75 (by decide) ha

def D74 : List ℕ := [F, 45812984818, F, 34362534218, F, 8388640, 11453071465, 11453245611, F, 45812982282, F, 68719462699, F, 68719419691, F, 68719248171, F, 68718559531, F, 68715981483, F, 45803897002, F, 68669145003, F, 68518150059, F, 67914170283, F, 65145847723, F, 55834492843, F, 11453246123, 28722353450, 45812984744]

set_option maxRecDepth 100000 in
def t74 : Nd :=
  (.n 21 42949672970 (.l 22909288501 42953866570) (.n 21 536870912 (.l 22909288501 45638221130) (.n 21 134217728
 (.l 22913482805 45805993290) (.n 21 2147483648 (.l 22909288501 45101350218) (.n 17 1 (.l 174805 57276192042)
 (.n 21 33554432 (.l 22913482805 45805993290) (.n 6 8 (.l 28642902109 3495328) (.n 3 64 (.l 2796213
 57266230602) .r))))))))

set_option maxRecDepth 100000 in
theorem c74 : chk [D75] D74 t74 = true := by decide +kernel

theorem g74 : Good D74 := fun a ha => chk_sound a [D75] (refs_cons g75 refs_nil) t74 D74 c74 (by decide) ha

def D67 : List ℕ := [F, 715131458, F, 11450450826, 45723505944, 176161312, 11408506953, 11452547203, F, 68719473163, F, 68719462667, F, 68719419659, F, 68719247627, F, 68718559499, F, 68715970571, F, 68704796683, F, 68660756491, F, 68484595723, F, 67824691883, 67064124843, 65140337323, 61874373035, 54402919083, 41473277963, 11453246123, 28588376330, 45812984744]

set_option maxRecDepth 100000 in
def t67 : Nd :=
  (.n 3 11450450178 (.n 9 22905094145 (.l 22905094837 45813683530) (.n 9 1048576 (.l 22906143413 45812985162)
 (.n 9 262144 (.l 22906405557 45812985162) (.n 9 65536 (.l 22906471093 45812985162) (.n 9 16384 (.l 22906487477
 45812985162) (.n 9 4096 (.l 22906491605 45812985098) (.n 11 22906486785 (.l 22906489557 45812987146) (.n 9
 8192 (.l 22906499765 45812976970) (.n 13 1 (.l 22548589237 45834655050) (.n 13 17179869184 (.l 17179880117
 45812995402) (.n 13 4294967296 (.l 21474847413 45812995402) (.n 13 1073741824 (.l 22548589237 45812995402) (.n
 13 268435456 (.l 22817024693 45812995402) (.n 13 67108864 (.l 22884133557 45812995402) (.n 13 16777216 (.l
 22900910773 45812995402) (.n 13 4194304 (.l 22905105077 45812995402) (.n 13 1048576 (.l 22906153653
 45812995402) (.n 13 262144 (.l 22906415797 45812995402) (.n 13 65536 (.l 22906481365 45812995338) (.n 9 32768
 (.l 22906520245 45812952394) (.n 15 1 (.l 22906448565 45813028170) (.n 15 17179869184 (.l 17179912885
 45813028170) (.n 15 4294967296 (.l 21474880181 45813028170) (.n 15 1073741824 (.l 22548622005 45813028170) (.n
 15 268435456 (.l 22817057461 45813028170) (.n 15 67108864 (.l 22884166325 45813028170) (.n 15 16777216 (.l
 22900943541 45813028170) (.n 15 4194304 (.l 22905137845 45813028170) (.n 15 1048576 (.l 22906186421
 45813028170) (.n 15 262144 (.l 22906448597 45813028106) (.n 9 131072 (.l 22906602165 45812854090) (.n 17 1 (.l
 21475011253 46975505738) (.n 17 17179869184 (.l 17180043957 45813159242) (.n 17 4294967296 (.l 21475011253
 45813159242) (.n 17 1073741824 (.l 22548753077 45813159242) (.n 17 268435456 (.l 22817188533 45813159242) (.n
 17 67108864 (.l 22884297397 45813159242) (.n 17 16777216 (.l 22901074613 45813159242) (.n 17 4194304 (.l
 22905268917 45813159242) (.n 17 1048576 (.l 22906317525 45813159178) (.n 9 524288 (.l 22906929845 45812460874)
 (.n 19 1 (.l 22905793205 45813683530) (.n 19 17179869184 (.l 17180568245 45813683530) (.n 19 4294967296 (.l
 21475535541 45813683530) (.n 19 1073741824 (.l 22549277365 45813683530) (.n 19 268435456 (.l 22817712821
 45813683530) (.n 19 67108864 (.l 22884821685 45813683530) (.n 19 16777216 (.l 22901598901 45813683530) (.n 19
 4194304 (.l 22905793237 45813683466) (.n 7 2097152 (.l 22908240053 45810887498) (.n 9 2097152 (.l 22907191989
 45810888010) (.n 21 1 (.l 21477632693 46973408586) (.n 21 34359738368 (.l 34362534581 28635911498) (.n 21
 17179869184 (.l 21477632693 47241844042) (.n 21 4294967296 (.l 21477632693 47241844042) (.n 21 1073741824 (.l
 22551374517 46168102218) (.n 21 268435456 (.l 22819809973 45899666762) (.n 21 67108864 (.l 22886918837
 45832557898) (.n 21 16777216 (.l 22903696085 45815780618) (.n 1 134217728 (.n 6 8 (.l 17179869293 48765774722)
 (.n 25 22817013761 (.l 22861753045 45857723650) (.n 6 134217728 (.l 23018340437 45689951658) (.n 25 8 (.l
 22593317629 46126159106) (.n 25 34359738368 (.l 33822867541 34404477866) (.n 34 134217728 (.l 45634027605
 23085449130) (.n 34 8 (.l 45768245333 22951231402) (.n 34 2 (.l 45768245333 22951231402) (.n 25 2 (.l
 32950452309 34415662506) (.n 28 134217731 (.l 402653187 28498897664) (.n 30 134217731 (.l 1476395011
 28498897664) (.n 32 134217731 (.l 5771362307 28498897664) (.n 6 8589934592 (.l 25769803861 42770716074) (.n 32
 34359738368 (.l 28633115221 40086361514) (.n 28 17179869184 (.l 6979321949 51998184866) (.n 30 17179869184 (.l
 6979321949 53071926690) (.n 6 2147483648 (.l 23622320213 44918199722) (.n 30 536870912 (.l 18969438805
 49750037930) (.l 24338147925 44381328810))))))))))))))))))) (.n 1 33554432 (.n 6 8 (.l 17179869293
 48698665858) (.n 23 22817013761 (.l 22828198589 45891278082) (.n 23 8 (.l 11184813 57299784962) (.n 23
 34359738368 (.l 28621930581 34373719466) (.n 23 67108864 (.l 22895307437 45824169218) (.n 33 44739072 (.l
 11453246037 57266230698) (.n 33 32 (.l 11408506997 57288600322) (.n 23 2 (.l 32933675093 34373719466) (.n 33
 128 (.l 11419691701 57299784962) (.n 35 11419691176 (.l 22917677059 45785021864) (.l 11408506971
 57294190336))))))))))) (.n 1 8388608 (.n 6 8 (.l 17179869293 48681888642) (.n 21 8 (.l 2796205 57274619138)
 (.n 33 11184640 (.l 11453246037 57266230698) (.n 33 32 (.l 11442061429 57274619138) (.n 33 8 (.l 11442061405
 57274619138) (.n 21 2 (.l 28630319189 34363233706) (.n 33 128 (.l 11444857517 57274619202) (.n 35 11444158976
 (.l 22909288451 45805295360) (.l 11442061399 57272171944))))))))) (.n 23 34359738368 (.n 6 134217728 (.l
 23253221461 45108341674) (.n 6 10737418240 (.l 33642512469 34370923434) (.n 6 536870912 (.l 23085449301
 45108342186) (.n 1 536870912 (.l 22906491997 45812984738) .r)))) (.n 3 11274289154 (.n 5 8388608 .r (.n 7
 8388608 (.l 22909288629 45805294858) (.n 9 8388608 (.l 22909289173 45804596490) (.n 23 1 .r (.n 23 17179869184
 .r (.n 23 4294967296 .r (.n 23 1073741824 .r (.n 23 268435456 .r (.n 23 67108864 .r (.n 5 33554432 .r (.n 7
 33554432 .r (.n 9 33554432 (.l 22938649269 45779440970) (.n 25 1 (.l 22861753013 45857723722) (.n 25
 17179869184 (.l 22861753013 45857723722) (.n 25 4294967296 (.l 22861753013 45857723722) (.n 25 1073741824 (.l
 22861753013 45857723722) (.n 25 268435456 (.l 22861753045 45857723658) (.n 5 134217728 .r (.n 6 134217728 (.l
 22951231573 45678767530) (.n 7 134217728 (.l 22951231701 45678766890) (.n 9 134217728 (.l 23018341045
 45678767434) (.n 27 44739105 (.l 22727535285 45991941450) (.n 27 17179869184 (.l 17358826165 45991941450) (.n
 27 4294967296 (.l 21653793461 45991941450) (.n 27 1073741824 (.l 22727535317 45991941386) (.n 6 536870912 (.l
 23353884757 45276114346) (.n 27 128 (.l 22727535285 45991941450) (.n 7 536870912 (.l 23085449429 45276113706)
 (.n 25 8 (.l 34225520855 44739368) (.n 29 10912 (.l 33554432093 715833248) (.n 31 128 (.l 65140337195
 3579139520) (.n 32 8 (.l 62992853207 5726623528) (.n 33 128 (.l 54402918955 14316557760) (.n 34 134217728 (.l
 45634028203 23040709952) (.n 34 8 (.l 45812984023 22906492712) (.n 35 128 (.l 11453245995 57266230656) (.n 7 2
 (.l 22548578519 46170898216) (.n 33 2147483681 (.l 10737418413 57624144706) (.n 33 715827200 (.l 11453245653
 57266231082) (.n 33 8 (.l 10737418413 57624144706) (.n 9 2 (.l 45097156821 810) (.n 19 2 (.l 33732690133
 34360437546) (.n 21 2 (.l 33730592981 34362534698) (.n 23 2 (.l 33722204373 34370923306) (.n 25 2 (.l
 33688649941 34404477738) (.n 32 2 (.l 27917287637 40489015082) (.n 32 34359738368 (.l 27917287637 40489015082)
 (.n 34 2 (.l 45097156821 23443363626) (.n 6 8 (.l 34359738461 34182881024) (.n 33 512 (.l 11453246037
 57266230698) (.n 35 32 .r .r))))))))))))))))))))))))))))))))))))))))))))))))))) (.n 7 11274289154 (.n 27
 2785280 (.l 33822867631 178957056) (.n 27 2048 (.l 33822867631 178957056) (.n 27 8192 (.l 33822867631
 178957056) (.n 27 512 (.l 33822867631 178957056) (.n 27 33554432 (.l 33822867627 190142208) (.n 27 8388608 (.l
 33822867631 178957056) (.n 34 8 (.l 45634027735 23082652936) (.n 3 167772416 (.n 23 1 .r (.n 23 17179869184 .r
 (.n 23 4294967296 .r (.n 23 1073741824 .r (.n 23 268435456 .r (.n 23 67108864 .r (.n 3 134217984 (.n 25 1 (.l
 22593317557 46126159178) (.n 25 17179869184 (.l 17224608437 45857723722) (.n 25 4294967296 (.l 21519575733
 45857723722) (.n 25 1073741824 (.l 22593317557 45857723722) (.n 25 268435456 (.l 22861753013 45857723722) (.n
 6 134217728 (.l 22951231573 45678767018) (.n 27 128 (.l 28454158429 223696768) (.n 29 128 (.l 67824691755
 894784896) (.n 31 128 (.l 65140337215 3579139520) (.n 33 128 (.l 54402918975 14316557760) (.n 35 128 (.l
 11453246075 57266230656) (.n 7 2 (.l 22884122839 45818576680) (.n 34 2 (.l 45634027733 23001562922) (.n 6 8
 (.l 34359738493 29980884736) (.n 25 10 (.l 28655485013 34404477866) (.n 3 134217728 (.l 22951231501
 45679468354) .r)))))))))))))))) (.n 25 9 (.l 41943053 46932863970) (.n 25 17179869184 (.l 17221812237
 46932863970) (.n 25 4294967296 (.l 21516779533 46932863970) (.n 25 1073741824 (.l 22858956813 45859122146) (.n
 25 268435456 (.l 22858956813 45859122146) (.n 6 134217728 (.l 22951231573 45678767018) (.n 23 134217728 (.l
 22917677069 45780131682) (.n 27 1 (.l 21650997261 47067081698) (.n 27 17179869184 (.l 21650997261 47067081698)
 (.n 27 4294967296 (.l 21650997261 47067081698) (.n 27 1073741824 (.l 22724739085 45993339874) (.n 6 536870912
 (.l 23353884757 45278909866) (.n 23 11274289154 (.l 22917677069 45645914050) (.n 1 536870912 (.l 22828198573
 45857723650) (.n 6 10737418240 (.l 28940697685 34373719978) .r)))))))))))))))))))))) (.n 21 33554432 (.l
 22909288461 45805297634) (.n 25 9 (.l 21516779533 46932863970) (.n 25 17179869184 (.l 17221812237 46932863970)
 (.n 25 4294967296 (.l 21516779533 46932863970) (.n 25 1073741824 (.l 22858956813 45859122146) (.n 25 268435456
 (.l 22858956813 45859122146) (.n 6 134217728 (.l 22951231573 45691349930) (.n 21 134217728 (.l 22926065677
 45771743202) (.n 27 1 (.l 21650997261 47067082722) (.n 27 17179869184 (.l 21650997261 47067082722) (.n 27
 4294967296 (.l 21650997261 47067082722) (.n 27 1073741824 (.l 22724739085 45993340898) (.n 6 536870912 (.l
 23353884757 45287298986) (.n 21 11274289154 (.l 23014146061 45637525474) (.n 6 10737418240 (.l 28651290709
 2796456) (.n 27 128 (.l 51539607661 223696768) .r)))))))))))))))))))))))) (.n 27 22590521505 (.l 22724739245
 45993339714) (.n 6 536870912 (.l 23353884757 45290094506) (.n 21 11274289154 (.l 23064477877 45637525314) (.n
 34 536870912 (.l 45276113579 23443363136) (.n 5 8388608 (.n 25 1 (.l 22858956845 45859122114) (.n 25 8 (.l
 22858956845 45859122114) (.n 23 9 (.l 22892511277 45825567682) (.n 23 17179869184 .r (.n 25 17179869184 (.l
 22858956845 45859122114) (.n 25 5368709120 (.l 22858956845 45859122114) (.n 23 5368709120 .r (.n 23 67108864
 .r (.n 3 33554432 .r (.n 25 268435456 (.l 22858956845 45859122114) (.n 3 134217728 .r (.n 23 268435456 .r (.n
 23 134217728 (.l 23026729013 45692051266) (.n 6 134217728 (.l 23039311957 45645212586) (.n 3 256 .r (.n 27
 2099712 (.l 33621540989 192241408) (.n 27 524288 (.l 33621540989 190665984) (.n 27 8192 (.l 33285996669
 190149888) (.n 27 131072 (.l 33621540989 190272768) (.n 27 32768 (.l 33285996669 190174464)
 .r)))))))))))))))))))) (.n 7 8388608 (.l 22913482965 45804596010) (.n 23 11274289154 (.l 23072866485
 45645913922) (.n 23 17179869185 .r (.n 3 8388608 .r (.n 23 4294967296 (.l 22895307445 45824169290) (.n 23
 1073741824 (.l 22895307445 45824169290) (.n 23 268435456 (.l 22895307445 45824169290) (.n 23 67108864 (.l
 22895307445 45824169290) (.n 1 538970624 (.n 6 8 (.l 93 45812984738) (.n 34 10 (.l 45812984405 22906492330)
 (.n 25 11 (.l 34404477663 29483160832) (.n 23 8 (.l 29444014165 34373719466) (.n 7 33554432 (.l 22934454445
 45779430146) (.n 3 33554432 (.l 22934454285 45779430146) (.n 25 21474836480 (.l 22861753013 45857723658) (.n
 25 1073741824 (.l 22861753013 45857723658) (.n 25 268435456 (.l 22861753013 45857723658) (.l 22951231661
 45678766850)))))))))) .r))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.n 27
 32 (.l 68495780495 223696224) (.n 29 32 (.l 67824691855 894784864) (.n 31 32 (.l 65140337295 3579139424) (.n
 33 32 (.l 54402919051 14316557684) (.n 35 32 (.l 11453246091 57266230624) (.n 7 2097152 (.n 21 1 (.l 2793685
 46956632874) (.n 21 17179869184 (.l 17182662869 46100994858) (.n 21 4294967296 (.l 21477630165 46100994858)
 (.n 21 1073741824 (.l 22551371989 45832559402) (.n 21 268435456 (.l 22819807445 45832559402) (.n 21 67108864
 (.l 22886916309 45832559402) (.n 5 8388608 .r (.n 23 1 (.l 11182293 46159716138) (.n 23 17179869184 (.l
 17191051477 46159716138) (.n 23 4294967296 (.l 21486018773 46159716138) (.n 23 1073741824 (.l 22559760597
 46159716138) (.n 23 268435456 (.l 22828196053 45891280682) (.n 5 33554432 .r (.n 25 1 (.l 44728533
 45857725226) (.n 25 17179869184 (.l 17224597717 45857725226) (.n 25 4294967296 (.l 21519565013 45857725226)
 (.n 25 1073741824 (.l 22593306837 45857725226) (.n 25 268435456 (.l 22861742293 45857725226) (.n 5 134217728
 .r (.n 6 134217728 (.l 23018340437 45689954218) (.n 27 22593316993 (.l 22727534805 45991941930) (.n 6
 536870912 (.l 23353884757 45287301034) (.n 29 17358127233 (.l 22190661845 46528813866) (.n 31 715128961 (.l
 20043178197 48676297514) (.n 29 698368 (.l 29326573679 727362816) (.n 29 4294967296 (.l 22190653653
 46528813866) (.n 6 2147483648 (.l 24696062037 43676688298) (.n 31 696320 (.l 25769803867 3579491584) (.n 31
 17179869184 (.l 20043178197 48676298538) (.n 6 8589934592 (.l 30064771157 37234237354) (.n 1 2560 (.l 93
 57266232066) (.n 19 21474836489 (.l 21475535533 46887425346) (.n 19 1073741824 (.l 22905793197 45813683522)
 (.n 19 268435456 (.l 22905793197 45813683522) (.n 19 67108864 (.l 22905793197 45813683522) (.n 19 16777216 (.l
 22905793197 45813683522) (.n 19 4194304 (.l 22905793197 45813683522) (.l 22907191509
 45810898730)))))))))))))))))))))))))))))))))))))) (.n 5 8388608 .r (.n 7 8388608 (.n 23 1 (.l 8388821
 46966418218) (.n 23 17179869184 (.l 17188258005 46161111850) (.n 23 4294967296 (.l 21483225301 46161111850)
 (.n 23 1073741824 (.l 22556967125 45892676394) (.n 23 268435456 (.l 22825402581 45892676394) (.n 5 33554432 .r
 (.n 25 22817013761 (.l 22858957013 45859823402) (.n 5 134217728 .r (.n 6 134217728 (.l 23018340437
 45691363242) (.n 27 22593316993 (.l 22727534805 45991941930) (.n 6 536870912 (.l 23353884757 45322264490) (.n
 29 17356030081 (.l 22187868373 46530210602) (.n 29 8192 (.l 29348942943 715828128) (.n 29 4294967296 (.l
 22187868373 46530912042) (.n 6 2147483648 (.l 24696062037 43711651754) (.n 31 17179869184 (.l 20040384725
 48678395690) (.n 34 134217728 (.l 45634027627 23042807040) (.n 34 536870912 (.l 45097156715 23443363072) (.n
 34 2147483648 (.l 42949673055 25053975968) (.n 34 8589934592 (.l 37223049951 31496426752) (.l 45810188501
 22906492714))))))))))))))))))))) (.n 5 33554432 (.n 23 22817013761 (.l 22828198613 45891278122) .r) (.n 7
 33554432 .r (.n 5 134217728 (.n 25 21474836481 (.l 21519575765 47199900970) (.n 25 1073741824 (.l 22593317589
 46126159146) .r)) (.n 25 8 (.l 68652368087 55924520) (.n 27 128 (.l 68495780407 223696320) (.n 29 128 (.l
 67824691775 894784960) (.n 31 128 (.l 65140337215 3579139520) (.n 32 8 (.l 62948114647 5748992808) (.n 33 128
 (.l 54402918975 14316557760) (.n 34 8 (.l 45768245463 22951229224) (.n 35 128 (.l 11453246043 57266230656) (.n
 7 2 (.l 215 45880114984) (.n 33 2863310849 (.l 11453245653 57266231082) (.n 9 2 (.l 45768245461 810) (.n 19
 34359738370 (.l 28588376277 34360437546) (.n 21 34359738370 (.l 28588376277 34362534698) (.n 23 34359738370
 (.l 28588376277 34370923306) (.n 25 34359738370 (.l 28588376277 34404477738) (.n 32 2 (.l 28588376277
 40086361898) (.n 32 34359738368 (.l 28588376277 40086361898) (.n 34 2 (.l 45768245461 22928861994) (.n 6 8 (.l
 93 34337412512) (.n 9 1 (.l 695 34337369344) (.n 19 1 (.l 34360437419 34046563584) (.n 21 1 (.l 34362534571
 34046563584) (.n 23 1 (.l 34370923179 34046563584) (.n 25 1 (.l 34404477611 34046563584) (.n 33 512 (.l
 11453246037 57266230698) .r)))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c67 : chk [D56, D41, D68, D42, D70, D43, D71, D72, D14, D73, D74, D69, D57, D61] D67 t67 = true := by decide +kernel

theorem g67 : Good D67 := fun a ha => chk_sound a [D56, D41, D68, D42, D70, D43, D71, D72, D14, D73, D74, D69, D57, D61] (refs_cons g56 (refs_cons g41 (refs_cons g68 (refs_cons g42 (refs_cons g70 (refs_cons g43 (refs_cons g71 (refs_cons g72 (refs_cons g14 (refs_cons g73 (refs_cons g74 (refs_cons g69 (refs_cons g57 (refs_cons g61 refs_nil)))))))))))))) t67 D67 c67 (by decide) ha

def D65 : List ℕ := [F, 715131618, F, 11450450826, 2684704024, 178258464, 11453071433, 11452547243, F, 68719473163, F, 68719462667, F, 68719419659, F, 68719247627, F, 68718559243, F, 68715970603, 68712136715, 68705495723, 68692213771, 68663552683, 68613046367, 68495780523, 68294279263, 67824691883, 67085795339, 65140337323, 61918412811, 54402919083, 41517318155, 11453246123, 28632416522, 45812984744]

set_option maxRecDepth 100000 in
def t65 : Nd :=
  (.n 1 715131456 (.n 7 40 (.l 22906142893 45812984642) (.n 6 33554432 (.n 25 22817013761 (.l 22850568277
 45857725354) (.n 25 8388608 (.l 21519532117 46528834474) (.n 25 2795520 (.l 21519575125 46931466154) (.n 25
 512 (.l 44739157 57266230698) (.n 27 22582132737 (.l 22727534677 45991942058) (.n 27 2796032 (.l 178956885
 57266230698) (.n 34 8 (.l 45801799765 22906492842) (.n 34 2097152 (.l 45801799765 22909288362) (.n 34 8388608
 (.l 45801799765 22917676970) (.n 34 2 (.l 45801799765 22906492842) (.n 29 178956801 (.l 22190664277
 46528812458) (.n 4 536870912 (.l 23353884693 45326445482) (.n 23 2796203 (.l 34370923263 34348553472) (.n 23
 34359738368 (.l 34370923223 34348553472) (.n 25 536870912 (.l 23119003733 45332035498) (.n 29 17179869184 (.l
 17895696469 46528812970) (.n 29 4294967296 (.l 22190663765 46528812970) (.n 4 2147483648 (.l 23622320149
 43855641514) (.n 31 715827713 (.l 2863311445 57266230698) (.n 25 2147483648 (.l 23655874645 43989858218) (.n
 31 17179869184 (.l 20043180117 48676296618) (.n 25 8589934592 (.l 25814542421 37938877866) (.n 23 134217728
 (.l 22917677141 45785011626) (.n 23 536870912 (.l 22917677141 45785021354) (.n 23 8589934592 (.l 23454548053
 45113932714) (.n 23 2147483648 (.l 22917677141 45785021354) (.n 5 167772160 (.l 22895307477 45824169258) (.n 1
 704643072 (.l 22895307437 45824169218) (.n 33 2863310849 (.l 11453245525 57266231210) (.n 25 8 (.l 23432178371
 55923992) (.n 1 64 .r (.n 33 512 (.l 11453246037 57266230698) (.n 35 11442061312 (.l 22895307435 45824169216)
 (.n 25 34359738368 (.l 55879314005 11497985450) (.n 25 32 (.l 33554549 57271823234) (.n 25 2 (.l 17213423703
 49090133928) (.l 57255045677 55924096))))))))))))))))))))))))))))))))))))) (.n 6 8388608 .r (.n 6 2621440 (.n
 21 22817710113 (.l 22819807349 45899667338) (.n 21 2048 (.l 2795605 57266231210) (.n 23 22819635201 (.l
 22895307349 45824169386) (.n 21 512 (.l 2796117 57266230698) (.n 23 174080 (.l 11184213 57266230698) (.n 23
 512 (.l 11184725 57266230698) (.n 27 22593316865 (.l 22727534677 45991942058) (.n 4 536870912 (.l 23353884693
 45320853418) (.n 21 67108864 (.l 22886918229 45824169898) (.n 21 536870912 (.l 23088070741 45320853418) (.n 21
 16777216 (.l 22903695445 45815781290) (.n 27 512 (.l 178956885 57266230698) (.n 22 8 (.l 22912084565
 45807392170) (.n 24 8 (.l 22928861781 45790614954) (.n 17 8 (.l 22907715669 45810363306) (.n 20 8 (.l
 23268600407 1398184) (.n 22 2 (.l 22912084565 45807392170) (.n 23 67108864 (.l 22895306837 45824169898) (.n 25
 11010049 (.l 44738645 57266231210) (.n 21 33554432 (.l 22920473173 45782226346) (.n 23 536870912 (.l
 23096459349 45287391146) (.n 25 22548578304 (.l 22593316949 45857724330) (.n 25 131072 (.l 44738645
 57266231210) (.n 25 40960 (.l 44738645 57266231210) (.n 25 2048 (.l 44738645 57266231210) (.n 25 536870912 (.l
 23130188373 45320852906) (.n 25 268435456 (.l 22861752405 45857724330) (.n 21 134217728 (.l 23222288469
 45153081258) (.n 25 512 (.l 44739157 57266230698) (.n 29 178956801 (.l 715827797 57266230698) (.n 29
 17179869184 (.l 17895696469 46528812970) (.n 29 4294967296 (.l 22190663765 46528812970) (.n 4 2147483648 (.l
 24696061973 43682977706) (.n 21 2147483648 (.l 23625116245 43676685738) (.n 23 2147483648 (.l 23633504853
 43676685738) (.n 25 2147483648 (.l 23667059285 43710240170) (.n 27 2147483648 (.l 23801277013 43844457898) (.n
 31 17895522305 (.l 20043180117 48676296618) (.n 21 8589934592 (.l 25772425301 37234327466) (.n 23 8589934592
 (.l 25780813909 37234327466) (.n 25 8589934592 (.l 25814368341 37267876778) (.n 27 8589934592 (.l 25948586069
 37402094506) (.n 29 8589934592 (.l 26485456981 37938965418) (.n 31 131072 (.l 2863310933 57266231210) (.n 31
 32768 (.l 2863310933 57266231210) (.n 31 10240 (.l 2863310933 57266231210) (.n 31 512 (.l 2863311445
 57266230698) (.n 33 2863311361 (.l 11453246037 57266230698) (.n 21 34359738368 (.l 51542403669 11456042410)
 (.n 25 34359738368 (.l 51584346709 11497985450) (.n 27 34359738368 (.l 51718564437 11632203178) (.n 29
 34359738368 (.l 52255435349 12169074090) (.n 31 34359738368 (.l 54402918997 14316557738) (.n 9 2 (.l
 45812809813 938) (.n 9 34359738368 (.l 22907889749 45810189226) (.n 17 10737418242 (.l 23008706645
 45097342378) (.n 17 8388608 (.l 22907715669 45810363306) (.n 17 34359738368 (.l 23008706645 34359924138) (.n
 19 8 (.l 23621446339 873752) (.n 20 2 (.l 22907890261 45811586474) (.n 20 8388608 (.l 22907890261 45811586474)
 (.n 20 134217728 (.l 22907890261 45811586474) (.n 20 33554432 (.l 22907890261 45811586474) (.n 20 536870912
 (.l 22907890261 45811586474) (.n 20 2147483648 (.l 22907890261 45811586474) (.n 20 8589934592 (.l 22907890261
 45811586474) (.n 20 34359738368 (.l 22907890261 45811586474) (.n 22 2147483648 (.l 22995796053 45102750634)
 (.n 22 33554432 (.l 22911909973 45807393706) (.n 9 16777216 (.l 68659183701 50332586) (.n 20 16777216 (.l
 68659358293 51729834) (.n 22 134217728 (.l 22912082005 45773839274) (.n 22 8589934592 (.l 22995968085
 42955266986) (.n 22 34359738368 (.l 22995968085 34365332394) (.n 22 536870912 (.l 22995968085 45639621546) (.n
 24 8388608 (.l 57347320543 30758144) (.n 24 2147483650 (.l 22995968085 45119527850) (.n 24 8589934592 (.l
 22995968085 42972044202) (.n 24 34359738368 (.l 22995968085 34382109610) (.n 24 134217728 (.l 22928859221
 45790616490) (.n 9 67108864 (.l 34114895957 34561065898) (.n 17 67108864 (.l 57741738069 235066794) (.n 20
 67108864 (.l 34119090261 34562464682) (.n 22 67108864 (.l 34119262293 34566658986) (.n 26 8 (.l 57355706453
 89480106) (.n 26 33554432 (.l 57322154751 123032832) (.n 26 8388608 (.l 57347320543 97867008) (.n 26 536870914
 (.l 22995968085 45723507626) (.n 9 268435456 (.l 67736436821 805307306) (.n 17 268435456 (.l 67736764501
 805492138) (.n 20 268435456 (.l 67757408341 806706090) (.n 22 268435456 (.l 67757580373 810900394) (.n 28
 33554432 (.l 57590590207 391468288) (.n 28 134217728 (.l 51584346879 492131584) (.n 28 8388608 (.l 57615755999
 366302464) (.n 28 8 (.l 57624141909 357915562) (.n 28 2 (.l 57624141909 357915562) (.n 28 2147483648 (.l
 23264403541 45455072170) (.n 9 1073741824 (.l 64783646805 3221226410) (.n 17 1073741824 (.l 64788168789
 3221411242) (.n 20 1073741824 (.l 64804618325 3222625194) (.n 22 1073741824 (.l 64804790357 3226819498) (.n 30
 536870912 (.l 51718564607 1968526592) (.n 30 134217728 (.l 58563668735 1565873408) (.n 30 8388608 (.l
 58689497823 1440044288) (.n 30 33554432 (.l 58664332031 1465210112) (.n 30 8 (.l 58697883733 1431657386) (.n
 30 2 (.l 58697883733 1431657386) (.n 30 8589934592 (.l 24338145365 44381330346) (.n 9 4294967296 (.l
 52972486741 12884902826) (.n 17 4294967296 (.l 52972814421 12885087658) (.n 20 4294967296 (.l 52972661333
 15746815402) (.n 22 4294967296 (.l 52993630293 12890495914) (.n 32 134217728 (.l 62858636031 5860840704) (.n
 32 33554432 (.l 62959299327 5760177408) (.n 32 2147483648 (.l 52255435519 7874106624) (.n 32 8388608 (.l
 62984465119 5735011584) (.n 32 536870912 (.l 62455982847 6263493888) (.n 32 8 (.l 62992851029 5726624682) (.n
 32 2 (.l 62992851029 5726624682) (.n 32 34359738368 (.l 28633112661 40086363050) (.n 17 17179869184 (.l
 5728174165 62990243242) (.n 20 17179869184 (.l 5728021077 62991455658) (.n 22 17179869184 (.l 5732212821
 51545201578) (.n 34 8 (.l 45812981845 22906493866) (.n 34 2 (.l 45812981845 22906493866) (.n 7 2 (.l
 34359738543 34359039232) (.n 9 1 (.l 693 28638620992) (.n 9 1048576 (.l 34361049781 34358340864) (.n 17 1 (.l
 174781 28637484352) (.n 9 262144 (.l 34361049771 34358342912) (.n 9 65536 (.l 34361115307 34358340864) (.n 9
 16384 (.l 34361131691 34358340864) (.n 9 4096 (.l 1397461 28637310208) (.n 1 2048 (.l 1399811 28637307816) (.n
 17 1048576 (.l 1223341 28633289984) (.n 6 524288 (.l 22885957717 45825086890) (.n 19 35 (.l 699127
 28638008576) (.n 19 34359738368 (.l 22907191381 34360612266) (.n 19 33554432 (.l 22907191381 45802673578) (.n
 19 16777216 (.l 6291541 57261512106) (.n 19 201326592 (.l 17186160725 45836228010) (.n 19 8589934592 (.l
 22907191381 42950546858) (.n 19 4294967296 (.l 6291541 55835448746) (.n 19 1073741824 (.l 6291541 56909190570)
 (.n 19 268435456 (.l 6291541 57177626026) (.n 19 2147483648 (.l 22907191381 45098030506) (.n 19 536870912 (.l
 22907191381 45634901418) (.n 19 17179869184 (.l 6291541 51540481450) (.n 19 8388608 (.l 22907191381
 45811062186) (.n 22 1 .r (.n 1 536870912 (.l 22905793197 45813683458) (.n 1 33554432 (.l 22905793197
 45813683458) (.n 1 134217728 (.l 22905793197 45813683458) (.n 1 8388608 (.l 22905793197 45813683458) (.n 7
 33554432 (.l 46019903701 7689472) (.n 7 134217728 (.l 45768245461 7689472) (.n 7 536870912 (.l 48855253205
 7689472) (.n 7 2147483648 (.l 23622320341 7689472) (.n 7 8589934592 (.l 25769803989 7689472) (.n 7 8388608 (.l
 62990057643 7689536) (.n 1 2097152 (.l 22905793245 45813683458) (.n 21 136 (.l 2795693 57266231106)
 .r)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
 (.n 19 32 (.l 34358689883 873888) (.n 21 699008 (.l 28630319197 3932064) (.n 21 32 (.l 28630319199 3496864)
 (.n 23 2796160 (.l 28621930589 16514976) (.n 23 32 (.l 34314649691 11185056) (.n 25 11184768 (.l 28588376157
 66846592) (.n 25 32 (.l 34314649691 44739488) (.n 28 33554432 (.l 67243081835 391468288) (.n 28 8388608 (.l
 33990639723 363506560) (.n 28 2097152 (.l 33957085291 380283776) (.n 30 33554432 (.l 67243081835 1465210112)
 (.n 30 8388608 (.l 32916897899 1437248384) (.n 30 2097152 (.l 32883343467 1454025600) (.n 32 10485760 (.l
 62981668971 5737108736) (.n 32 33554432 (.l 62948114539 5760177408) (.n 34 10485760 (.l 45768245339
 22950532352) (.n 34 33554432 (.l 45768245339 22940046592) (.n 5 2097152 (.n 19 1 (.l 22905793237 45813683498)
 (.n 19 17179869184 (.l 17180568277 51538908458) (.n 19 4294967296 (.l 21475535573 45901763882) (.n 19
 1073741824 (.l 22549277397 46170199338) (.n 19 268435456 (.l 22817712853 45901763882) (.n 19 67108864 (.l
 22884821717 45834655018) (.n 19 16777216 (.l 22905793237 45813683498) .r))))))) .r)))))))))))))))))))))) (.n 6
 8 (.l 93 45812987298) (.n 17 8 (.l 34337194069 34359915946) (.n 17 34359738368 (.l 34337194069 34359915946)
 (.n 19 8 (.l 34358864547 873816) (.n 21 8 (.l 68715981475 3495256) (.n 23 8 (.l 68705495715 13981016) (.n 25 8
 (.l 68663552675 55924056) (.n 27 8 (.l 68495780515 223696216) (.n 29 8 (.l 67824691875 894784860) (.n 34 8 (.l
 45812984483 22906492248) (.n 34 2 (.l 45812984405 22906492330) (.n 9 1 (.l 34359739127 34359737600) (.n 11 1
 (.l 34359741175 34359735552) (.n 13 1 (.l 34359749367 34359727360) (.n 15 1 (.l 34359782135 34359694592) (.n
 17 1 (.l 34359913207 34359563520) (.n 19 1 (.l 34360437495 34359039232) (.n 19 32 (.l 34360437495 34359039232)
 (.n 3 512 (.n 17 22817013760 (.l 22817188365 45859296674) (.n 17 67108864 (.l 22901074445 45817353634) (.n 17
 16777216 (.l 22901074445 45813159330) (.n 17 4194304 (.l 22905268749 45813159330) (.n 17 1048576 (.l
 22906317325 45813159330) (.n 6 524288 (.l 22906667093 45812471210) (.n 19 22900899840 (.l 22901598733
 45815780770) (.n 19 4194304 (.l 22905793037 45813683618) (.n 6 2097152 (.l 22907191381 45810887594) (.n 21
 22901598721 (.l 22903695885 45815780770) (.n 6 8388608 (.l 22909288533 45804596138) (.n 23 22886918657 (.l
 22895307277 45824169378) (.n 6 33554432 (.l 22917677141 45779430314) (.n 25 22828198401 (.l 22861752845
 45857723810) (.n 6 134217728 (.l 22951231573 45678767018) (.n 27 44739073 (.l 178956813 57266230690) (.n 27
 17179869184 (.l 17358825997 45991941538) (.n 27 4294967296 (.l 21653793293 45991941538) (.n 27 1073741824 (.l
 22727535117 45991941602) (.n 6 536870912 (.l 23085449301 45276113834) (.n 29 178956801 (.l 715827725
 46528812450) (.n 29 17179869184 (.l 17895696909 46528812450) (.n 29 4294967296 (.l 22190664205 46528812450)
 (.n 6 2147483648 (.l 24696062037 43665501098) (.n 31 715827713 (.l 2863311373 48676296098) (.n 31 17179869184
 (.l 20043180557 48676296098) (.l 25769803861 37223050154))))))))))))))))))))))))))) (.n 5 512 (.n 17
 22900899840 (.l 22901074485 45813159306) (.n 17 5242880 (.l 22906317365 45813159306) (.n 6 524288 (.l
 22906667093 45812460458) (.n 19 17179869184 (.l 22817712693 45815780746) (.n 19 4294967296 (.l 22817712693
 45815780746) (.n 19 1073741824 (.l 22817712693 45815780746) (.n 19 268435456 (.l 22817712693 45815780746) (.n
 19 67108864 (.l 22884821557 45815780746) (.n 19 16777216 (.l 22901598773 45815780746) (.n 19 4194304 (.l
 22905793077 45813683594) (.n 6 2097152 (.l 22907191381 45810888106) (.n 21 22817712673 (.l 22819809845
 45899666826) (.n 21 67108864 (.l 22903695925 45815780746) (.n 21 16777216 (.l 22903695925 45815780746) (.n 3
 8388608 (.l 22909288461 45805295090) (.n 6 8388608 (.l 22909288533 45804596138) (.n 23 2796065 (.l 17191053877
 45824169354) (.n 23 17179869184 (.l 22559762997 45824169354) (.n 23 4294967296 (.l 22559762997 45824169354)
 (.n 23 1073741824 (.l 22559762997 45824169354) (.n 23 268435456 (.l 22828198453 45891278218) (.n 23 67108864
 (.l 22895307317 45824169354) (.n 3 33554432 (.l 22917677069 45780129266) (.n 6 33554432 (.l 22917677141
 45779430314) (.n 25 11184673 (.l 17224608309 45857723786) (.n 25 17179869184 (.l 22593317429 45857723786) (.n
 25 4294967296 (.l 22593317429 45857723786) (.n 25 1073741824 (.l 22861752885 45857723786) (.n 25 268435456 (.l
 22861752885 45857723786) (.n 3 134217728 (.l 22951231501 45679465970) (.n 6 134217728 (.l 22951231573
 45678767018) (.n 27 44739105 (.l 178956853 68540519818) (.n 27 17179869184 (.l 22727535157 45991941514) (.n 27
 4294967296 (.l 22727535157 45991941514) (.n 27 1073741824 (.l 22727535157 45991941514) (.n 3 536870912 (.l
 23085449229 45276113826) (.n 6 536870912 (.l 23085449301 45276113834) (.n 29 178956833 (.l 17895696949
 46528812426) (.n 29 17179869184 (.l 17895696949 46528812426) (.n 29 4294967296 (.l 22190664245 46528812426)
 (.n 3 2147483648 (.l 23622320141 43665501090) (.n 6 2147483648 (.l 24696062037 43665501098) (.n 31 715827745
 (.l 20043180597 48676296074) (.n 31 17179869184 (.l 20043180597 48676296074) (.l 25769803861
 37223050154))))))))))))))))))))))))))))))))))))))))))))) (.n 9 17179869184 (.l 17179869909 45901763882) (.n 9
 4294967296 (.l 21474837205 45901763882) (.n 9 1073741824 (.l 22548579029 45901763882) (.n 9 268435456 (.l
 22817014485 45901763882) (.n 9 67108864 (.l 22884123349 45834655018) (.n 9 16777216 (.l 22900900565
 45817877802) (.n 9 4194304 (.l 22905094869 45813683498) (.n 9 1048576 (.l 22906143445 45813159210) (.n 9
 262144 (.l 22906405589 45813028138) (.n 9 65536 (.l 22906471125 45812995370) (.n 9 16384 (.l 22906487509
 45812987178) (.n 9 4096 (.l 22906491605 45812985130) (.n 11 22906486784 (.l 22906489557 45812987178) (.n 9
 8192 (.l 22906495701 45812976938) (.n 13 22906470400 (.l 22906481365 45812995370) (.n 9 32768 (.l 22906503893
 45812952362) (.n 15 22817013760 (.l 22817057493 45901763882) (.n 15 67108864 (.l 22884166357 45834655018) (.n
 15 16777216 (.l 22900943573 45817877802) (.n 15 4194304 (.l 22905137877 45813683498) (.n 15 1048576 (.l
 22906186453 45813159210) (.n 15 262144 (.l 22906448597 45813028138) (.n 9 131072 (.l 22906536661 45812854058)
 (.n 17 22906142720 (.l 22906317525 45813159210) (.n 6 524288 (.l 22906667093 45812460458) (.n 9 524288 (.l
 22906667733 45812462890) (.n 19 17179869184 (.l 17180568277 45813683498) (.n 19 4294967296 (.l 21475535573
 45813683498) (.n 19 1073741824 (.l 22549277397 45813683498) (.n 19 268435456 (.l 22817712853 45813683498) (.n
 19 67108864 (.l 22884821717 45813683498) (.n 19 16777216 (.l 22901598933 45813683498) (.n 19 4194304 (.l
 22905793237 45813683498) (.n 5 2097152 (.l 22907191349 45810887626) (.n 9 2097152 (.l 22908240597 45810887978)
 (.n 21 22549277313 (.l 22551374549 46084216106) (.n 21 268435456 (.l 22903696085 45815780650) (.n 21 67108864
 (.l 22903696085 45815780650) (.n 21 16777216 (.l 22903696085 45815780650) (.n 3 8388608 (.l 22909288461
 45804596146) (.n 6 2097152 (.l 22907889749 45810189226) (.n 6 8388608 (.l 22909288533 45805295018) (.n 21 34
 (.l 28621930581 34362534826) (.n 5 8388608 (.l 22913482805 45804596106) (.n 23 22886918785 (.l 22895307477
 45824169258) (.n 3 33554432 (.l 22917677069 45782226402) (.n 6 33554432 (.l 22917677141 45782226346) (.n 23 32
 (.l 28588376149 34370923434) (.n 5 33554432 (.l 22917677109 45779432906) (.n 25 21486021249 (.l 22593317589
 46126159146) (.n 25 1073741824 (.l 22861753045 45857723690) (.n 25 268435456 (.l 22861753045 45857723690) (.n
 3 134217728 (.l 22951231501 45678767010) (.n 6 134217728 (.l 22951231573 45678767018) (.n 27 17224608289 (.l
 22727535157 45991941514) (.n 27 5368709120 (.l 22727534645 45991941514) (.n 3 536870912 (.l 23353884685
 45276113826) (.n 6 536870912 (.l 23353884757 45276113834) (.n 29 21653793313 (.l 22190664245 46528812426) (.n
 3 2147483648 (.l 24696061965 43844458418) (.n 6 2147483648 (.l 24696062037 43844458410) (.n 31 17895696417 (.l
 20043180085 48676296586) (.l 30064771157
 37938878378))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c65 : chk [D57, D64, D66, D26, D40, D67] D65 t65 = true := by decide +kernel

theorem g65 : Good D65 := fun a ha => chk_sound a [D57, D64, D66, D26, D40, D67] (refs_cons g57 (refs_cons g64 (refs_cons g66 (refs_cons g26 (refs_cons g40 (refs_cons g67 refs_nil)))))) t65 D65 c65 (by decide) ha

def D59 : List ℕ := [F, 715131618, F, 11450450826, 2684441880, 178913824, 11453235273, 11453235371, F, 68719473163, F, 68719462667, F, 68719419403, F, 68719258155, F, 68718602923, F, 68715981483, 68712824843, 68705495723, 68692901899, 68663552683, 68613210207, 68495780523, 68294443103, 67824691883, 67086483467, 65140337323, 61919100939, 54402919083, 41518006283, 11453246123, 28633104650, 45812984744]

set_option maxRecDepth 100000 in
def t59 : Nd :=
  (.n 7 32768 (.n 15 22817013761 (.l 22817056981 45813028650) (.n 15 67108864 (.l 22884163797 45813029674) (.n
 15 16777216 (.l 22900941013 45813029674) (.n 15 4194304 (.l 22905135317 45813029674) (.n 15 1048576 (.l
 22906183893 45813029674) (.n 15 262144 (.l 22906446037 45813029674) (.n 6 131072 (.l 22906536021 45812853674)
 (.n 15 8192 (.l 22548621525 46081464106) (.n 15 2048 (.l 17179912405 45813028650) (.n 13 45812940810 (.l
 22906503381 45812954922) (.n 1 64 .r (.n 6 8 (.l 93 45812984738) (.n 3 11450450178 (.l 22906481333
 45812995338) (.n 1 32 (.l 22906481293 45812995442) (.n 5 178913280 (.l 22906481365 45812995370) (.n 25
 11184257 (.l 17224607957 45857724202) (.n 25 22548578304 (.l 22593317077 45857724202) (.n 27 22593306753 (.l
 22727534805 45991941930) (.n 6 536870912 (.l 23085449301 45362801578) (.n 15 536870912 (.l 23443046613
 45276299050) (.n 17 32897 (.l 21475008725 46529339178) (.n 17 8192 (.l 17180041429 45813160746) (.n 17 2048
 (.l 17180043477 45813159722) (.n 17 17179869184 (.l 22906314965 45813161770) (.n 17 4294967296 (.l 22906314965
 45813161770) (.n 17 1073741824 (.l 22906314965 45813161770) (.n 17 268435456 (.l 22817186005 45813160746) (.n
 19 163969 (.l 696533 57266233130) (.n 19 8192 (.l 17180565717 45813685034) (.n 19 2048 (.l 17180567765
 45813684010) (.n 19 17179869184 (.l 22901588181 45815783210) (.n 19 4294967296 (.l 22901588181 45815783210)
 (.n 19 1073741824 (.l 22901588181 45815783210) (.n 19 268435456 (.l 22817710293 45813685034) (.n 21 688257 (.l
 2793685 57266233130) (.n 21 8192 (.l 17182662869 45815782186) (.n 21 2048 (.l 17182664917 45815781162) (.n 21
 17179869184 (.l 22886908117 45824171818) (.n 21 4294967296 (.l 22886908117 45824171818) (.n 21 1073741824 (.l
 22886908117 45824171818) (.n 21 268435456 (.l 22819807445 45815782186) (.n 23 2785409 (.l 11182293
 57400450858) (.n 23 8192 (.l 17191051477 45824170794) (.n 23 2048 (.l 17191053525 45824169770) (.n 23
 17179869184 (.l 22828187861 45857726250) (.n 23 4294967296 (.l 22828187861 45857726250) (.n 23 1073741824 (.l
 22828187861 45857726250) (.n 23 268435456 (.l 22828196053 45824170794) (.n 25 536870912 (.l 23398613205
 45320863530) (.n 17 67108864 (.l 22906314965 45813161770) (.n 17 16777216 (.l 22906314965 45813161770) (.n 17
 4194304 (.l 22906314965 45813161770) (.n 17 1048576 (.l 22906314965 45813161770) (.n 6 524288 (.l 22906929237
 45812505514) (.n 15 524288 (.l 22906972373 45812504362) (.n 19 67108864 (.l 22905790677 45813686058) (.n 19
 16777216 (.l 22905790677 45813686058) (.n 19 4194304 (.l 22905790677 45813686058) (.n 6 2097152 (.l
 22908239957 45811063722) (.n 15 2097152 (.l 22907234517 45811062570) (.n 21 67108864 (.l 22903693525
 45815783210) (.n 3 128 (.l 22906481205 45812995466) (.n 27 10272 (.l 22727534837 45991941898) (.n 29 178956449
 (.l 17895696565 46528812810) (.n 15 32 (.l 17179910325 45813029642) (.n 19 32 (.l 17180565685 45813685002) (.n
 21 16777216 (.l 22903693525 45815783178) (.n 6 8388608 .r (.n 15 8388608 (.l 22914574549 45804771114) (.n 19
 8388608 (.l 22914181333 45805295402) (.n 21 32 (.l 2793653 57266232074) (.n 23 67108864 (.l 22895304917
 45824171786) (.n 6 33554432 (.l 22917677141 45779607466) (.n 23 32 (.l 17191051445 45824170762) (.n 25 32 (.l
 17224605877 45857725194) (.n 21 33554432 (.l 22937250005 45782226698) (.n 19 33554432 (.l 22947735765
 45771740938) (.n 15 33554432 (.l 22950226133 45769119498) (.n 25 268435456 (.l 22861750485 45857726218) (.n 6
 134217728 (.l 22951231573 45689954218) (.n 29 21474836480 (.l 22190661813 46528813834) (.n 6 2147483648 .r (.n
 15 134217728 (.l 23018383573 45153605386) (.n 15 2147483648 (.l 25053669589 43665676042) (.n 31 715825313 (.l
 20043178229 48676298506) (.n 31 17179871232 (.l 20043180277 48676296458) (.n 6 8589934592 .r (.n 15 8 (.l
 22906183773 45813161890) (.n 15 512 (.l 22906448469 45813028266) (.n 15 8589934592 (.l 25769846869
 37223094186) (.n 33 2863300609 (.l 11453246037 57266230698) (.n 33 8352 (.l 11453243637 57266233098) (.n 15
 34359738368 (.l 57265922133 11453423530)
 .r))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.n 15 10752
 (.l 34270216363 43776) (.n 20 32768 (.l 68718035115 1436416) (.n 22 32768 (.l 68713840811 5630720) (.n 24
 32768 (.l 68697063595 22407936) (.n 26 32768 (.l 68629954731 89516800) (.n 28 32768 (.l 68361519275 357952256)
 (.n 30 32768 (.l 67287777451 1431694080) (.n 32 32768 (.l 62992810155 5726661376) (.n 34 32768 (.l 45812940971
 22906524928) (.n 6 32768 (.n 17 32769 (.l 174677 57266230698) (.n 15 22905094145 (.l 22905137237 45813684138)
 (.n 15 1048576 (.l 22906185813 45813159850) (.n 15 262144 (.l 22906447957 45813028778) (.n 15 32 (.l 41077
 68718779274) (.n 5 131072 .r (.n 7 131072 (.l 22906601685 45812864810) (.n 17 17179869184 (.l 17180043861
 45815780778) (.n 17 4294967296 (.l 22884297301 45813683626) (.n 17 1073741824 (.l 22548752981 45813683626) (.n
 17 32 (.l 22906316917 45813159818) (.n 17 8192 (.l 68719280299 174912) (.n 17 268435456 (.l 22901074517
 45815780778) (.n 17 67108864 (.l 22884297301 45824169386) (.n 17 16777216 (.l 22901074517 45815780778) (.n 17
 4194304 (.l 22905268821 45813683626) (.n 17 1048576 (.l 22906317397 45813159338) (.n 5 524288 .r (.n 15 524288
 (.l 22906708053 45812505514) (.n 7 524288 (.l 22906798293 45812340522) (.n 19 22548750337 (.l 22549277269
 45991941546) (.n 19 32 (.l 696437 68718779274) (.n 19 2560 (.l 45812285611 700240) (.n 19 268435456 (.l
 22817712213 45813684138) (.n 19 67108864 (.l 22884821077 45813684138) (.n 19 16777216 (.l 22901598293
 45813684138) (.n 19 4194304 (.l 22905792597 45813684138) (.n 5 2097152 .r (.n 15 2097152 (.l 22907234901
 45810931114) (.n 7 2097152 (.l 22907846869 45810243370) (.n 17 2097152 (.l 22907365973 45811062186) (.n 21
 22549274625 (.l 22551374421 45991941546) (.n 21 2560 (.l 45810188459 2797392) (.n 21 268435456 (.l 22903685205
 45815786410) (.n 21 67108864 (.l 22903685205 45815786410) (.n 21 16777216 (.l 22903685205 45815786410) (.n 15
 8388608 (.l 22909332053 45805295018) (.n 17 8388608 (.l 22909463125 45804770730) (.n 19 8388608 (.l
 22909987413 45805295018) (.n 23 22551371777 (.l 22559763029 45991941546) (.n 23 2560 (.l 11184725 57266230698)
 (.n 23 268435456 (.l 22895296597 45824175018) (.n 23 67108864 (.l 22895296597 45824175018) (.n 15 33554432 (.l
 22917720149 45780260266) (.n 17 33554432 (.l 22917851733 45779604906) (.n 19 33554432 (.l 22918375509
 45780129194) (.n 21 33554432 (.l 22920472661 45782226346) (.n 25 22559760385 (.l 22861752917 45857723818) (.n
 25 2048 (.l 22593316949 45991942058) (.n 25 512 (.l 44739157 45857723818) (.n 25 268435456 (.l 22861742165
 45857729450) (.n 27 22593306625 (.l 22727534677 45991942058) (.n 15 536870912 (.l 23085482069 45276299178) (.n
 15 134217728 (.l 22951264341 45678811050) (.n 17 536870912 (.l 23085613141 45276299178) (.n 17 134217728 (.l
 22951395413 45678942122) (.n 19 536870912 (.l 23086137429 45276823466) (.n 19 134217728 (.l 22951930453
 45679465898) (.n 21 536870912 (.l 23088234581 45278920618) (.n 21 134217728 (.l 22954027605 45681563050) (.n
 23 536870912 (.l 23096623189 45287309226) (.n 23 134217728 (.l 22962416213 45689951658) (.n 25 536870912 (.l
 23130177621 45320863658) (.n 29 178946049 (.l 715827285 57266231210) (.n 29 8192 (.l 715827285 57266231210)
 (.n 29 2048 (.l 715827285 57266231210) (.n 29 17179869184 (.l 17895696469 46528812970) (.n 29 512 (.l
 715827797 57266230698) (.n 29 4294967296 (.l 22190663765 46528812970) (.n 15 2147483648 (.l 23622361173
 43665546154) (.n 25 2147483648 (.l 23667059285 43710240170) (.n 31 17895696897 (.l 20043180629 48676296106)
 (.n 15 8589934592 (.l 25769847381 37223224746) (.n 25 8589934592 (.l 25814542421 37267789738) (.n 29
 8589934592 (.l 26485631573 37938877866) (.n 29 160 (.l 51539648603 894786464)
 .r)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.n 15 32 (.l 28633071709
 43936) (.n 5 131072 (.n 15 22548578305 (.l 22900943573 45815911722) (.n 15 268435456 (.l 22900943573
 45815911722) (.n 15 67108864 (.l 22900943573 45815911722) (.n 15 16777216 (.l 22900943573 45815911722) (.n 15
 4194304 (.l 22905137877 45813290282) (.n 15 1048576 (.l 22906186453 45813290282) .r)))))) (.n 17 128 (.l
 68719258155 218560) (.n 6 131072 (.n 17 22906142721 (.l 22906316885 45813159850) (.n 17 32768 (.l 174165
 57266231210) (.n 17 8192 (.l 174165 57266231210) (.n 17 2048 (.l 174165 57266231210) (.n 17 512 (.l
 21475011157 45815780778) (.n 19 131073 (.l 22905749589 45813684138) (.n 17 32 (.l 17180043381 45813684106) (.n
 19 32768 (.l 698453 57266231210) (.n 19 8192 (.l 698453 57266231210) (.n 19 2048 (.l 698453 57266231210) (.n
 19 512 (.l 698965 57266230698) (.n 19 17179869184 (.l 17180567637 45813684138) (.n 19 4294967296 (.l
 21475491925 46551886762) (.n 19 1073741824 (.l 22817710165 45813685162) (.n 19 268435456 (.l 22817710165
 45813685162) (.n 19 67108864 (.l 22905790549 45813685162) (.n 19 16777216 (.l 22901596245 45813685162) (.n 19
 4194304 (.l 22905790549 45813685162) (.n 17 2097152 (.l 22908414037 45811062186) (.n 21 22549233665 (.l
 22551373909 45815781290) (.n 21 32768 (.l 2795605 57266231210) (.n 21 8192 (.l 2795605 57266231210) (.n 21
 2560 (.l 17182665301 46528812458) (.n 21 268435456 (.l 22819809877 45857723818) (.n 21 67108864 (.l
 22886918741 45824169386) (.n 21 16777216 (.l 22903695957 45815780778) (.n 17 8388608 (.l 22909463125
 45805295018) (.n 23 22551330817 (.l 22559763029 45991941546) (.n 23 32768 (.l 17191053909 46528812458) (.n 23
 8192 (.l 11184725 45857723818) (.n 23 268435456 (.l 22828197973 45824169898) (.n 23 67108864 (.l 22895306837
 45824169898) (.n 17 33554432 (.l 22934626389 45780131754) (.n 25 22559719425 (.l 22861750357 45857726378) (.n
 25 32768 (.l 44738645 57266231210) (.n 25 8192 (.l 44738645 57266231210) (.n 25 2048 (.l 44739157 57266230698)
 (.n 25 512 (.l 44739157 57266230698) (.n 25 268435456 (.l 22861752405 45857724330) (.n 17 134217728 (.l
 22951362645 45682109354) (.n 27 44695553 (.l 22727532629 45991944106) (.n 27 17179869184 (.l 17358825557
 45991942058) (.n 27 40960 (.l 21653793365 46528812458) (.n 27 2048 (.l 178956373 57266231210) (.n 27
 4294967296 (.l 21653792853 45991942058) (.n 27 1073741824 (.l 22727534677 45991942058) (.n 33 2863267841 (.l
 11453245525 57266231210) (.n 4 536870912 (.l 23443341333 45276125098) (.n 25 536870912 (.l 23130185813
 45320854442) (.n 17 34359738368 (.l 51539738709 14316601258) (.n 17 536870912 (.l 23354059349 45142594986) (.n
 29 178913281 (.l 715827285 57266231210) (.n 29 21474879488 (.l 22190663765 46528812970) (.n 4 2147483648 (.l
 24696061973 43844458410) (.n 17 2147483648 (.l 23622494293 43666200490) (.n 31 17895653377 (.l 20043180117
 48676296618) (.n 17 8589934592 (.l 25769934933 37223792554) (.n 15 134217738 (.l 22906622037 45768289706) (.n
 17 8 (.l 68719258339 218392) (.n 3 258 .r (.n 1 64 .r (.n 1 128 (.l 68719258157 218498) (.n 1 32 (.l
 68719258253 218466) (.n 15 2147483648 (.l 22906536021 45812340138) (.n 15 43531108352 (.l 22906536021
 45812864426) (.n 35 11408550400 (.l 17180000347 51539455904)
 .r)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.n 17 43520 (.l 34270085227 174976) (.n
 17 32 (.l 28632940637 175008) (.n 20 131072 (.l 68717903979 1529088) (.n 22 131072 (.l 68713709675 5723392)
 (.n 24 131072 (.l 68696932459 22500608) (.n 26 131072 (.l 68629823595 89570048) (.n 28 131072 (.l 68361388139
 358005504) (.n 30 131072 (.l 67287646315 1431747328) (.n 32 131072 (.l 62992679019 5726714624) (.n 34 131072
 (.l 45812809819 22906623232) (.n 7 131072 (.n 17 1 (.l 172245 45813160746) (.n 17 17179869184 (.l 17180041429
 45814209322) (.n 17 4294967296 (.l 21475008725 45814209322) (.n 17 1431306240 (.l 22906314965 45813160746) (.n
 5 524288 .r (.n 6 524288 (.l 22906994773 45812460970) (.n 19 22817144961 (.l 22817710293 45813685034) (.n 19
 83886080 (.l 22901596373 45813685034) (.n 19 40960 (.l 34357641339 914688) (.n 19 2048 (.l 68718776411 699648)
 (.n 19 4194304 (.l 22905790677 45813685034) (.n 6 2097152 (.l 22907191381 45810931626) (.n 15 45812285450 (.l
 22906536149 45812341546) (.n 3 11450450178 (.l 22906972853 45812503818) (.n 5 178257920 (.l 22906972885
 45812503850) (.n 21 17180567681 (.l 22903695573 45815781162) (.n 3 128 (.l 22906972725 45812503946) (.n 21
 5368709120 (.l 22551331029 45991974698) (.n 23 17182664865 (.l 22895306997 45824169738) (.n 21 268435456 (.l
 22819766485 45857746730) (.n 21 67108864 (.l 22886875349 45824192298) (.n 21 16777216 (.l 22903652565
 45815803690) (.n 19 8388608 (.l 22909987029 45805295402) (.n 23 4294967296 (.l 21485977781 45824202506) (.n 25
 17191053473 (.l 22593317109 45991941898) (.n 23 1073741824 (.l 22895263957 45824192298) (.n 23 268435456 (.l
 22895263925 45824202506) (.n 23 67108864 (.l 22895263957 45824192298) (.n 19 33554432 (.l 22918332661
 45784346378) (.n 25 5637144576 (.l 22861709525 45857746730) (.n 6 33554432 (.l 22917677141 45768955818) (.n 6
 134217728 (.l 22951231573 45678778282) (.n 6 8388608 (.l 22909288533 45768955818) (.n 27 17224564865 (.l
 21653790901 47065685834) (.n 27 4294967296 (.l 21653749973 46528835370) (.n 27 32768 (.l 62813896797
 223718304) (.n 27 8192 (.l 62813896797 223701920) (.n 27 2048 (.l 62813896797 223697824) (.n 27 1073741824 (.l
 22727491797 45991964458) (.n 31 17895696513 (.l 20043180277 48676296458)
 .r)))))))))))))))))))))))))))))))))))))))) (.n 5 524288 (.n 17 1 (.l 22884297429 45825742122) (.n 17
 22884122624 (.l 22884297429 45825742122) (.n 17 16777216 (.l 22901074645 45813159210) (.n 17 4194304 (.l
 22905268949 45813159210) .r)))) (.n 19 128 (.l 68718602795 873920) (.n 7 524288 (.n 19 22905094145 (.l
 22905792725 45813684010) (.n 6 2097152 (.l 22907191381 45810887594) (.n 19 131072 (.l 22549276885 46082119466)
 (.n 19 40960 (.l 17180567765 45813684010) (.n 19 2048 (.l 17180567765 46170199850) (.n 17 45812285450 (.l
 22906667221 45812504362) (.n 1 715128832 (.l 22906317485 45813159170) (.n 1 64 .r (.n 6 8 (.l 93 45812984738)
 (.n 33 2863311361 (.l 11453246037 57266230698) (.n 3 11450450178 (.l 22906317493 45813159178) (.n 1 32 (.l
 22906317453 45813159266) (.n 5 178257920 (.l 22906317525 45813159210) (.n 21 17180393601 (.l 22903685333
 45815786282) (.n 21 174080 (.l 2795733 57266231082) (.n 21 5721030656 (.l 22903685333 45815786282) (.n 6
 8388608 .r (.n 19 8388608 (.l 22914171093 45805300522) (.n 23 17182664833 (.l 17191053525 45824169770) (.n 23
 5704253440 (.l 22895296725 45824170794) (.n 6 33554432 (.l 22934454357 45782227882) (.n 19 33554432 (.l
 22935142613 45782227754) (.n 25 11184257 (.l 44738773 57266231082) (.n 25 22817013760 (.l 22861742293
 45857725226) (.n 6 134217728 (.l 23018340437 45689953194) (.n 19 134217728 (.l 23035805909 45681564458) (.n 27
 44738689 (.l 178956501 57266231082) (.n 27 17179869184 (.l 22727524565 45991942954) (.n 27 4294967296 (.l
 22727524565 45991942954) (.n 29 178782337 (.l 22190653653 46528818986) (.n 27 1073741824 (.l 22727524565
 45991942954) (.n 6 536870912 (.l 23353884757 45278911402) (.n 19 536870912 (.l 23354583253 45329241898) (.n 29
 131072 (.l 17895694549 46528813866) (.n 29 40960 (.l 17895694549 46528813866) (.n 29 2048 (.l 17895696597
 46528812842) (.n 29 17179869184 (.l 17895694549 46528813866) (.n 29 4294967296 (.l 22190661845 46528813866)
 (.n 6 2147483648 (.l 24696062037 43668298666) (.n 19 2147483648 (.l 25049082069 43668297514) (.n 31
 17895696513 (.l 20043180245 48676296490) (.n 6 8589934592 (.l 30064771157 37225847722) (.n 29 8589934592 (.l
 30780598357 37938878378) (.n 19 8589934592 (.l 31495727189 35076265898) (.n 19 34359738368 (.l 51540303957
 14316559274) (.n 19 512 (.l 22905793109 45813683626) (.n 1 128 (.l 22906317373 45813159298) (.n 19 32 (.l
 22901596405 45815783170) (.n 19 8 (.l 524461 57266232066) (.n 35 11453071360 (.l 22906317525 45813159168) (.l
 22905618519 45813858216))))))))))))))))))))))))))))))))))))))))))))))))))) (.n 19 8192 (.l 28632416511 882432)
 (.n 19 2048 (.l 28632416447 699200) (.n 19 512 (.l 34269561003 874240) (.n 20 524288 (.l 68717379755 1791232)
 (.n 22 524288 (.l 68713185451 6204160) (.n 28 524288 (.l 68360863915 358525696) (.n 30 524288 (.l 67287122091
 1432267520) (.n 32 524288 (.l 62992154795 5727234816) (.n 34 524288 (.l 45812285611 22907016448)
 .r))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c59 : chk [D57, D60, D62, D63, D30, D38, D39, D40, D58, D51, D37, D64, D65] D59 t59 = true := by decide +kernel

theorem g59 : Good D59 := fun a ha => chk_sound a [D57, D60, D62, D63, D30, D38, D39, D40, D58, D51, D37, D64, D65] (refs_cons g57 (refs_cons g60 (refs_cons g62 (refs_cons g63 (refs_cons g30 (refs_cons g38 (refs_cons g39 (refs_cons g40 (refs_cons g58 (refs_cons g51 (refs_cons g37 (refs_cons g64 (refs_cons g65 refs_nil))))))))))))) t59 D59 c59 (by decide) ha

def D33 : List ℕ := [F, 11453246450, F, 45810189194, 2684359960, 178956832, 11453245513, 11453245611, F, 68719473163, F, 68719463083, F, 68719422123, F, 68719258283, F, 68718602923, 68717815935, 68715981483, 68712835083, 68705495723, 68692912139, 68663552683, 68613220447, 68495780523, 68294453343, 67824691883, 67019384843, 65140337323, 61919111179, 54402919083, 41518016523, 11453246123, 28633114890, 45812984744]

set_option maxRecDepth 100000 in
def t33 : Nd :=
  (.n 1 10738114816 (.n 6 8 (.l 22906492013 45812984706) (.n 9 21474836481 (.l 22906491629 45812985090) (.n 11
 21474837121 (.l 22905096941 45814035714) (.n 9 1342177280 (.l 22905094893 45814033666) (.n 9 89456640 (.l
 22906471149 45812987138) (.n 9 8 (.l 45812983893 936) (.n 9 16384 (.l 22906491629 45812985090) (.n 9 4096 (.l
 22906491629 45812985090) (.n 11 32 (.l 22905096941 45814035714) (.n 5 2048 .r (.n 11 1073741824 (.l
 22905096941 45814035714) (.n 11 268435456 (.l 22905096941 45814035714) (.n 11 67108864 (.l 22905096941
 45814035714) (.n 11 16777216 (.l 22905096941 45814035714) (.n 11 4194304 (.l 22905096941 45814035714) (.n 11
 1048576 (.l 22906145517 45812987138) (.n 11 262144 (.l 22906407661 45812987138) (.n 11 65536 (.l 22906473197
 45812987138) (.n 11 16384 (.l 22906489581 45812987138) (.n 7 2048 (.l 22906493165 45812982530) (.n 5 8192 .r
 (.n 7 8192 (.l 22906495189 45812977450) (.n 6 8192 (.l 22906499157 45812977066) (.n 6 2048 (.l 22906494037
 45812982698) (.n 34 2048 (.l 45812973675 22906493696) (.n 32 8 (.l 28633104469 40086369706) (.n 32 2048 (.l
 62992851691 5726625024) (.n 32 8192 (.l 62992845547 5726631168) (.n 34 8192 (.l 45812973675 22906500352) (.n
 33 2863300609 (.l 11453235285 57266238890) (.n 33 10752 (.l 11453246037 57266230698) (.n 32 34359738368 (.l
 28633104469 40086369706) (.n 34 10 (.l 45812973653 22906500522) (.n 11 2 (.l 28633104469 34359741354) (.n 13
 34359741097 (.l 34359749373 28722582784) (.n 13 2 (.l 34337357909 34359752618) (.n 35 2048 (.l 11453243563
 57266232660) (.n 35 512 (.l 11453245611 57266231124) (.n 35 8192 (.l 11453235371 57266238804) (.n 1 8192 (.l
 22906494979 45812976552) (.n 13 22906142720 (.l 22906153709 45812995330) (.n 13 262144 (.l 22906415853
 45812995330) (.n 13 65536 (.l 22906481389 45812995330) (.n 5 32768 .r (.n 7 32768 (.l 22906519765 45812951850)
 (.n 6 32768 (.l 22906519637 45812954538) (.n 32 32768 (.l 45812940907 5726644992) (.n 15 160 (.l 34337325141
 34359793066) (.n 15 2 (.l 34337325141 34359793578) (.n 15 512 (.l 45812940907 43776) (.n 15 10240 (.l
 45812940907 43776) (.n 34 32768 (.l 45812940907 22906524928) (.n 15 1 (.l 43733 28633158912) (.n 35 32768 (.l
 11453202603 57266263380) (.n 1 32768 (.l 22906503171 45812951976) (.n 15 22548578304 .r (.n 15 268435456 .r
 (.n 15 67108864 .r (.n 15 16777216 .r (.n 15 4194304 .r (.n 15 1048576 .r (.n 15 262144 .r (.n 5 131072 .r (.n
 6 131072 (.l 22906601557 45812854186) (.n 7 131072 (.l 22906536149 45812864810) (.n 34 131072 (.l 45812809835
 22906623232) (.n 17 43691 (.l 174847 28633289984) (.n 32 131072 (.l 62992722667 5726754048) (.n 35 131072 (.l
 11453071531 57266361684) (.n 1 131072 (.l 22906535939 45812864936) (.n 17 22906142720 (.l 22906317549
 45813159170) (.n 5 524288 .r (.n 6 524288 (.l 22906667093 45812460970) (.n 7 524288 (.l 22906667221
 45812504362) (.n 19 160 (.l 34269560917 34360612266) (.n 19 8 (.l 34269560917 34360612266) (.n 19 32768 (.l
 45812285547 699136) (.n 19 8192 (.l 45812285547 699136) (.n 19 2560 (.l 45812285547 699136) (.n 32 524288 (.l
 45812285547 5726972672) (.n 34 524288 (.l 45812285547 22907016448) (.n 19 1 (.l 34360437421 28990330112) (.n
 35 524288 (.l 11452547243 57266754900) (.n 1 524288 (.l 22906667011 45812504488) (.n 19 17179869184 (.l
 17180568301 46528812290) (.n 21 699049 (.l 2796269 46528812290) (.n 15 524288 (.l 22906710701 45812503890) (.n
 19 5725224960 (.l 22905793261 45813683458) (.n 5 2097152 .r (.n 6 2097152 (.l 22908239957 45810887594) (.n 15
 2097152 (.l 22907234989 45810931026) (.n 21 17179869184 (.l 17182665453 46528812290) (.n 21 4294967296 (.l
 21477632749 46528812290) (.n 21 1073741824 (.l 22886918893 45824169218) (.n 21 268435456 (.l 22903696109
 45815780610) (.n 21 67108864 (.l 22886918893 45824169218) (.n 21 16777216 (.l 22903696109 45815780610) (.n 3
 8388608 (.l 22909288461 45805295442) (.n 5 8388608 .r (.n 6 8388608 (.l 22913482837 45804596138) (.n 15
 8388608 (.l 22909332141 45804639570) (.n 19 8388608 (.l 22909987501 45805294930) (.n 23 22886918825 (.l
 22895307501 45824169218) (.n 3 33554432 (.l 22917677069 45782226770) (.n 5 33554432 .r (.n 6 33554432 (.l
 22934454357 45779430314) (.n 15 33554432 (.l 22917720749 45782226258) (.n 19 33554432 (.l 22918376109
 45782226258) (.n 21 33554432 (.l 22937250541 45782226178) (.n 25 22559763113 (.l 22593317613 45991941378) (.n
 25 268435456 (.l 22861753069 45857723650) (.n 3 134217728 (.l 22951231501 45689952082) (.n 5 134217728 .r (.n
 6 134217728 (.l 23018340437 45690042282) (.n 19 134217728 (.l 22951930541 45689951570) (.n 21 134217728 (.l
 23021136557 45689951570) (.n 23 134217728 (.l 23029525165 45689951570) (.n 27 44739113 (.l 178956973
 63708681554) (.n 27 17179869184 (.l 17358826157 46528812370) (.n 27 4294967296 (.l 21653793453 46528812370)
 (.n 27 1073741824 (.l 22727535277 45991941458) (.n 6 536870912 (.l 23353884757 45276113834) (.n 19 536870912
 (.l 23086148141 45320852946) (.n 21 536870912 (.l 23356680749 45320852946) (.n 23 536870912 (.l 23365069357
 45320852946) (.n 29 178956969 (.l 715827949 63708681474) (.n 29 17179869184 (.l 17895697069 46528812370) (.n
 29 4294967296 .r (.n 6 2147483648 .r (.n 29 34359738370 .r (.n 31 2 (.l 30064771157 37938878378) (.n 31
 34359738368 (.l 30064771157 37938878378) (.n 1 8589934848 (.l 20043180717 48676295938) (.n 32 536870912 (.l
 27917287509 40623232938) (.n 32 134217728 (.l 28454158421 40220579754) (.n 32 33554432 (.l 28588376149
 40119916458) (.n 32 8388608 (.l 28621930581 40094750634) (.n 32 2097152 (.l 28630319189 40088459178) (.n 34
 10485760 .r (.n 34 33554432 .r (.n 34 134217728 (.l 45634027605 23040710570) (.n 34 536870912 (.l 45097156693
 23443363754) (.n 34 8589934592 (.l 7516192771 26485632360) (.l 42949673045
 25053976490))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
 (.n 5 2048 (.n 9 34359738369 (.l 34359739093 28633120042) (.n 9 17179869184 (.l 22906471125 45812989226) (.n 9
 5368709120 (.l 22548579029 45991943466) (.n 9 268435456 (.l 22906471125 45812989226) (.n 9 67108864 (.l
 22906471125 45812989226) (.n 9 16777216 (.l 22906471125 45812989226) (.n 9 4194304 (.l 22905094869
 45813685546) (.n 9 1048576 (.l 22906143445 45813161258) (.n 9 262144 (.l 22906405589 45813030186) (.n 9 65536
 (.l 22906471125 45812997418) (.n 9 16384 (.l 22906487509 45812989226) .r))))))))))) (.n 11 128 (.l 68719473195
 3456) (.n 7 2048 (.n 11 17179869184 (.l 17179871445 48765777706) (.n 11 5725224960 (.l 22905096405
 45813069610) (.n 11 1048576 (.l 22906144981 45813069610) (.n 11 262144 (.l 22906407125 45813069610) (.n 11
 65536 (.l 22906472661 45813004074) (.n 11 16384 (.l 22906489045 45812987690) (.n 34 8192 (.l 45812976303
 22906500352) (.n 9 45812981770 (.l 22906493141 45812982570) (.n 5 178954240 (.l 22906491605 45812985130) (.n 1
 715130880 (.l 22906491565 45812985090) (.n 33 2863310976 (.l 57266229815 11453246912) (.n 34 10 (.l
 45812984021 22906492714) (.n 35 128 (.l 11453246075 57266230656) (.n 3 34359738368 (.l 22906491605
 45812985098) (.n 6 8 (.l 34359738495 34359729920) (.n 3 2 (.l 22906491605 45812985098) (.n 1 64 (.l
 22906491581 45812985154) (.n 35 11453245440 (.l 22906491647 45812985088) (.n 3 11450450304 (.l 22906491445
 45812985226) (.n 35 32 (.l 22906491531 45812985184) (.n 33 32 (.l 11453245557 57266231178) (.n 1 16 (.l
 22906491565 45812985170) (.n 1 32 (.l 22906491533 45812985186) (.n 33 8 (.l 11453245565 57266231170) (.n 35 8
 (.l 22906491523 45812985176) (.n 33 512 (.l 11453246037 57266230698) (.l 11453245655
 57266231040))))))))))))))))))))))))))) (.n 32 2048 (.l 62992851115 5726624512) (.n 34 2048 (.l 45812981931
 22906494208) (.n 30 2048 (.l 67287818411 1431657216) (.n 11 512 (.l 34359386303 3840) (.n 18 2048 (.l
 68719124651 350976) (.n 20 2048 (.l 68718076075 1399552) (.n 22 2048 (.l 68713881771 5593856) (.n 24 2048 (.l
 68697104555 22371072) (.n 26 2048 (.l 68629995691 89479936) (.n 28 2048 (.l 68361560235 357915392) (.n 1
 715131616 (.n 3 34359738368 (.n 9 17179869185 (.l 17179869877 45813050698) (.n 9 5721030656 (.l 22900900533
 45812985162) (.n 9 5586944 (.l 22906487477 45812985162) (.n 9 4096 (.l 22906491605 45812985098) (.n 6 2048 .r
 (.n 19 174721 (.l 699061 57266230602) (.n 6 8192 .r (.n 6 32768 .r (.n 15 22900910721 (.l 22900943541
 45817877834) (.n 15 4194304 (.l 22905137845 45813683466) (.n 15 1048576 (.l 22906186421 45813159178) (.n 6
 131072 .r (.n 17 22900943489 (.l 22905268917 45813683530) (.n 17 4194304 (.l 22905268917 45813683466) (.n 17
 1048576 (.l 22906317525 45813159178) (.n 6 524288 (.l 22906667093 45812504490) (.n 19 22900899840 (.l
 22901598901 45813683530) (.n 19 4194304 (.l 22905793237 45813683466) (.n 6 2097152 (.l 22907191381
 45811062698) (.n 21 22901598849 (.l 22903696085 45815780618) (.n 6 8388608 .r (.n 23 2796161 (.l 22895307445
 45824169290) (.n 23 17179869184 (.l 17191054005 45824169290) (.n 23 4294967296 (.l 21486021301 46528812362)
 (.n 23 1409286144 (.l 22895307477 45824169226) (.n 6 33554432 .r (.n 25 11184769 (.l 44739253 57266230602) (.n
 25 17179869184 (.l 17224608437 45857723722) (.n 25 4294967296 (.l 21519575733 46528812362) (.n 25 1073741824
 (.l 22593317557 45991941450) (.n 25 268435456 (.l 22861753045 45857723658) (.n 6 134217728 .r (.n 27
 22593317409 (.l 22727535285 45991941450) (.n 6 536870912 .r (.n 27 128 (.l 178956981 57266230602) (.n 29
 178956833 (.l 715827893 57266230602) (.n 29 17179869184 (.l 17895697077 46528812362) (.n 29 4294967296 (.l
 22190664405 46528812298) (.n 6 2147483648 .r (.n 31 715827745 (.l 2863311541 57266230602) (.n 6 8589934592 .r
 .r))))))))))))))))))))))))))))))))))))))))) (.n 6 2048 .r (.n 11 32 (.l 28633112669 2976) (.n 5 8192 (.n 11 1
 (.l 22900902613 45815788842) (.n 11 22817013760 (.l 22900902613 45815788842) (.n 11 67108864 (.l 22900902613
 45815788842) (.n 11 16777216 (.l 22900902613 45815788842) (.n 11 4194304 (.l 22905096917 45813003562) (.n 11
 1048576 (.l 22906145493 45813003562) (.n 11 262144 (.l 22906407637 45813003562) (.n 11 65536 (.l 22906473173
 45813003562) .r)))))))) (.n 13 128 (.l 68719462955 13760) (.n 7 8192 (.n 11 45812973578 (.l 22906495189
 45812976426) (.n 1 715128832 (.l 22906489517 45812987138) (.n 1 64 .r (.n 6 8 (.l 93 45812984738) (.n 3
 11450450178 (.l 22906489525 45812987146) (.n 1 32 (.l 22906489485 45812987250) (.n 5 178946048 (.l 22906489557
 45812987178) .r))))))) (.n 13 2048 (.l 28633104575 11072) (.n 22 8192 (.l 68713873579 5602048) (.n 24 8192 (.l
 68697096363 22379264) (.n 26 8192 (.l 68629987499 89488128) (.n 28 8192 (.l 68361552043 357923584) (.n 30 8192
 (.l 67287810219 1431665408) (.n 20 8192 (.l 68718067883 1407744) (.n 13 512 (.l 34270249131 11008) (.n 32 8192
 (.l 62992842923 5726632704) (.n 34 8192 (.l 45812973739 22906500352) (.n 6 8192 (.n 13 22817013793 (.l
 22906413173 45813062538) (.n 17 43521 (.l 174677 57266230698) (.n 13 83886080 (.l 22900910165 45813028778) (.n
 13 4194304 (.l 22905104469 45813028778) (.n 13 1048576 (.l 22906153045 45813028778) (.n 13 262144 (.l
 22906415189 45813028778) (.n 13 65536 (.l 22906480725 45812996010) (.n 5 32768 .r (.n 7 32768 (.l 22906519765
 45812954922) (.n 15 8193 (.l 43093 57266231210) (.n 15 2048 (.l 34359607531 48384) (.n 15 17179869184 (.l
 17179912277 45813028778) (.n 15 4294967296 (.l 21474879573 45813028778) (.n 15 1073741824 (.l 22548621397
 45813028778) (.n 15 512 (.l 34359607531 46848) (.n 15 268435456 (.l 22817056853 45813028778) (.n 15 67108864
 (.l 22884165717 45813028778) (.n 15 16777216 (.l 22900942933 45813028778) (.n 15 4194304 (.l 22905137237
 45813028778) (.n 15 1048576 (.l 22906185813 45813028778) (.n 15 262144 (.l 22906447957 45813028778) (.n 13
 131072 (.l 22906544213 45812865962) (.n 15 32 (.l 22906447989 45813028746) (.n 17 17179869184 (.l 22906314837
 45813161386) (.n 17 4294967296 (.l 22906314837 45813161386) (.n 17 1073741824 (.l 22906314837 45813161386) (.n
 17 268435456 (.l 22906314837 45813161386) (.n 17 67108864 (.l 22906314837 45813161386) (.n 17 16777216 (.l
 22906314837 45813161386) (.n 17 4194304 (.l 22906314837 45813161386) (.n 17 1048576 (.l 22906314837
 45813161386) (.n 13 524288 (.l 22906677845 45812471210) (.n 15 524288 (.l 22906710613 45812503978) (.n 19
 22548750337 (.l 22549277269 45991941546) (.n 19 2048 (.l 698453 57266231210) (.n 19 512 (.l 698965
 45813683626) (.n 19 268435456 (.l 22905790549 45813685674) (.n 19 67108864 (.l 22905790549 45813685674) (.n 19
 16777216 (.l 22905790549 45813685674) (.n 19 4194304 (.l 22905790549 45813685674) (.n 13 2097152 (.l
 22907202133 45810931114) (.n 15 2097152 (.l 22908545621 45810931114) (.n 17 2097152 (.l 22907365973
 45811062186) (.n 21 22549274625 (.l 22551374421 45991941546) (.n 21 2048 (.l 2795605 57266231210) (.n 21 512
 (.l 2796117 45815780778) (.n 21 268435456 (.l 22903693397 45815782826) (.n 21 67108864 (.l 22903693397
 45815782826) (.n 21 16777216 (.l 22903693397 45815782826) (.n 13 8388608 (.l 22909299285 45805295018) (.n 15
 8388608 (.l 22909332053 45804770730) (.n 17 8388608 (.l 22909463125 45804770730) (.n 19 8388608 (.l
 22909987413 45805295018) (.n 23 22551371777 (.l 22559763029 45991941546) (.n 23 2048 (.l 21486020693
 45824169898) (.n 23 512 (.l 11184725 45824169386) (.n 23 268435456 (.l 22895304789 45824171434) (.n 23
 67108864 (.l 22895304789 45824171434) (.n 13 33554432 (.l 22917687381 45780129194) (.n 15 33554432 (.l
 22917720661 45779473834) (.n 17 33554432 (.l 22917851221 45779604906) (.n 19 33554432 (.l 22918376021
 45780129194) (.n 21 33554432 (.l 22920472661 45782226346) (.n 25 22559760385 (.l 22861752917 45857723818) (.n
 25 2048 (.l 21519575125 45857724330) (.n 25 512 (.l 44739157 45857723818) (.n 25 268435456 (.l 22861750357
 45857725866) (.n 21 134217728 (.l 22954027605 45689951658) (.n 15 134217728 (.l 22993218133 45636867498) (.n
 23 134217728 (.l 22962415701 45689951658) (.n 17 134217728 (.l 22993349205 45636998570) (.n 19 134217728 (.l
 23019036757 45637522858) (.n 13 134217728 (.l 23018348629 45689954218) (.n 27 22593317377 (.l 22727535189
 45991941546) (.n 13 536870912 (.l 23353895509 45276157354) (.n 29 178956801 (.l 715827797 57266230698) (.n 4
 536870912 (.l 23532885013 45097167786) (.n 15 536870912 (.l 23085492821 45276157354) (.n 17 536870912 (.l
 23085623893 45276288426) (.n 19 536870912 (.l 23086148181 45276812714) (.n 21 536870912 (.l 23088245333
 45278909866) (.n 23 536870912 (.l 23096633941 45287298474) (.n 25 536870912 (.l 23130188373 45320852906) (.n
 29 17179869184 (.l 17895696469 46528812970) (.n 29 4294967296 (.l 22190663765 46528812970) (.n 4 2147483648
 (.l 25053974549 43665502122) (.n 13 2147483648 (.l 23622330965 43665511850) (.n 15 2147483648 (.l 23622363733
 43844457898) (.n 23 2147483648 (.l 23633504853 43676685738) (.n 25 2147483648 (.l 23667059285 43710240170) (.n
 31 17895696897 (.l 20043180629 48676296106) (.n 13 8589934592 (.l 25769814613 38296802730) (.n 15 8589934592
 (.l 25769847381 37402400170) (.n 23 8589934592 (.l 25780988501 37402006954) (.n 25 8589934592 (.l 25814542933
 37402006954) (.n 29 8589934592 (.l 26485631573 37938877866) (.n 11 8 (.l 46530207829 3498) (.n 11 34362359808
 (.l 22906630229 45812813226) (.n 11 131072 (.l 22906495061 45812944298) (.n 11 32768 (.l 22906499157
 45812977066) (.n 13 8 (.l 34359036643 13592) (.n 15 136 (.l 34359749207 54696) (.n 25 160 (.l 34359781975
 55924136) (.n 23 160 (.l 34359781975 13981096) (.n 23 8 (.l 34359781975 13981096) (.n 25 8 (.l 34370923095
 55924136) (.n 27 160 (.l 34404477527 223696296) (.n 29 128 (.l 67645775983 894784896) (.n 29 32 (.l
 45276113503 894784928) (.n 34 32768 (.l 45812951767 22906524928)
 .r))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
 (.n 13 32 (.l 28633104477 11168) (.n 5 32768 (.n 13 22817013761 (.l 22905105109 45813716266) (.n 13 89128960
 (.l 22906153685 45813191978) (.n 13 262144 (.l 22906415829 45813060906) .r))) (.n 15 128 (.l 68719421995
 54720) .r)))))))))))))))))))) .r)))))))))))))))

set_option maxRecDepth 100000 in
theorem c33 : chk [D34, D35, D36, D37, D38, D39, D40, D41, D42, D43, D44, D45, D46, D47, D48, D50, D52, D53, D54, D13, D15, D17, D8, D55, D57, D32, D58, D59] D33 t33 = true := by decide +kernel

theorem g33 : Good D33 := fun a ha => chk_sound a [D34, D35, D36, D37, D38, D39, D40, D41, D42, D43, D44, D45, D46, D47, D48, D50, D52, D53, D54, D13, D15, D17, D8, D55, D57, D32, D58, D59] (refs_cons g34 (refs_cons g35 (refs_cons g36 (refs_cons g37 (refs_cons g38 (refs_cons g39 (refs_cons g40 (refs_cons g41 (refs_cons g42 (refs_cons g43 (refs_cons g44 (refs_cons g45 (refs_cons g46 (refs_cons g47 (refs_cons g48 (refs_cons g50 (refs_cons g52 (refs_cons g53 (refs_cons g54 (refs_cons g13 (refs_cons g15 (refs_cons g17 (refs_cons g8 (refs_cons g55 (refs_cons g57 (refs_cons g32 (refs_cons g58 (refs_cons g59 refs_nil)))))))))))))))))))))))))))) t33 D33 c33 (by decide) ha

def D31 : List ℕ := [F, 45812984818, F, 45810189194, 11274304792, 45812984618, 11453245513, 45812983979, F, 68719473163, F, 68719463083, 68719450207, 68719422123, 68719372319, 68719258283, 68719061023, 68718602923, 68717815839, 68715981483, 68712835083, 68705495723, 68692912139, 68663552683, 68613220383, 68495780523, 68294453279, 67824691883, 67019384843, 65140337323, 61919111179, 54402919083, 41518016523, 11453246123, 28633114890, 45812984744]

set_option maxRecDepth 100000 in
def t31 : Nd :=
  (.n 4 8192 (.n 32 8 (.l 28633115285 40086361450) (.n 32 2 (.l 28633115285 40086361450) (.n 16 8 (.l
 24349682325 34359825770) (.n 16 2 (.l 24349944469 34359825770) (.n 16 2048 (.l 68719386655 89344) (.n 11 128
 (.l 34359735317 34359741354) (.n 11 40 (.l 22906499093 45810191722) (.n 11 2 (.l 22906494997 34359741802) (.n
 11 512 (.l 22906494997 34359742314) (.n 34 10 (.l 45812984469 22906492266) (.n 31 715827841 (.l 2863311509
 57266230634) (.n 13 1 (.l 22548588565 45991942058) (.n 13 2048 (.l 10901 62992930154) (.n 13 512 (.l 10773
 57266230634) (.n 13 17179869184 (.l 17179880085 45813159274) (.n 13 4294967296 (.l 21474844693 46528812970)
 (.n 5 34359738368 .r (.n 5 8 .r (.n 6 8 (.l 107 34359737600) (.n 33 2863311361 (.l 11453246037 57266230698)
 (.n 13 1073741824 (.l 22548589205 46170887530) (.n 13 268435456 (.l 22817024661 45902452074) (.n 13 67108864
 (.l 22906481301 45812995434) (.n 13 16777216 (.l 22906481301 45812995434) (.n 13 4194304 (.l 22906481301
 45812995434) (.n 13 1048576 (.l 22906481301 45812995434) (.n 13 262144 (.l 22906481301 45812995434) (.n 13
 65536 (.l 22906481301 45812995434) (.n 6 32768 (.l 22906519637 45812954538) (.n 32 34359738368 (.l 28633112597
 40086361962) (.n 34 32768 (.l 45812951787 22906524928) (.n 29 178956289 (.l 715827221 48676296682) (.n 29 512
 (.l 17895697045 48676296042) (.n 29 128 (.l 17895697045 48676296042) (.n 29 17179869184 (.l 17895694357
 48676296682) (.n 29 4294967296 (.l 22190664341 46528812394) (.n 6 2147483648 (.l 25031606357 43678087082) (.n
 27 22593316865 (.l 22727534613 45991942058) (.n 27 640 (.l 178956949 57266230634) (.n 21 696321 (.l 2793493
 48676296682) (.n 16 51539607552 (.l 7175318165 60129629546) (.n 16 32768 (.l 68719356651 120064) (.n 16
 9126805504 (.l 22906579605 45812897130) (.n 16 2147483648 (.l 22906579605 45634114922) (.n 11 8589934592 (.l
 22906494997 42949675882) (.n 11 34359738368 (.l 29706870805 34359742378) (.n 11 536870912 (.l 22906494997
 45634030954) (.n 11 2147483648 (.l 22906494997 45097160042) (.n 15 10881 (.l 43669 48676296042) (.n 19 174721
 (.l 699029 48676296042) (.n 25 11182081 (.l 44736533 48676296682) (.n 6 536870912 (.l 23443361877 45276114346)
 (.n 25 17179869184 (.l 17224605717 48676296682) (.n 25 4294967296 (.l 21519575061 45857724330) (.n 16
 178782208 (.l 22906578965 45812897130) (.n 17 25053670017 (.l 25053801109 43665675626) (.n 11 134217728 (.l
 22906494997 45768248682) (.n 11 33554432 (.l 22906494997 45801803114) (.n 11 8388608 (.l 22906494997
 45810191722) (.n 11 2097152 (.l 22906494997 45812288874) (.n 11 524288 (.l 22906494997 45812813162) (.n 31
 51539607552 (.l 54402918933 14316557738) (.n 25 8589934592 (.l 25814540309 37938878442) (.n 25 1073741824 (.l
 22593316885 45991942058) (.n 25 2147483648 (.l 23667059349 43978675562) (.n 25 536870912 (.l 23130188437
 45320852842) (.n 23 22551371777 (.l 22559762453 45824169898) (.n 23 268435456 (.l 22828197909 45824169898) (.n
 23 67108864 (.l 22895306773 45824169898) (.n 29 8589934592 (.l 26485628949 37938878442) (.n 6 8589934592 (.l
 31496421461 35075569066) (.n 6 33554432 (.l 22917677141 45782253482) (.n 6 524288 (.l 22907015253 45812460970)
 (.n 27 8589934592 (.l 33464953493 35254523242) (.n 27 2147483648 (.l 33464953493 35254523242) (.n 11 262144
 (.l 22906232853 45813206378) (.n 15 22906142720 (.l 22906185749 45813028778) (.n 11 32768 (.l 22906494997
 45812977002) (.n 21 22884122624 (.l 22886918165 45815781290) (.n 21 16777216 (.l 22903695381 45815781290) (.n
 6 8388608 (.l 22909288533 45804773290) (.n 19 17179869184 (.l 17180567573 48676296618) (.n 19 4294967296 (.l
 21475534869 46528812970) (.n 19 1073741824 (.l 22549276693 45991942058) (.n 15 262144 (.l 22906447893
 45813028778) (.n 19 268435456 (.l 22817712149 45813684138) (.n 25 512 (.l 44739093 57266230698) (.n 5
 2863177984 (.l 22906620629 45812856106) (.n 6 133120 (.l 22906620501 45812856234) (.n 5 8589934592 .r (.n 34
 8589934592 (.l 34538695359 28812072192) (.n 3 8589934592 (.l 42949672973 25769803760) (.n 21 2048 (.l 2795541
 63171811242) (.n 34 2147483648 (.l 43128630015 25053975808) (.n 3 2147483648 (.l 45097156621 23622286688) (.n
 15 524288 (.l 22906972821 45812503914) (.n 19 67108864 (.l 22884821013 45813684138) (.n 34 536870912 (.l
 34538695359 33107039488) (.n 19 16777216 (.l 22901598229 45815781290) (.n 3 536870912 (.l 45634027533
 23085415840) (.n 19 12582912 (.l 22914181141 45805295530) (.n 6 2097152 (.l 22911385685 45802542506) (.n 13
 2097152 (.l 22911393813 45802545002) (.n 13 524288 (.l 22906677909 45812340074) (.n 13 131072 (.l 22906612373
 45812340074) (.n 25 268435456 (.l 22861752341 45857724330) (.n 6 134217728 (.l 23040708693 34404478378) (.n 13
 32 (.l 8309 57445178250) (.n 5 133120 (.l 22906914869 45810202506) (.n 11 131072 (.l 22906495061 45812943786)
 (.n 1 2560 .r (.n 1 128 .r (.n 3 640 (.l 22906489485 45812987250) (.l 22906489557
 45812987146))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
 (.n 4 2048 (.n 32 8 (.l 28633115285 40086361450) (.n 32 2 (.l 28633115285 40086361450) (.n 9 10 (.l
 45812983829 938) (.n 30 10 (.l 28633115285 35791394154) (.n 28 10 (.l 24338147989 34717652330) (.n 26 10 (.l
 23264406165 34449216874) (.n 24 10 (.l 31585905301 34382108010) (.n 22 10 (.l 25076345493 34365330794) (.n 20
 10 (.l 28817664661 34361136490) (.n 18 10 (.l 24384285333 34360087914) (.n 16 10 (.l 24349682325 34359825770)
 (.n 14 10 (.l 24341031573 34359760234) (.n 12 10 (.l 24338868885 34359743850) (.n 34 10 (.l 45812984469
 22906492266) (.n 13 2689 (.l 10901 57266230634) (.n 30 34359738368 (.l 24338147989 35791394154) (.n 28
 34359738368 (.l 23264406165 43307586922) (.n 26 34359738368 (.l 22995970709 45186635114) (.n 24 34359738368
 (.l 22928861845 45656397162) (.n 22 34359738368 (.l 22912084629 45773837674) (.n 20 34359738368 (.l
 22907890325 45803197802) (.n 18 34359738368 (.l 22906841749 45810537834) (.n 16 34359738368 (.l 22906579605
 45812372842) (.n 14 34359738368 (.l 34359650965 34359760234) (.n 12 34359738368 (.l 28633114645 34359744362)
 (.n 12 8589934592 (.l 23309150229 42949679018) (.n 14 8589934592 (.l 22906579605 42949694826) (.n 16
 8589934592 (.l 22906579605 45812897130) (.n 18 8589934592 (.l 22906841749 45812634986) (.n 20 8589934592 (.l
 22907890325 45811586410) (.n 22 8589934592 (.l 22912083989 42955265898) (.n 24 8589934592 (.l 22928861205
 42972043114) (.n 26 8589934592 (.l 22995970069 43039151978) (.n 28 8589934592 (.l 23264405525 43307587434) (.n
 30 8589934592 (.l 24338147349 44381329258) (.n 11 641 (.l 2709 57266230634) (.n 27 22593317505 (.l 22727535253
 45991941482) (.n 5 34359738368 .r (.n 6 8 (.l 107 34359737600) (.n 6 536870912 (.l 23443362901 45276113834)
 (.n 7 34359738368 (.l 34359738581 34359737600) (.n 25 23096633985 (.l 23398623893 45320852842) (.n 25
 268435456 (.l 22861752341 45857724266) (.n 6 134217728 (.l 23040709717 45678767018) (.n 32 34359738368 (.l
 28633114645 40086361962) (.n 33 2863311489 (.l 11453246101 57266230634) (.n 35 512 (.l 11453245627
 57266231104) (.n 29 178956801 (.l 715827733 57266230634) (.n 29 128 (.l 715827861 57266230634) (.n 29
 17179869184 (.l 17895696405 48676296554) (.n 29 4294967296 (.l 22190663701 46528812906) (.n 23 2795521 (.l
 11184149 68708292458) (.n 23 17179869184 (.l 17191053333 48676296554) (.n 23 4294967296 (.l 21486020629
 45824169898) (.n 23 1073741824 (.l 22559762453 45824169898) (.n 23 268435456 (.l 22828197909 45857724330) (.n
 23 67108864 (.l 22895306773 45824169898) (.n 21 698369 (.l 2795541 68716681066) (.n 21 34359738368 (.l
 51542403733 11456042346) (.n 21 17179869184 (.l 17182664725 48676296554) (.n 11 17179869184 (.l 17179871893
 48676296042) (.n 23 2147483648 (.l 24707246101 43710240618) (.n 23 512 (.l 17191053845 45824169386) (.n 23 128
 (.l 11184789 57266230634) (.n 23 134217728 (.l 22962415637 45153081194) (.n 23 536870912 (.l 23096633365
 45153081194) (.n 25 2147483648 (.l 24740800533 43710240618) (.n 6 33554432 (.l 22940046421 45779430314) (.n 6
 2147483648 (.l 24382886997 42994412458) (.n 11 5726273536 (.l 22906144789 45812996010) (.n 11 262144 (.l
 22906406933 45812996010) (.n 11 65536 (.l 22906472469 45812996010) (.n 11 16384 (.l 22906488853 45812987818)
 (.n 27 2147483648 (.l 23801276437 43844457834) (.n 6 8192 (.l 22906495061 45812976554) (.n 21 5721031168 (.l
 22903695893 45815780778) (.n 6 8388608 (.l 22909288533 45804645802) (.n 21 33554560 (.l 22920473237
 42963653994) (.n 21 2147483648 (.l 23625115669 43173369194) (.n 21 134217728 (.l 23222462485 42963653994) (.n
 21 536870912 (.l 23088244757 43173369194) (.n 19 174081 (.l 698389 48676296042) (.n 19 512 (.l 17180568085
 45813683626) (.n 19 128 (.l 699029 57266230634) (.n 19 25065160704 (.l 25745336341 42953168234) (.n 19
 16777216 (.l 22901598229 45815781290) (.n 19 134217728 (.l 23220365333 42953168234) (.n 19 536870912 (.l
 23086147605 43173369194) (.n 17 24327006849 (.l 24327137941 42952643946) (.n 15 24326974081 (.l 24327006869
 42953561450) (.n 20 8388608 (.l 22907890325 45811586410) (.n 18 8388608 (.l 22906841749 45812634986) (.n 20
 33554432 (.l 22907890325 45811586410) (.n 20 134217728 (.l 22907890325 45811586410) (.n 20 2147483648 (.l
 22907889685 45098554730) (.n 20 536870912 (.l 22907889685 45811587050) (.n 18 33554432 (.l 22906841749
 45812634986) (.n 18 536870912 (.l 22906841109 45812635626) (.n 18 2147483648 (.l 22906841109 45097506154) (.n
 18 134217728 (.l 22906841749 45812634986) (.n 16 8388608 (.l 22906579605 45812897130) (.n 16 2147483648 (.l
 22906578965 45097244010) (.n 16 33554432 (.l 22906579605 45812897130) (.n 16 134217728 (.l 22906579605
 45812897130) (.n 16 536870912 (.l 22906578965 45812897770) (.n 12 2155872256 (.l 22906497685 45812979050) (.n
 12 536870912 (.l 22906497045 45812979690) (.n 12 33554432 (.l 22906497685 45812979050) (.n 12 134217728 (.l
 22906497685 45812979050) (.n 14 8388608 (.l 22906514069 45812962666) (.n 14 2147483648 (.l 22906513429
 45097178474) (.n 14 134217728 (.l 22906514069 45812962666) (.n 14 33554432 (.l 22906514069 45812962666) (.n 14
 536870912 (.l 22906513429 45812963306) (.n 9 42958061568 (.l 22906492949 45810189162) (.n 17 1073741824 (.l
 22548752405 45813159850) (.n 17 268435456 (.l 22817187861 45813159850) (.n 17 67108864 (.l 22884296725
 45813159850) (.n 17 16777216 (.l 22901073941 45815781290) (.n 17 4194304 (.l 22905268245 45813159850) (.n 17
 1048576 (.l 22906316821 45813159850) (.n 13 17179869184 (.l 17179879445 48676296682) (.n 13 4294967296 (.l
 21474846741 45812996010) (.n 13 1073741824 (.l 22548588565 45812996010) (.n 13 268435456 (.l 22817024021
 45812996010) (.n 13 67108864 (.l 22884132885 45812996010) (.n 13 16777216 (.l 22900910101 45815781290) (.n 15
 1073741824 (.l 22548621333 45813028778) (.n 15 268435456 (.l 22817056789 45813028778) (.n 15 67108864 (.l
 22884165653 45813028778) (.n 15 16777216 (.l 22900942869 45815781290) (.n 15 34359738368 (.l 34359782037
 11453420906) (.n 11 134217728 (.l 22951234197 42953168234) (.n 11 536870912 (.l 23085451285 43173369770) (.n
 11 33554432 (.l 22931311253 42952643946) (.n 11 2147483648 (.l 23622322197 43173369770) (.n 11 8388608 (.l
 22914534037 42952643946) (.n 19 8388608 (.l 22926764693 42953168234) (.n 15 8388608 (.l 22914837141
 42952512874) (.n 6 524288 (.l 22906667093 45812546986) (.n 11 524288 (.l 22906669717 45812544874) (.n 13
 4194304 (.l 22905104405 45812996010) (.n 13 1376256 (.l 22906480661 45812996010) (.n 15 4194304 (.l
 22905137173 45813028778) (.n 15 1048576 (.l 22906185749 45813028778) (.n 15 262144 (.l 22906447893
 45813028778) (.n 19 4194304 (.l 22905792533 45813684138) (.n 6 131072 (.l 22906536021 45812874666) (.n 6
 2097152 (.l 22911385685 42950721450) (.n 6 32768 (.l 22906503253 45812956586) (.n 11 32768 (.l 22906505877
 45812954474) (.n 11 2097152 (.l 22908504725 42950415722) (.n 11 131072 (.l 22906538645 45812872554) (.n 5
 8589936896 (.l 25761411797 42949676330) (.n 15 524288 (.l 22906710677 45812503914) (.n 15 2097152 (.l
 22911429269 42950677866) (.n 5 8388608 (.l 25761411797 42958064938) (.n 31 715827201 (.l 2863310869
 48676296682) (.n 35 8388736 (.l 11444857403 57274619264) (.n 30 17179869184 (.l 7158278165 52971263850) (.n 14
 17179869184 (.l 1789569045 57982080874) (.n 14 131072 (.l 22906514069 45812962666) (.n 14 524288 (.l
 22906514069 45812962666) (.n 14 4194304 (.l 22902712981 45814404458) (.n 14 2097152 (.l 22906514069
 45812962666) (.n 14 4294967296 (.l 1789569045 57982080874) (.n 12 524288 (.l 22906514069 45812815210) (.n 12
 4194304 (.l 22902663829 45814388074) (.n 12 2097152 (.l 22906514069 45812290922) (.n 12 131072 (.l 22906514069
 45812946282) (.n 12 17179869184 (.l 1789569045 57982064490) (.n 12 4294967296 (.l 1789569045 57982064490) (.n
 12 32768 (.l 22906497685 45812979050) (.n 12 65536 (.l 22906432149 45813011818) (.n 16 2097152 (.l 22906578965
 45812897642) (.n 16 524288 (.l 22906578965 45812897642) (.n 14 262144 (.l 22906251925 45813093738) (.n 12
 262144 (.l 22906170005 45813142890) (.n 18 2097152 (.l 22906841109 45812635498) (.n 14 1048576 (.l 22905596565
 45813355882) (.n 12 1048576 (.l 22900927125 45813667178) (.n 24 134217728 (.l 22928861205 45790615402) (.n 14
 67108864 (.l 25529329685 43151021930) (.n 12 67108864 (.l 25529329685 43151005546) (.n 22 536870912 (.l
 22912083989 45807392618) (.n 22 2147483648 (.l 22912083989 45807392618) (.n 22 134217728 (.l 22912083989
 45807392618) (.n 22 33554432 (.l 22912083989 45807392618) (.n 14 16777216 (.l 22891178645 45818598762) (.n 12
 16777216 (.l 22817041045 45824152938) (.n 28 17179869184 (.l 1789569045 58339972970) (.n 28 4294967296 (.l
 1789569045 58339972970) (.n 28 2147483648 (.l 23264405525 45455071082) (.n 14 1073741824 (.l 447391765
 59055822698) (.n 12 1073741824 (.l 447391765 59055806314) (.n 26 17179869184 (.l 447391765 59145279338) (.n 26
 4294967296 (.l 447391765 59145279338) (.n 26 1073741824 (.l 447391765 59145279338) (.n 26 2147483648 (.l
 22995970069 45723506538) (.n 26 536870912 (.l 22995970069 45723506538) (.n 14 268435456 (.l 111847445
 59324258154) (.n 12 268435456 (.l 26645 59413698410) (.n 31 17179869184 (.l 20043180053 48676296554) (.n 6
 8589934592 (.l 31496425557 37223051178) (.n 15 8589934592 (.l 25769846869 37223094186) (.n 15 32 (.l 43125
 68719433610) (.n 9 8192 (.l 22906493013 45812982698) (.n 9 134217728 (.l 22906492949 45801800682) (.n 9
 536870912 (.l 22930237461 45634028522) (.n 35 11408506912 (.l 43615 51494868384) (.n 9 131072 (.l 22906492949
 45812941802) (.n 9 524288 (.l 22906492949 45812810730) (.n 9 2097152 (.l 22906492949 45812286442) (.n 9 32768
 (.l 22906492949 45812974570) (.n 9 33554432 (.l 22906492949 45801800682) (.n 9 19327352832 (.l 6229
 68003644330) (.n 1 704 (.l 22906491587 45812985112) (.n 1 32 (.l 22906491555 45812985176) (.l 22906491565
 45812985170)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
 (.n 5 45634027786 .r (.n 7 34359738368 (.l 34359738581 34359738154) (.n 4 8589934592 (.n 29 34359738410 (.l
 31474057237 35086751082) (.n 33 2863311489 (.l 11453246101 57266230634) (.n 31 33554602 (.l 25769803797
 37223050154) (.n 6 2863310848 (.l 54402918997 14316557738) (.n 31 34359738368 (.l 25769803797 37223050154) (.n
 1 42949673344 (.l 20043180589 48676296146) (.n 1 64 .r (.n 1 16 (.l 20043180717 48676296018) .r)))))))) (.n 1
 34359738368 .r .r))))))

set_option maxRecDepth 100000 in
theorem c31 : chk [D19, D32, D21, D5, D27, D33] D31 t31 = true := by decide +kernel

theorem g31 : Good D31 := fun a ha => chk_sound a [D19, D32, D21, D5, D27, D33] (refs_cons g19 (refs_cons g32 (refs_cons g21 (refs_cons g5 (refs_cons g27 (refs_cons g33 refs_nil)))))) t31 D31 c31 (by decide) ha

def D24 : List ℕ := [F, 45812984818, F, 45810189194, 11285478680, 45812984618, 11453245513, 45812983979, F, 68719473163, F, 68719463083, 68719450207, 68719422123, 68719372319, 68719258283, 68719061023, 68718602923, 68717815839, 68715981483, 68712835083, 68705495723, 68692912139, 68663552683, 68613220383, 68495780523, 68294453279, 67824691883, 67019384843, 65140337323, 61919111179, 54402919083, 41518016523, 11453246123, 28633114890, 45812984744]

set_option maxRecDepth 100000 in
def t24 : Nd :=
  (.n 4 8388608 (.n 29 17358826113 (.l 22190664341 46528812394) (.n 23 22884122625 (.l 22895307413 45824169322)
 (.n 6 33554432 (.l 22917677141 45779431338) (.n 31 17895697025 (.l 20043180693 48676296042) (.n 6 8589934592
 (.l 31406948437 37292955050) (.n 21 45097844778 (.l 22914859029 45804606826) (.n 23 2796160 (.l 22828198549
 45857723754) (.n 23 8589934592 (.l 25778192405 37267789226) (.n 25 22559763073 (.l 22861752981 45857723754)
 (.n 25 268435456 (.l 22861752981 45857723754) (.n 27 17224608385 (.l 22727535253 45991941482) (.n 29
 8589934592 (.l 26482835477 37938877866) (.n 23 134217728 (.l 22962416277 45689951594) (.n 27 5368709120 (.l
 22727535253 45991941482) (.n 6 134217728 (.l 22951231573 45678767530) (.n 6 536870912 (.l 23353884757
 45346018730) (.n 29 4294967296 (.l 22190664341 46528812394) (.n 6 2147483648 (.l 24964497493 35145471402) (.n
 33 2863311489 (.l 11453246101 57266230634) (.n 23 34359738368 (.l 57252249621 11464431018) (.n 23 536870912
 (.l 23432178325 45287298410) (.n 23 2147483648 (.l 25039994901 43676685738) (.n 31 34359738368 (.l 54402919061
 14316557674) (.n 21 128 (.l 23619436565 34362600362) (.n 6 2795520 (.l 23608339029 45111137706) (.n 21
 134217728 (.l 22909288469 45771041706) (.n 21 536870912 (.l 22909288469 45636823978) (.n 21 33554432 (.l
 22909288469 45804596138) (.n 1 45810188544 (.l 22903696045 45815780690) (.n 1 64 (.l 22903696061 45815780674)
 (.n 1 16 (.l 22903696045 45815780690) (.n 6 8 .r (.n 23 8 (.l 8388701 57267628962) (.n 3 536870912 (.l
 22903696053 45815780618) (.n 3 2147483648 (.l 22903696053 45815780618) (.n 3 8589934592 (.l 22903696053
 45815780618) (.n 3 33554432 (.l 22903696053 45815780618) (.n 3 134217728 (.l 22903696053 45815780618) (.n 3
 8388866 (.l 22903696053 45815780618) (.n 23 32 (.l 8388725 57267628938)
 .r)))))))))))))))))))))))))))))))))))))))) (.n 4 2097152 (.n 21 1 (.l 22903696021 45815780714) (.n 21
 17179869184 (.l 22902997013 45815780842) (.n 21 524288 (.l 2796181 62995649898) (.n 21 174720 (.l 22886918805
 45815780714) (.n 21 4294967296 (.l 22903696021 45815780714) (.n 21 1073741824 (.l 22903696021 45815780714) (.n
 21 268435456 (.l 22903696021 45815780714) (.n 21 67108864 (.l 22903696021 45815780714) (.n 21 16777216 (.l
 22903696021 45815780714) (.n 6 8388608 (.l 22913482837 45805295018) (.n 23 2097153 (.l 22894608405
 45824169386) (.n 23 524288 (.l 22895307413 45824169322) (.n 23 131072 (.l 22895307413 45824169322) (.n 23
 32768 (.l 11173909 57266240938) (.n 23 10240 (.l 11184789 63004038506) (.n 23 512 (.l 11184661 57266230698)
 (.n 23 17179869184 (.l 22894608405 45824169386) (.n 23 4294967296 (.l 22894608405 45824169386) (.n 23
 1073741824 (.l 22894608405 45824169386) (.n 23 268435456 (.l 22894608405 45824169386) (.n 23 67108864 (.l
 22895307413 45824169322) (.n 6 33554432 (.l 22917677141 45779430826) (.n 33 2863311489 (.l 11453246101
 57266230634) (.n 31 17895522305 (.l 20043005973 48676296106) (.n 6 8589934592 (.l 31474057301 37239828394) (.n
 19 10737418410 (.l 22908239893 45811062186) (.n 27 44739073 (.l 22727535125 45991941546) (.n 27 17179869184
 (.l 22726836245 45991941546) (.n 27 4294967296 (.l 22726836245 45991941546) (.n 27 1073741824 (.l 22726836245
 45991941546) (.n 25 11184641 (.l 22861752853 45857723818) (.n 25 17179869184 (.l 22861053973 45857723818) (.n
 25 4294967296 (.l 22861053973 45857723818) (.n 25 1073741824 (.l 22861053973 45857723818) (.n 25 536870912 (.l
 23129489429 45320852906) (.n 25 268435456 (.l 22861053973 45857723818) (.n 6 536870912 (.l 23420993621
 45159372202) (.n 6 134217728 (.l 23018340437 45159372202) (.n 21 671088640 (.l 23221764117 45144692202) (.n 21
 34359738368 (.l 57262735381 11456042474) (.n 21 33554432 (.l 22919774229 45782226410) (.n 28 45097854986 (.l
 23263707157 45455420842) (.n 26 36507920394 (.l 22995271701 45723856234) (.n 26 536870912 (.l 22995970709
 45723506026) (.n 26 1073741824 (.l 21921529877 46260377002) (.n 26 8589934592 (.l 22995970709 45723506026) (.n
 24 45097854986 (.l 22928162837 45790965098) (.n 24 1073741824 (.l 21585985557 46461703594) (.n 24 536870912
 (.l 22928861845 45790614890) (.n 24 134217728 (.l 22928861845 45790614890) (.n 24 268435456 (.l 21585985557
 45924832682) (.n 29 21653793409 (.l 22190664341 46528812394) (.n 6 2147483648 (.l 25031606357 43682977194) (.n
 6 698368 (.l 57978563157 10740913578) (.n 21 2147483648 (.l 25050480661 43668297194) (.n 21 8589934592 (.l
 25771900949 37234323434) (.n 31 34359738368 (.l 54402220053 14316557738) (.n 19 134217728 (.l 22907191317
 45769119082) (.n 19 536870912 (.l 22907191317 45634901354) (.n 19 33554432 (.l 22907191317 45802673514) (.n 19
 8388608 (.l 22907191317 45811062122) (.n 22 45801799690 (.l 22912084629 45807392106) (.n 22 67108864 (.l
 21502798485 45840946538) (.n 22 268435456 (.l 21502798485 45908055402) (.n 22 1073741824 (.l 21502798485
 46176490858) (.n 22 524288 (.l 57271124075 6291328) (.n 22 2048 (.l 57271124075 5593856) (.n 22 8192 (.l
 57271124075 5597952) (.n 22 32768 (.l 57271124075 5614336) (.n 22 131072 (.l 57271124075 5679872) (.n 19
 35718692864 (.l 21481127957 46524093802) (.n 1 45812285696 (.l 22905793197 45813683458) (.n 1 64 (.l
 22905793205 45813683522) (.n 1 16 (.l 22905793197 45813683538) (.n 6 8 .r (.n 21 8 (.l 2097245 57266580386)
 (.n 3 41943040 (.l 22905793237 45813683466) (.n 3 8589934592 (.l 22905793237 45813683466) (.n 3 2147483648 (.l
 22905793237 45813683466) (.n 3 671088640 (.l 22905793237 45813683466) (.n 21 32 (.l 2097269 57266580362)
 .r))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.n 4 524288 (.n 29
 178956289 (.l 22190664341 46528812394) (.n 29 512 (.l 17895696917 48676296042) (.n 27 44564481 (.l 22727360533
 45991941546) (.n 33 2863267841 (.l 11453202453 57266230698) (.n 31 715653121 (.l 20043005973 48676296106) (.n
 17 45812329130 (.l 22907015189 45812461482) (.n 1 45812809984 (.l 22906317485 45813159250) (.n 1 64 (.l
 22906317485 45813159234) (.n 1 16 (.l 22906317485 45813159250) (.n 3 45810188546 (.l 22906317493 45813159242)
 (.n 5 45812809994 (.l 22906317525 45813159210) (.n 1 32 (.l 22906317453 45813159266) (.n 3 128 (.l 22906317365
 45813159306) (.n 6 174080 (.l 22906316885 45813159850) (.n 6 8 (.l 93 57267896226) (.n 31 174592 (.l
 2863311381 57266230698) (.n 29 17179869184 (.l 17895522325 46528812970) (.n 27 34359738368 (.l 51718389781
 11632246698) (.n 27 17179869184 (.l 17358651413 45991942058) (.n 27 8 (.l 178782237 57266318242) (.n 27 131072
 (.l 178956821 50286908778) (.n 27 43008 (.l 178956821 50286908842) (.n 27 512 (.l 178956821 46528812458) (.n
 27 128 (.l 178956949 57266230634) (.n 27 4294967296 (.l 21653618709 45991942058) (.n 29 4294967296 (.l
 22190489621 46528812970) (.n 31 17179869184 (.l 20043005973 48676296618) (.n 6 8589934592 (.l 31138512981
 37223093674) (.n 27 8589934592 (.l 30243553301 37402007466) (.n 27 2147483648 (.l 24874844181 43844458410) (.n
 6 2147483648 (.l 23622320213 43665675690) (.n 27 1073741824 (.l 22727360533 45991942058) (.n 6 536870912 (.l
 62813896789 223784362) (.n 27 32 (.l 22727360629 45992115074) (.n 35 11453071520 (.l 22906317327 45813159408)
 (.l 17358651479 51360739240)))))))))))))))))))))))))))))))))))) (.n 4 131072 (.n 19 163841 (.l 22905793173
 45813683562) (.n 17 1 (.l 22906317461 45813159274) (.n 19 22884122624 (.l 22905749525 45813683690) (.n 17
 17179869184 (.l 22906273813 45813159402) (.n 17 4294967296 (.l 22906273813 45813159402) (.n 17 43648 (.l
 174741 57266230634) (.n 17 1073741824 (.l 22906273813 45813159402) (.n 17 357564416 (.l 22906273813
 45813159402) (.n 34 8192 (.l 45812940831 22906533120) (.n 34 2056 (.l 45812940821 22906494378) (.n 19 16777216
 (.l 22905749525 45813683690) (.n 19 4194304 (.l 22905749525 45813683690) (.n 33 2863311489 (.l 11453246101
 57266230634) (.n 17 2097152 (.l 22907322389 45811068906) (.n 17 34359738368 (.l 51539738645 11453945322) (.n
 15 45810196522 (.l 22906622997 45810232170) (.n 5 45810319626 (.l 22909070037 45810406698) (.n 7 34359738368
 (.l 57264832725 11454295850) (.n 29 21653749761 (.l 22190620693 46528834474) (.n 35 2621440 (.l 11450624767
 57268851968) (.n 35 512 (.l 11453245631 57266231040) (.n 35 128 (.l 11453246015 57266230656) (.n 27 44739201
 (.l 178956949 57266230634) (.n 34 2 (.l 45812940821 22906514346) (.n 34 2097152 (.l 45810363051 22908065024)
 (.n 34 524288 (.l 45812460203 22907016448) (.n 34 32768 (.l 45812940831 22906524928) (.n 34 2147483648 (.l
 43665500863 25053975808) (.n 3 34359738368 (.l 34359738379 32209633120) (.n 3 2 (.l 34359738379 32209633120)
 (.n 15 2689 (.l 34359782103 32209589504) (.n 1 34359738368 .r (.n 15 2621440 (.l 22906535957 45812854122) (.n
 5 32768 (.l 22906445877 45813029770) (.n 5 10240 (.l 22906447925 45813028810) (.n 7 2048 (.l 22906448085
 45813028650) (.n 5 2097152 (.l 22906448597 45813028138) (.n 11 651 (.l 34359741099 29707646208) (.n 1
 11453202688 (.l 22906448557 45813028098) (.n 35 8589934592 (.l 22906448639 45813028096) (.n 35 2860646400 (.l
 22906448639 45813028096) (.n 5 524288 (.l 22906448597 45813028138) (.n 3 11450450176 (.l 22906448597
 45813028106) (.n 1 64 .r (.n 1 16 .r (.n 1 128 (.l 22906448437 45813028290) (.n 1 32 (.l 22906448525
 45813028194) (.n 3 128 (.l 22906448437 45813028234) (.n 33 32 (.l 22906448397 11453289824) (.n 35 32 (.l
 22906448523 45813028192) (.n 35 8 (.l 22906448387 45813028264) (.l 11453202459
 57266273536)))))))))))))))))))))))))))))))))))))))))))))))))))) (.n 4 32768 (.n 31 715827841 (.l 20043180693
 48676296042) (.n 15 22906142721 (.l 22906448533 45813028202) (.n 15 262144 (.l 22906448533 45813028202) (.n 29
 17358815233 (.l 22190653461 46528812458) (.n 29 4294967296 (.l 22190653461 46528812458) (.n 23 22819809281 (.l
 22895307285 45824169386) (.n 23 512 (.l 11184661 57266230634) (.n 23 128 (.l 22559763093 46092604778) (.n 23
 67108864 (.l 22895296533 45824169386) (.n 27 44739201 (.l 178956949 57266230634) (.n 6 2147483648 (.l
 25053626453 43665764266) (.n 6 131072 (.l 22906622037 45812854698) (.n 6 33554432 (.l 22939697237 45779703210)
 (.n 21 17180557313 (.l 22903685141 45815780842) (.n 27 23622320128 (.l 24875008021 43844464554) (.n 27
 1073741824 (.l 22727524373 45991941546) (.n 6 536870912 (.l 23443013717 43128903082) (.n 13 32 (.l 28918317083
 13728) (.n 11 128 (.l 31641695253 34359741354) (.n 25 22828198529 (.l 22861752981 45857723754) (.n 21 10240
 (.l 2795541 57266230634) (.n 21 512 (.l 2796053 57266230634) (.n 21 128 (.l 22819809941 45882889578) (.n 19
 163841 (.l 22905782293 45813683690) (.n 19 10240 (.l 699029 57266230634) (.n 19 512 (.l 698901 57266230634)
 (.n 19 128 (.l 22884821653 45830460778) (.n 15 10240 (.l 43669 57266361706) (.n 15 512 (.l 22905137685
 45814076906) (.n 15 128 (.l 22905137813 45814076778) (.n 17 32769 (.l 22906306581 45813159402) (.n 17 10240
 (.l 174741 57267803498) (.n 17 512 (.l 174613 57266230698) (.n 17 128 (.l 174741 57266230634) (.n 31
 17179869184 (.l 20043169813 48676296106) (.n 6 8589934592 (.l 31496077397 37223323050) (.n 6 134217728 (.l
 23040360533 45679039914) (.n 19 17179869184 (.l 22905782293 45813683690) (.n 19 4294967296 (.l 22905782293
 45813683690) (.n 19 8589934592 (.l 25770491925 37223749098) (.n 19 1073741824 (.l 22905782293 45813683690) (.n
 19 268435456 (.l 22905782293 45813683690) (.n 19 67108864 (.l 22905782293 45813683690) (.n 19 536870912 (.l
 23086137365 43129329130) (.n 19 2147483648 (.l 25233621013 43129329130) (.n 19 134217728 (.l 22951919637
 45689951722) (.n 15 134217728 (.l 22951275157 45701092714) (.n 15 536870912 (.l 23085492885 45365548394) (.n
 15 2147483648 (.l 23622363797 43217802602) (.n 15 8589934592 (.l 25769847445 38654661994) (.n 17 17179869184
 (.l 22906306581 45813159402) (.n 17 4294967296 (.l 22906306581 45813159402) (.n 17 1073741824 (.l 22906306581
 45813159402) (.n 17 268435456 (.l 22906306581 45813159402) (.n 17 67108864 (.l 22906306581 45813159402) (.n 21
 4294967296 (.l 22903685141 45815780842) (.n 21 1073741824 (.l 22903685141 45815780842) (.n 21 268435456 (.l
 22903685141 45815780842) (.n 21 67108864 (.l 22903685141 45815780842) (.n 21 536870912 (.l 23088234517
 43131426282) (.n 21 2147483648 (.l 25235718165 43131426282) (.n 21 8589934592 (.l 25772589077 37225846250) (.n
 21 134217728 (.l 22954016789 45689951722) (.n 21 16777216 (.l 22903685141 45815780842) (.n 17 16777216 (.l
 22906306581 45813159402) (.n 15 33554432 (.l 22917720725 45784978794) (.n 21 33554432 (.l 22920462357
 45782226410) (.n 13 36507222026 (.l 22906524693 45097167722) (.n 13 512 (.l 22906503189 34359752554) (.n 13
 128 (.l 22906503189 34359752170) (.n 13 134217728 (.l 22906524693 45768256362) (.n 13 536870912 (.l
 22906524693 45634038634) (.n 13 8388608 (.l 22906524693 45810199402) (.n 13 8589934592 (.l 22906524693
 42949684074) (.n 13 33554432 (.l 22906524693 45801810794) (.n 33 713031680 (.l 55837371051 12798219604) (.n 19
 16777216 (.l 22905782293 45813683690) (.n 19 33554432 (.l 23262298133 42953168362) (.n 33 2150268929 (.l
 11453235221 57266230698) (.n 19 34359738368 (.l 51540295701 14316564458) (.n 21 34359738368 (.l 51542392853
 14316564458) (.n 15 34359738368 (.l 51539651221 3495274) (.n 31 34359738368 (.l 54402908181 14316564394) (.n
 33 8192 (.l 11453243413 57266230698) (.n 33 2560 (.l 11453245973 57266230634) (.n 33 128 (.l 11453246101
 57266230634) (.n 6 8388608 (.l 32942063701 34363600298) (.n 15 8388608 (.l 22909331989 42952513002) (.n 17
 4194304 (.l 22905268757 45813683690) (.n 17 1048576 (.l 22906317333 45813159402) (.n 13 2097152 (.l
 22906524693 45812296554) (.n 19 8388608 (.l 25409792533 42953168362) (.n 6 524288 (.l 22906667093 45812460970)
 (.n 19 4194304 (.l 22905793045 45813683690) (.n 6 2097152 (.l 24342691925 34360710570) (.n 15 2097152 (.l
 22907234837 42950415850) (.n 15 524288 (.l 22906710677 45812503914) (.n 6 10240 (.l 22907136597 45812340138)
 (.n 5 45812318474 (.l 22907136725 45812340010) (.n 7 34359738368 (.l 51539607765 1010474) (.n 13 655360 (.l
 22906503189 45812951978) (.n 5 524288 (.l 22906481365 45812995370) (.n 5 131072 (.l 22906481365 45812995370)
 (.n 5 10240 (.l 22906480693 45812996042) (.n 7 2048 (.l 22906480853 45812995882) (.n 1 45812974016 (.l
 22906481197 45812995522) (.n 1 16 .r (.n 6 8 .r (.n 15 32 (.l 32885 51536811914) (.n 15 8 (.l 32861
 45813039010)
 .r))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
 .r)))))

set_option maxRecDepth 100000 in
theorem c24 : chk [D5, D25, D26, D27, D28, D30, D31] D24 t24 = true := by decide +kernel

theorem g24 : Good D24 := fun a ha => chk_sound a [D5, D25, D26, D27, D28, D30, D31] (refs_cons g5 (refs_cons g25 (refs_cons g26 (refs_cons g27 (refs_cons g28 (refs_cons g30 (refs_cons g31 refs_nil))))))) t24 D24 c24 (by decide) ha

def D79 : List ℕ := [F, F, F, 2795850, F, 42949673258, 27917287547, F, F, F, F, F, F, F, F, F, F, 45634202303, F, F, F, F, F, F, F, F, F, 45278909738, F, 65137541419, F, 54402919083, F, 11453246443, 33643910442, F]

set_option maxRecDepth 100000 in
def t79 : Nd :=
  (.n 17 536870912 (.l 23085624021 45278909738) (.n 29 17179869185 (.l 22190664405 46528812330) (.n 29
 4294967296 (.l 22190664405 46528812330) (.n 6 2147483648 (.l 23622320213 43665501098) (.n 17 2147483648 (.l
 23622494933 43668297002) (.n 31 715827841 (.l 20043180757 48676295978) (.n 31 17179869184 (.l 20043180757
 48676295978) (.n 6 8589934592 (.l 30064771157 37938877866) (.n 33 128 (.l 17179869307 14316557696) (.n 34
 2147483648 (.l 42949847743 25053975872) (.n 34 8589934592 (.l 37223049899 31496426752) (.n 5 266 (.l
 45812984533 22906492202) (.n 34 10 (.l 45810188341 22909287754) (.n 3 2795520 (.l 45812983819 22906492256) (.n
 31 32 (.l 20043180725 48676296010) (.n 5 8589934592 (.l 25769803829 37223050058) (.n 33 1 (.l 11453246133
 57266230602) (.n 33 32 (.l 11453246133 57266230602) (.l 34359738421 11453246282)))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c79 : chk [] D79 t79 = true := by decide +kernel

theorem g79 : Good D79 := fun a ha => chk_sound a [] refs_nil t79 D79 c79 (by decide) ha

def D81 : List ℕ := [F, 45812984738, F, 42952468810, F, 45812288298, 11453071433, 11453245611, F, 45812982282, F, 68719462699, F, 68719419691, F, 68719248171, F, 68718559530, F, 68715981483, F, 68706893739, F, 68669145003, F, 68518150059, F, 67914170283, F, 65145847723, F, 55834492843, F, 11453246123, 28722353450, 45812984744]

set_option maxRecDepth 100000 in
def t81 : Nd :=
  (.n 6 8 (.l 22906491997 45812984738) .r)

set_option maxRecDepth 100000 in
theorem c81 : chk [D76] D81 t81 = true := by decide +kernel

theorem g81 : Good D81 := fun a ha => chk_sound a [D76] (refs_cons g76 refs_nil) t81 D81 c81 (by decide) ha

def D82 : List ℕ := [F, 45812984818, F, 2097160, F, 45812288298, 11453071433, 11453245611, F, 45812982282, F, 68719462699, F, 68719419691, F, 68719248171, F, 68718559530, F, 45634551810, F, 68706893739, F, 68669145003, F, 68518150059, F, 67914170283, F, 65145847723, F, 55834492843, F, 11453246123, 28722353450, 45812984744]

set_option maxRecDepth 100000 in
def t82 : Nd :=
  (.n 1 45810189152 (.l 22908239885 45810887522) (.n 1 16 (.l 22907191309 45634901330) .r))

set_option maxRecDepth 100000 in
theorem c82 : chk [D81] D82 t82 = true := by decide +kernel

theorem g82 : Good D82 := fun a ha => chk_sound a [D81] (refs_cons g81 refs_nil) t82 D82 c82 (by decide) ha

def D80 : List ℕ := [F, 45812984818, F, 2795528, F, 536870944, 11453071465, 11453245611, F, 45812982282, F, 68719462699, F, 68719419691, F, 68719248171, F, 68718559530, F, 45634551850, F, 43490039594, F, 68669145003, F, 68518150059, F, 43131426218, F, 65145847723, F, 55834492843, F, 11453246123, 28722353450, 45812984744]

set_option maxRecDepth 100000 in
def t80 : Nd :=
  (.n 6 32 .r (.n 1 45812984704 .r (.n 21 8 (.l 2795533 45815781362) (.n 27 8 (.l 178956301 45991942130) (.n 21
 536870912 (.l 24161986573 43131426290) (.n 1 32 .r (.n 19 40 (.l 699053 50286908754) (.n 3 2097152 .r (.n 19
 536870912 (.l 23262308365 42953168754) (.l 23085449269 45098204426))))))))))

set_option maxRecDepth 100000 in
theorem c80 : chk [D75, D81, D82] D80 t80 = true := by decide +kernel

theorem g80 : Good D80 := fun a ha => chk_sound a [D75, D81, D82] (refs_cons g75 (refs_cons g81 (refs_cons g82 refs_nil))) t80 D80 c80 (by decide) ha

def D85 : List ℕ := [F, 57267628962, F, F, F, F, 11450450005, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 11453245533, F, F]

set_option maxRecDepth 100000 in
def t85 : Nd :=
  (.n 33 8 (.l 11450450013 57267628962) (.l 11453245525 57266231210))

set_option maxRecDepth 100000 in
theorem c85 : chk [] D85 t85 = true := by decide +kernel

theorem g85 : Good D85 := fun a ha => chk_sound a [] refs_nil t85 D85 c85 (by decide) ha

def D84 : List ℕ := [F, 57267628962, F, F, F, F, 11450450005, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 11453071455, F, 57268852136]

set_option maxRecDepth 100000 in
def t84 : Nd :=
  (.n 33 8 .r (.n 33 2621440 .r (.l 11450450007 57268852136)))

set_option maxRecDepth 100000 in
theorem c84 : chk [D85] D84 t84 = true := by decide +kernel

theorem g84 : Good D84 := fun a ha => chk_sound a [D85] (refs_cons g85 refs_nil) t84 D84 c84 (by decide) ha

def D83 : List ℕ := [F, 51542404018, F, 22906667021, F, F, 11450450013, F, F, F, F, F, F, F, F, F, F, 45812416832, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 11453071455, F, 68719302056]

set_option maxRecDepth 100000 in
def t83 : Nd :=
  (.n 1 16 (.l 22906667021 45812460370) (.n 35 11452547072 (.l 22906667021 45812503904) (.n 6 8 (.l 93
 62992853922) .r)))

set_option maxRecDepth 100000 in
theorem c83 : chk [D84] D83 t83 = true := by decide +kernel

theorem g83 : Good D83 := fun a ha => chk_sound a [D84] (refs_cons g84 refs_nil) t83 D83 c83 (by decide) ha

def D87 : List ℕ := [F, 10485762, F, F, F, 22906667061, F, F, F, F, F, F, F, F, F, F, F, 45812460298, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t87 : Nd :=
  (.n 17 8 (.l 22916628483 174936) (.l 22906667061 45812460290))

set_option maxRecDepth 100000 in
theorem c87 : chk [] D87 t87 = true := by decide +kernel

theorem g87 : Good D87 := fun a ha => chk_sound a [] refs_nil t87 D87 c87 (by decide) ha

def D86 : List ℕ := [F, 34560540786, F, 1162346504, F, 1572896, 45812285533, F, F, F, F, F, F, 68623542955, F, F, F, 8519680, F, F, F, F, 68691700399, 68664644907, 68617251499, F, 68314202123, F, 67106242571, F, 62274404363, F, 42947051583, F, 34357291946, F]

set_option maxRecDepth 100000 in
def t86 : Nd :=
  (.n 32 10 (.l 62990232277 5727147306) (.n 30 8 (.l 24335526581 35792966922) (.n 28 8 (.l 23261784791
 360535336) (.n 1 176160864 (.l 22907715597 45810406754) (.n 1 16 (.l 22906667021 45810363218) (.n 1 2097152 .r
 (.n 6 8 (.l 109 57266754818) (.n 23 22884122633 (.l 22894783149 45824693506) (.n 13 33554432 (.l 22917688021
 45780522282) (.n 24 8388608 (.l 68691700399 25351424) (.n 26 41943040 (.l 68608862891 109237504) (.n 28
 176160768 (.l 68272259083 444771584) (.n 30 713031680 (.l 66930081795 1786949032) (.n 32 2860515328 (.l
 61561372675 7155658152) (.n 34 11450449920 (.l 40086536245 28630537472) (.l 45812285525
 22906842026))))))))))))))))

set_option maxRecDepth 100000 in
theorem c86 : chk [D87] D86 t86 = true := by decide +kernel

theorem g86 : Good D86 := fun a ha => chk_sound a [D87] (refs_cons g87 refs_nil) t86 D86 c86 (by decide) ha

def D88 : List ℕ := [F, 34823908338, F, 22901424141, F, 524320, 11442061405, F, F, F, F, F, F, F, F, F, F, 33685504, F, F, F, F, F, 68663552687, F, F, F, F, F, F, F, F, F, 11453071455, F, 68714059176]

set_option maxRecDepth 100000 in
def t88 : Nd :=
  (.n 1 167772256 (.l 22911909901 45802018146) (.n 1 16 (.l 22906667021 45801974610) (.n 6 8 (.l 22548578397
 46098197410) (.n 1 8388608 .r (.n 23 45768245250 (.l 22917851861 45779604778) (.n 33 8 .r (.n 35 11442061312
 (.l 22895307437 45824169216) .r)))))))

set_option maxRecDepth 100000 in
theorem c88 : chk [D87, D85, D71] D88 t88 = true := by decide +kernel

theorem g88 : Good D88 := fun a ha => chk_sound a [D87, D85, D71] (refs_cons g87 (refs_cons g85 (refs_cons g71 refs_nil))) t88 D88 c88 (by decide) ha

def D90 : List ℕ := [F, 40081293570, F, F, F, F, 8724152413, F, F, F, F, F, F, F, F, F, F, 20042656445, F, F, F, F, F, F, F, 68495780575, F, F, F, F, F, 54358704139, F, 14340150698, F, 51518461352]

set_option maxRecDepth 100000 in
def t90 : Nd :=
  (.n 6 8 (.l 109 57266754818) (.n 31 17179869185 (.l 20042656445 48676820226) (.n 6 8589934592 (.l 30064771157
 37273556394) (.n 31 8 (.l 2852126813 57271823266) (.n 31 524288 (.l 2863310933 57266231210) (.n 31 34359738368
 (.l 54358179925 14340150698) (.n 25 2147483658 (.l 23219667029 45142594986) (.n 25 8589934592 (.l 22951231573
 42995111338) (.n 25 536870912 (.l 22951231573 45679465898) (.n 25 34359738368 (.l 28588376149 34405176746)
 .r))))))))))

set_option maxRecDepth 100000 in
theorem c90 : chk [D18] D90 t90 = true := by decide +kernel

theorem g90 : Good D90 := fun a ha => chk_sound a [D18] (refs_cons g18 refs_nil) t90 D90 c90 (by decide) ha

def D89 : List ℕ := [F, 40259551602, F, 22906667021, F, 336068640, 11408506973, F, F, F, F, F, F, F, F, F, F, 134392320, F, F, F, F, F, F, F, 68495780575, F, 67825740715, F, 65229641131, F, 54358704139, F, 17158722987, F, 51518461352]

set_option maxRecDepth 100000 in
def t89 : Nd :=
  (.n 29 33554432 (.l 22906667061 704817920) (.n 29 10485760 (.l 22906667061 715303680) (.n 33 2818572288 (.l
 22928687165 11408681728) (.n 27 22548578305 (.l 22727011029 45992465706) (.n 6 536870912 (.l 23441965141
 45277162410) (.n 29 1 (.l 17895172821 48676820266) (.n 29 17179869184 (.l 22146099925 46530385194) (.n 29
 4294967296 (.l 22190140117 46529336618) (.n 33 1 (.l 11452721877 57266754858) (.n 6 2147483648 (.l 23622320213
 43710764458) (.n 1 178258032 (.l 22906667021 45812460402) .r)))))))))))

set_option maxRecDepth 100000 in
theorem c89 : chk [D90] D89 t89 = true := by decide +kernel

theorem g89 : Good D89 := fun a ha => chk_sound a [D90] (refs_cons g90 refs_nil) t89 D89 c89 (by decide) ha

def D92 : List ℕ := [F, F, F, F, F, F, 2147483733, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 53731786839, F, 16822261163, F, 49034515880]

set_option maxRecDepth 100000 in
def t92 : Nd :=
  (.n 31 2 (.l 19327352919 49034515880) (.n 31 44564480 (.l 2863136853 57266231210) (.n 31 131072 (.l 2863267925
 57266231210) (.n 33 2147483649 (.l 11450450005 57267628970) (.l 53687091285 14674777514)))))

set_option maxRecDepth 100000 in
theorem c92 : chk [] D92 t92 = true := by decide +kernel

theorem g92 : Good D92 := fun a ha => chk_sound a [] refs_nil t92 D92 c92 (by decide) ha

def D93 : List ℕ := [F, 34359738706, F, 22906667021, F, F, F, F, F, F, F, F, F, F, F, F, F, 45097331578, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t93 : Nd :=
  (.n 17 8 (.l 174765 57274619218) (.l 22906667021 45097331570))

set_option maxRecDepth 100000 in
theorem c93 : chk [] D93 t93 = true := by decide +kernel

theorem g93 : Good D93 := fun a ha => chk_sound a [] refs_nil t93 D93 c93 (by decide) ha

def D91 : List ℕ := [F, 34360263026, F, 22906667021, F, F, 2147483741, F, F, F, F, F, F, F, F, F, F, 45097331464, F, F, F, F, F, F, F, F, F, F, F, F, F, 54402875487, F, 16822261163, F, 51181999528]

set_option maxRecDepth 100000 in
def t91 : Nd :=
  (.n 1 524320 (.n 6 8 (.l 22906491997 45812984738) (.n 17 8 (.l 24337973333 42949891498) (.n 31 536870913 (.l
 19864223829 48676296106) (.n 31 134217728 (.l 19998441557 48676296106) (.n 31 8 (.l 2862612573 57266580386)
 (.n 35 10737418240 (.l 22906929165 45097331456) .r)))))) .r)

set_option maxRecDepth 100000 in
theorem c91 : chk [D92, D93] D91 t91 = true := by decide +kernel

theorem g91 : Good D91 := fun a ha => chk_sound a [D92, D93] (refs_cons g92 (refs_cons g93 refs_nil)) t91 D91 c91 (by decide) ha

def D95 : List ℕ := [F, 34639184210, F, 22911909901, F, 22906841141, 11442061405, F, F, 45810189056, F, F, F, F, F, F, F, 11408637960, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 11453071455, F, 68714059176]

set_option maxRecDepth 100000 in
def t95 : Nd :=
  (.n 35 11442061312 (.l 22906841141 45810189056) (.n 17 8 (.l 174765 46535628114) (.n 33 2818572297 (.l
 11408681645 57288774994) (.n 1 80 (.l 22911909901 45768463698) (.n 6 8 (.l 22548578397 46081420194) .r)))))

set_option maxRecDepth 100000 in
theorem c95 : chk [D71] D95 t95 = true := by decide +kernel

theorem g95 : Good D95 := fun a ha => chk_sound a [D71] (refs_cons g71 refs_nil) t95 D95 c95 (by decide) ha

def D96 : List ℕ := [F, 34493956354, F, F, F, 22906667061, F, F, F, F, F, F, F, F, F, F, F, 45768420106, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t96 : Nd :=
  (.n 17 8 (.l 174765 57355883778) (.l 22906667061 45768420098))

set_option maxRecDepth 100000 in
theorem c96 : chk [] D96 t96 = true := by decide +kernel

theorem g96 : Good D96 := fun a ha => chk_sound a [] refs_nil t96 D96 c96 (by decide) ha

def D97 : List ℕ := [F, 34393293058, F, F, F, 22906667061, F, F, F, F, F, F, F, F, F, F, F, 45801974538, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t97 : Nd :=
  (.n 17 8 (.l 174765 57288774914) (.l 22906667061 45801974530))

set_option maxRecDepth 100000 in
theorem c97 : chk [] D97 t97 = true := by decide +kernel

theorem g97 : Good D97 := fun a ha => chk_sound a [] refs_nil t97 D97 c97 (by decide) ha

def D98 : List ℕ := [F, 34360263026, F, 22906667021, F, F, 2684354653, F, F, F, F, F, F, F, F, F, F, 45097331464, F, F, F, F, F, F, F, F, F, F, F, F, F, 54402875487, F, 16822261163, F, 51181999528]

set_option maxRecDepth 100000 in
def t98 : Nd :=
  (.n 6 536870912 (.l 23443538005 45097331626) .r)

set_option maxRecDepth 100000 in
theorem c98 : chk [D91] D98 t98 = true := by decide +kernel

theorem g98 : Good D98 := fun a ha => chk_sound a [D91] (refs_cons g91 refs_nil) t98 D98 c98 (by decide) ha

def D101 : List ℕ := [F, F, F, F, F, F, 536870997, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 34896609365, F, F, F, 14327698859, F, F]

set_option maxRecDepth 100000 in
def t101 : Nd :=
  (.n 33 10485761 (.l 11453202517 57266230698) (.l 34896609365 14317213098))

set_option maxRecDepth 100000 in
theorem c101 : chk [] D101 t101 = true := by decide +kernel

theorem g101 : Good D101 := fun a ha => chk_sound a [] refs_nil t101 D101 c101 (by decide) ha

def D100 : List ℕ := [F, 57267628962, F, F, F, F, 536870997, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 34896609365, F, F, F, 17179825579, F, F]

set_option maxRecDepth 100000 in
def t100 : Nd :=
  (.n 33 2860515337 .r .r)

set_option maxRecDepth 100000 in
theorem c100 : chk [D85, D101] D100 t100 = true := by decide +kernel

theorem g100 : Good D100 := fun a ha => chk_sound a [D85, D101] (refs_cons g85 (refs_cons g101 refs_nil)) t100 D100 c100 (by decide) ha

def D99 : List ℕ := [F, 57267628962, F, F, F, F, 536870997, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 34896609367, F, F, F, 17179825579, F, 50914481576]

set_option maxRecDepth 100000 in
def t99 : Nd :=
  (.n 29 2 (.l 17716740183 50914481576) .r)

set_option maxRecDepth 100000 in
theorem c99 : chk [D100] D99 t99 = true := by decide +kernel

theorem g99 : Good D99 := fun a ha => chk_sound a [D100] (refs_cons g100 refs_nil) t99 D99 c99 (by decide) ha

def D94 : List ℕ := [F, 34538520946, F, 524296, F, 524320, 11450450013, F, F, 34357379805, F, F, F, F, F, F, F, 11442192392, F, F, F, F, F, 68663552687, F, 68495780575, F, 67824691851, F, 65140162571, F, 54402744331, 42947051531, 11453071371, 32928781738, 51181520136]

set_option maxRecDepth 100000 in
def t94 : Nd :=
  (.n 6 8388608 (.l 22915055701 45801974698) (.n 32 8388608 (.l 62981668991 5735012096) (.n 9 8388608 (.n 17
 33554432 .r (.n 1 176160880 (.l 22907103245 45812286322) .r)) (.n 17 33554432 .r (.n 6 33554432 (.l
 22940221525 45768420266) (.n 32 33554432 (.l 62948114559 5760177920) (.n 9 33554432 (.n 1 167772160 (.l
 22906667061 45801800450) (.n 1 32 (.l 22906667021 45801800546) .r)) (.n 9 134217728 (.n 27 22548578305 (.l
 22726836949 45992291626) (.n 6 536870912 (.l 23353884757 45344271274) (.n 1 134217728 .r (.n 29 134217729 (.l
 17850958549 46529336618) (.n 29 17179869184 (.l 17894998741 46529336618) (.n 29 33554432 (.l 22906667061
 704643840) (.n 29 10485760 (.l 22906667061 715129600) (.n 29 4294967296 (.l 22189966037 46529336618) (.n 33
 2818572288 (.l 22906667061 11408507648) (.n 33 33554432 (.l 22906667061 11442062080) (.n 33 10485760 (.l
 22906667061 11452547840) (.n 35 11408506880 (.l 22929909815 45768246016) (.n 1 64 (.l 22907715597 45768246082)
 (.n 1 33554432 .r (.n 1 8388608 .r (.n 31 17894998017 (.l 20042482357 48676820234) (.n 6 2147483648 (.l
 23622320213 43844807594) (.n 33 3 (.l 11408507607 57288600840) (.n 17 8589934592 (.l 25769978581 37403579690)
 (.n 27 8589934592 (.l 31316771541 37402531114) (.n 27 2147483648 (.l 24830280405 43844807978) (.n 27
 34359738368 (.l 55968793301 12170472714) (.n 27 2 (.l 21609054935 12170472712) (.n 1 2097152 .r (.n 1 32 (.l
 178956941 46528812386) (.n 1 16 (.l 178956973 57803101522) .r)))))))))))))))))))))))))) (.n 17 134217728 (.n
 31 33554432 (.l 22906667061 2852301568) (.n 31 8388608 (.l 22906667061 2860690176) (.n 31 2097152 (.l
 22906667061 2862787328) .r))) (.n 6 134217728 (.l 23040884821 45634202538) (.n 32 134217728 (.l 62813896831
 5860841216) (.n 1 134217728 .r (.n 1 33554432 .r (.n 1 10485760 .r (.n 6 8589934592 (.n 31 536870912 (.l
 31496339541 37223050154) (.n 31 8 (.l 31496339541 37223050154) (.n 31 2 (.l 25769803861 37223225258) (.n 31
 524288 (.l 48676208727 2863311784) (.n 33 1 (.l 8589934677 57266230698) (.n 31 33554432 (.l 31496339541
 37223050154) (.n 31 8388608 (.l 31496339541 37223050154) (.n 31 2097152 (.l 31496339541 37223050154) (.n 31
 134217728 (.l 31496339541 37223050154) (.n 33 2147483648 (.l 10737418325 57266230698) (.n 17 2147483648 (.l
 53687266005 14675694890) (.n 33 536870912 (.l 11453245525 57266231210) (.n 17 536870912 (.l 54224136917
 14407259434) (.n 17 8 (.l 28632940629 34359956906) (.n 32 2684354560 (.l 25769803861 41518192042) (.n 34
 8589934592 (.l 40086536203 25770022144) (.l 42949673045 24338847146))))))))))))))))) (.n 1 64 (.n 17 8 .r (.l
 22906667053 45634245954)) (.n 9 536870912 (.n 29 1 (.l 713032405 48677737770) (.n 29 17179869184 (.l
 17716740821 48676646186) (.n 29 33554432 (.l 31496601653 704643840) (.n 29 10485760 (.l 31496601653 715129600)
 (.n 29 4294967296 (.l 22011708117 46529172778) (.n 6 2147483648 (.l 24964497493 43669869994) (.n 1 16 (.l
 22906667053 45634028370) (.n 1 32 (.l 22995970061 45634028386) (.n 6 8 (.l 22900899933 45816130466) (.n 17 8
 .r (.n 29 8 (.l 715129517 50824303874) (.n 29 524288 (.l 715827285 57266231210) (.n 35 11442061312 (.l
 22911909901 45802018048) (.n 29 2 .r (.n 29 34359738368 .r (.n 31 536870913 (.l 2684354645 48765774762) (.n 31
 134217728 (.l 20031995989 48681888682) (.n 31 41943040 (.l 2863136853 57266231210) (.n 31 17179869184 (.l
 19864223829 48677868970) (.l 26440892501 37944470442)))))))))))))))))))) (.n 17 536870912 (.n 29 1 (.l
 537045717 48676820266) (.n 29 134217728 (.l 31496601653 671263488) (.n 29 41943040 (.l 31496601653 713206528)
 (.n 29 2097152 (.l 31496601653 715303680) (.n 29 17179869184 (.l 17895172821 48676820266) (.n 29 4294967296
 (.l 22011882197 46529336618) (.n 1 16 (.l 22906667021 45634202450) (.n 6 2147483648 (.l 25053888597
 43665501098) (.n 6 8 (.l 22906491997 45812984738) (.n 9 8 (.l 45634027605 936) (.n 29 8 (.l 715128925
 48676820386) (.n 31 536870912 (.l 20043180629 48676296106) (.n 9 2147483648 (.l 23265714261 45097157546) (.n
 29 524288 (.l 715827285 57266231210) (.n 31 1 (.l 2852126805 57271823274) (.n 31 17179869184 (.l 20031995989
 48681888682) (.n 9 8589934592 (.l 23265716309 42949673898) (.n 31 178782208 (.l 20043006037 48676296618) (.n
 29 8589934592 (.l 26306674773 37945693610) (.n 35 11274289152 (.l 22906929877 45634202880)
 .r)))))))))))))))))))) .r))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c94 : chk [D88, D95, D96, D97, D87, D90, D89, D93, D98, D99, D100] D94 t94 = true := by decide +kernel

theorem g94 : Good D94 := fun a ha => chk_sound a [D88, D95, D96, D97, D87, D90, D89, D93, D98, D99, D100] (refs_cons g88 (refs_cons g95 (refs_cons g96 (refs_cons g97 (refs_cons g87 (refs_cons g90 (refs_cons g89 (refs_cons g93 (refs_cons g98 (refs_cons g99 (refs_cons g100 refs_nil))))))))))) t94 D94 c94 (by decide) ha

def D103 : List ℕ := [F, 45812984818, F, 42952468810, F, 45812288298, 11453071433, 11453245611, F, 45812982282, F, 68719462699, F, 68719419691, F, 68719248171, F, 68718559530, F, 68715981483, F, 68706893739, F, 22895307433, F, 68518150059, F, 67914170283, F, 65145847723, F, 55834492843, F, 11453246123, 28722353450, 45812984744]

set_option maxRecDepth 100000 in
def t103 : Nd :=
  (.n 1 64 (.l 22895307437 45824169282) (.n 1 16 (.l 22895307437 45824169298) .r))

set_option maxRecDepth 100000 in
theorem c103 : chk [D81] D103 t103 = true := by decide +kernel

theorem g103 : Good D103 := fun a ha => chk_sound a [D81] (refs_cons g81 refs_nil) t103 D103 c103 (by decide) ha

def D105 : List ℕ := [F, 34370921378, F, 42952468810, F, 45812288298, 11453071433, 11453245611, F, 45812982282, F, 68719462699, F, 68719419691, F, 68719248171, F, 68718559530, F, 68715981483, F, 68706893739, F, 68669145003, F, 68518150059, F, 67914170283, F, 65145847723, F, 55834492843, F, 11450450091, 28722353450, 45812984232]

set_option maxRecDepth 100000 in
def t105 : Nd :=
  (.n 6 8 (.l 93 57271826338) .r)

set_option maxRecDepth 100000 in
theorem c105 : chk [D77] D105 t105 = true := by decide +kernel

theorem g105 : Good D105 := fun a ha => chk_sound a [D77] (refs_cons g77 refs_nil) t105 D105 c105 (by decide) ha

def D104 : List ℕ := [F, 34359739346, F, 42952468810, F, 45812288298, 11453071465, 169, F, 45812982282, F, 68719462699, F, 68719419691, F, 68719248171, F, 68718559530, F, 68715981483, F, 68706893739, F, 68669145003, F, 68518150059, F, 67914170283, F, 65145847723, F, 55834492843, F, 11450450091, 28722353450, 45812984232]

set_option maxRecDepth 100000 in
def t104 : Nd :=
  (.n 1 64 (.l 173 57266236226) (.n 1 16 (.l 173 57266236242) (.n 6 32 (.l 109 57266232194) .r)))

set_option maxRecDepth 100000 in
theorem c104 : chk [D105] D104 t104 = true := by decide +kernel

theorem g104 : Good D104 := fun a ha => chk_sound a [D105] (refs_cons g105 refs_nil) t104 D104 c104 (by decide) ha

def D107 : List ℕ := [F, F, F, 45812941130, F, 22906519605, F, F, F, F, F, F, F, 45812951914, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t107 : Nd :=
  (.n 13 32 (.l 22906481333 45812995402) (.l 22906519605 45812951882))

set_option maxRecDepth 100000 in
theorem c107 : chk [] D107 t107 = true := by decide +kernel

theorem g107 : Good D107 := fun a ha => chk_sound a [] refs_nil t107 D107 c107 (by decide) ha

def D108 : List ℕ := [F, 386, F, 17180043277, F, 21486020661, 11453071453, F, F, F, F, F, F, F, F, F, F, 68718646698, F, 68716058027, F, 68705572267, F, 68663552939, F, 68495783339, F, 67824694698, F, 65498240427, F, 55834498987, F, 11475604875, F, F]

set_option maxRecDepth 100000 in
def t108 : Nd :=
  (.n 6 8 (.l 93 45812995490) (.n 17 21474836488 (.l 21475010573 45813159842) (.n 19 22884286473 (.l 22884821005
 45813684130) (.n 19 16777216 (.l 22901598221 45813684130) (.n 19 4194304 (.l 22905792525 45813684130) (.n 6
 2097152 (.l 22908502101 45810931114) (.n 17 1073741824 (.l 22548752397 45813159842) (.n 17 268435456 (.l
 22817187853 45813159842) (.n 17 88080384 (.l 22905268237 45813159842) (.n 17 1048576 (.l 22906316813
 45813159330) (.n 6 524288 (.l 22906929237 45812503978) (.n 21 688129 (.l 17182664717 45815781282) (.n 21
 17179869184 (.l 17182664717 45815781282) (.n 21 4294967296 (.l 21477632013 45815781282) (.n 21 1073741824 (.l
 22551373837 45815781282) (.n 21 268435456 (.l 22819809293 45815781282) (.n 29 17358815233 (.l 17895696397
 46528812962) (.n 27 17179869184 (.l 17358825485 45991942050) (.n 25 11173897 (.l 17224607757 45857724322) (.n
 25 17179869184 (.l 17224607757 45857724322) (.n 23 2785289 (.l 17191053325 45824169890) (.n 23 17179869184 (.l
 17191053325 45824169890) (.n 21 67108864 (.l 22886918157 45815781282) (.n 21 16777216 (.l 22903695373
 45815781282) (.n 6 8388608 (.l 22913482837 45804639658) (.n 33 2852126721 .r (.n 23 4294967296 (.l 21486020621
 45824169890) (.n 25 5637144576 (.l 22861752333 45857724322) (.n 31 715816961 (.l 20043180045 48676296610) (.n
 33 8 .r (.n 31 17179869184 (.l 20043180045 48676296610) (.n 6 8589934592 (.l 25769803861 37938976682) (.n 6
 134217728 (.l 22951231573 45678769578) (.n 33 11141120 .r (.n 33 32768 .r (.n 23 35701915648 (.l 57187936309
 11464430978) (.n 23 67108864 (.l 22895306805 45824169346) (.n 6 33554432 (.l 22934454357 45779430314) (.n 27
 4294967296 (.l 21653792821 45991941506) (.n 27 1073741824 (.l 22727534645 45991941506) (.n 6 536870912 (.l
 23085449301 45276116394) .r)))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c108 : chk [D85, D45] D108 t108 = true := by decide +kernel

theorem g108 : Good D108 := fun a ha => chk_sound a [D85, D45] (refs_cons g85 (refs_cons g45 refs_nil)) t108 D108 c108 (by decide) ha

def D109 : List ℕ := [F, 57267628962, F, F, F, F, 11450450005, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 11453245535, F, 57266361768]

set_option maxRecDepth 100000 in
def t109 : Nd :=
  (.n 33 2 (.l 11450450007 57266361768) .r)

set_option maxRecDepth 100000 in
theorem c109 : chk [D85] D109 t109 = true := by decide +kernel

theorem g109 : Good D109 := fun a ha => chk_sound a [D85] (refs_cons g85 refs_nil) t109 D109 c109 (by decide) ha

def D111 : List ℕ := [F, F, F, F, F, F, 10737418325, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 36551917570, F, 16822261163, F, 49034515880]

set_option maxRecDepth 100000 in
def t111 : Nd :=
  (.n 6 8589934592 (.l 25769803861 38654662058) .r)

set_option maxRecDepth 100000 in
theorem c111 : chk [D92] D111 t111 = true := by decide +kernel

theorem g111 : Good D111 := fun a ha => chk_sound a [D92] (refs_cons g92 refs_nil) t111 D111 c111 (by decide) ha

def D112 : List ℕ := [F, 45812810674, F, 22906535949, F, F, 10737418333, F, F, F, F, F, F, F, F, 2147516584, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t112 : Nd :=
  (.n 15 2147483648 (.l 22906535949 45812853682) (.n 6 10737418240 (.l 51539214423 54696) (.n 1 16 (.l 43693
 45813028178) (.l 93 45813028770))))

set_option maxRecDepth 100000 in
theorem c112 : chk [] D112 t112 = true := by decide +kernel

theorem g112 : Good D112 := fun a ha => chk_sound a [] refs_nil t112 D112 c112 (by decide) ha

def D110 : List ℕ := [F, 45812984818, F, 2795592, F, 131104, 11453071481, F, F, 45812974442, F, F, F, 45818522922, F, 11453104170, F, 68718559275, 68717838379, 68715981355, 68712661035, 68705495595, 68692738095, 68663552555, 68617240623, 68495780395, 68294279215, 67824691755, 67019210799, 65140337195, 61918937135, 54402919083, 41517842495, 11453246123, 34358428970, 45812984744]

set_option maxRecDepth 100000 in
def t110 : Nd :=
  (.n 13 4194304 (.l 22906481365 45812995370) (.n 13 1048576 (.l 22906481365 45812995370) (.n 13 262144 (.l
 22906481365 45812995370) (.n 13 65536 (.l 22906481365 45812995370) (.n 9 32768 (.l 22906503893 45812952362)
 (.n 31 128 (.l 65140337195 3579139456) (.n 33 128 (.l 54402918955 14316557696) (.n 35 128 (.l 11453245995
 57266230736) (.n 19 2048 (.l 68718559275 875776) (.n 19 8192 (.l 68718559275 881920) (.n 19 512 (.l
 68718559275 874368) (.n 19 32768 (.l 68718559275 906496) (.n 21 512 (.l 68715937835 3495808) (.n 21 8192 (.l
 68715937835 3519744) (.n 21 32768 (.l 68715937835 3527936) (.n 21 2048 (.l 68715937835 3497216) (.n 23 43520
 (.l 68705452075 14024576) (.n 25 43520 (.l 68663509035 55967616) (.n 27 43520 (.l 68495736875 223739776) (.n
 29 43520 (.l 67824648235 894828416) (.n 31 43520 (.l 65140293675 3579182976) (.n 33 43520 (.l 54402875435
 14316601216) (.n 35 43520 (.l 11453202475 57266274176) (.n 9 2 (.l 22905094871 45813290280) (.n 1 2048 (.l
 22906513411 45812941672) (.n 1 8192 (.l 22906517507 45812941672) (.n 1 32768 (.l 22906513411 45812941672) (.n
 15 2 (.l 43735 68719433000) (.n 6 32 (.n 3 131072 (.l 22906404981 45813028106) (.n 15 524288 (.l 22906601525
 45812874570) (.n 3 2664448 (.l 22906404981 45813071114) (.n 15 32 (.l 43701 57266230602) (.l 22906535989
 45812329290))))) (.n 32 32 (.l 28633114715 5726623136) (.n 34 32 (.l 45812809823 22906582432) (.n 30 32 (.l
 32928082011 1431655840) (.n 28 32 (.l 34001823835 357914016) (.n 26 32 (.l 34270259291 89478560) (.n 24 32 (.l
 34337368155 22369696) (.n 22 32 (.l 34354145371 5592480) (.n 20 32 (.l 34358339675 1398176) (.n 17 32 (.l
 34337521755 178080) (.n 18 32 (.l 34359388251 349600) (.n 15 32 (.l 34337194075 54688) (.n 3 2654208 (.l
 22906617909 45812856074) (.n 3 64 (.l 22906535989 45812853578) (.n 3 2048 (.l 22906601525 45812854026) (.n 3
 8192 (.l 22906535989 45812872458) (.n 19 32 (.l 68718559243 873824) (.n 21 32 (.l 68715937803 3495264) (.n 23
 32 (.l 68705452043 13981024) (.n 25 32 (.l 68663509003 55924064) (.n 27 32 (.l 68495736843 223696224) (.n 29
 32 (.l 67824648203 894784864) (.n 31 32 (.l 65140293643 3579139424) (.n 33 32 (.l 54402875403 14316557664) (.n
 35 32 (.l 11453246091 57266230624) (.n 6 2097152 (.n 15 8 (.l 22907846741 45810242986) (.n 33 131072 (.l
 11453245525 57266231210) (.n 35 131072 (.l 11453115071 57266361664) (.n 1 131072 (.l 22906535939 45812864856)
 (.l 22906535949 45812866034))))) (.n 15 524288 (.n 19 17179869184 (.l 22905662165 45813814538) (.n 19
 4294967296 (.l 22905662165 45813814538) (.n 19 1073741824 (.l 22905662165 45813814538) (.n 19 268435456 (.l
 22905662165 45813814538) (.n 19 67108864 (.l 22905662165 45813814538) (.n 19 16777216 (.l 22905662165
 45813814538) (.n 19 4194304 (.l 22905662165 45813814538) (.n 21 22817538049 (.l 22903565013 45815911690) (.n
 21 67108864 (.l 22903565013 45815911690) (.n 21 16777216 (.l 22903565013 45815911690) (.n 6 8388608 (.l
 22909288533 45804608938) (.n 19 8388608 (.l 22909856469 45805425930) (.n 23 2621441 (.l 22895176405
 45824300298) (.n 23 17179869184 (.l 22895176405 45824300298) (.n 23 4294967296 (.l 22895176405 45824300298)
 (.n 23 1073741824 (.l 22895176405 45824300298) (.n 23 268435456 (.l 22895176405 45824300298) (.n 23 67108864
 (.l 22895176405 45824300298) (.n 6 33554432 (.l 22917677141 45779443114) (.n 19 33554432 (.l 22918245077
 45780260106) (.n 21 33554432 (.l 22920342229 45782357258) (.n 25 11010049 (.l 22861621973 45857854730) (.n 25
 17179869184 (.l 22861621973 45857854730) (.n 25 4294967296 (.l 22861621973 45857854730) (.n 25 1073741824 (.l
 22861621973 45857854730) (.n 25 268435456 (.l 22861621973 45857854730) (.n 6 134217728 (.l 22951231573
 45678779818) (.n 19 134217728 (.l 22951799509 45690082570) (.n 23 134217728 (.l 22962285269 45690082570) (.n
 27 44564481 (.l 22727404245 45992072458) (.n 27 17179869184 (.l 22727404245 45992072458) (.n 27 4294967296 (.l
 22727404245 45992072458) (.n 27 1073741824 (.l 22727404245 45992072458) (.n 34 8388608 (.l 45634726571
 22914880768) (.n 34 33554432 (.l 45645212331 22940046592) (.n 34 134217728 (.l 45634726571 23074264320) (.n 32
 2097152 (.l 45634726571 5904880896) (.n 32 34359738378 (.l 28632984277 40086492426) (.n 34 8 (.l 45812853461
 22906623242) (.n 31 17895522305 (.l 20043049685 48676427018) (.n 29 178782208 (.l 22906535947 715696896) (.n
 30 536870912 (.l 45276113579 1968526592) (.n 29 1 (.l 22190533333 46528943370) (.n 29 21474836480 (.l
 22190533333 46528943370) (.n 6 8589934592 (.l 25769803861 38654662058) (.n 6 536870912 (.l 23085449301
 45365548458) (.n 6 2147483648 (.l 23622320213 44023371178) (.n 25 8589934592 (.l 25814411989 38610097450) (.n
 25 2147483648 (.l 23666928341 43978806570) (.n 25 536870912 (.l 23130057429 45320983850) (.n 27 8589934592 (.l
 25948629717 38475879722) (.n 27 2147483648 (.l 23801146069 43844588842) (.n 33 2863136769 (.l 11453115093
 57266361610) (.n 25 34359738368 (.l 34404346549 14316688650) (.n 27 34359738368 (.l 34538564277 14316688650)
 (.n 31 34359738368 (.l 37222918837 14316688650) (.n 1 45812810048 (.l 22906535989 45812864322) (.n 1 128 (.l
 22906535981 45812864386) (.n 1 16 (.l 22906535981 45812864338) (.n 6 8 (.l 93 45813028770) (.n 1 512 (.l
 22906535989 45812864898) (.n 1 32 (.l 22906535949 45812853602) (.n 20 8 (.l 22907890307 1398104) (.n 17 10 (.l
 62992678997 218538) (.n 25 131072 (.l 22861752405 45857723818) (.n 31 8 (.l 20043006045 48676427010) (.n 17
 536870912 (.l 22906667093 45634246058) (.n 17 2147483648 (.l 22906667093 45097375146) (.n 17 8589934592 (.l
 22906667093 42949891498) (.n 17 17179869184 (.l 7161512021 51539826090) (.n 17 8388608 (.l 22908043349
 45810363306) (.n 17 33554432 (.l 22906667093 45802018218) (.n 17 134217728 (.l 22906667093 45768463786) (.n 17
 2097152 (.l 22906929237 45812503978) (.n 18 2097152 (.l 22906667093 45812766122) (.n 18 34359738368 (.l
 34357117013 34360219050) (.n 20 2 (.l 28633115221 34361136554) (.n 20 45801799680 (.l 22907890261 45803197866)
 (.n 20 8388608 (.l 22907890261 45811586474) (.n 17 4194304 (.l 22902472789 45814601130) (.n 18 4194304 (.l
 22902472789 45814863274) (.n 20 17179869184 (.l 7158278741 51541005738) (.n 20 524288 (.l 34351808523 1627392)
 (.n 22 10 (.l 62992853589 5592490) (.n 22 2621440 (.l 68712311469 7165184) (.n 22 33554432 (.l 22912084565
 45807392170) (.n 17 16777216 (.l 68658135125 50550186) (.n 26 11274289162 (.l 22995970645 45723506090) (.n 26
 34359738368 (.l 28633115221 34449216938) (.n 26 17179869184 (.l 7158278741 51629086122) (.n 26 41943040 (.l
 62950910639 131421440) (.n 28 2 (.l 62992853589 357914026) (.n 28 2147483648 (.l 23264406101 45455070634) (.n
 26 1073741824 (.l 64871727197 3310791426) (.n 28 8 (.l 62992853589 357914026) (.n 28 34359738368 (.l
 28633115221 34717652394) (.n 28 8589934592 (.l 23264406101 43307586986) (.n 30 8 (.l 62992853589 1431655850)
 (.n 30 2 (.l 62992853589 1431655850) (.n 30 34359738368 (.l 28633115221 35791394218) (.n 30 17179869184 (.l
 7158278741 52971263402) (.n 30 8589934592 (.l 24338147925 44381328810) (.n 26 4294967296 (.l 18701003349
 47334118826) (.n 28 4294967296 (.l 1789569621 56192488874) (.n 17 1073741824 (.l 17628135509 48318600618) (.n
 17 4294967296 (.l 1790443605 55834793386) (.n 17 268435456 (.l 21586509909 46439552426) (.n 20 16777216 (.l
 68659358293 60118442) (.n 20 268435456 (.l 90876501 57178150314) (.n 20 1073741824 (.l 90701909 56909802410)
 (.n 20 4294967296 (.l 90701909 55836060586) (.n 24 2621440 (.l 63058389677 23942400) (.n 24 8388608 (.l
 62984465071 30758144) (.n 24 8 (.l 62992853589 22369706) (.n 24 2 (.l 62992853589 22369706) (.n 24 134217728
 (.l 22928861781 45790614954) (.n 17 67108864 (.l 68473847893 201545130) (.n 20 67108864 (.l 68474634325
 202855850) (.n 34 2 (.l 45812984405 22906492330) (.l 34360961707
 34182354176))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
 (.n 6 524288 (.l 22907125845 45812329386) (.n 34 2097152 (.l 45810188415 22908066560) (.n 34 524288 (.l
 45812329151 22906885440) (.n 15 2097152 (.n 35 11453071360 (.l 22906535947 45812853504) (.n 1 45812286208 (.l
 22906535949 45812329218) (.n 1 64 (.l 22906535989 45812856130) (.n 1 16 (.l 22906535981 45812856146) (.n 6 8
 (.l 22900899933 45817179042) .r))))) (.n 15 8388608 (.n 1 45810188608 (.l 22906535989 45810232130) (.n 1
 2097152 (.l 22906601525 45812329218) (.n 1 640 (.l 22906535989 45810232258) (.n 1 524288 (.l 22906535989
 45812853506) (.n 1 32 (.l 22906535949 45810242914) (.n 1 16 (.l 22906798125 45812340050) (.n 6 8 (.l 125
 57635460354) (.n 24 8388608 (.l 68692934671 25210112) (.n 26 41943040 (.l 68609048591 109096192) (.n 28
 176160768 (.l 68273504271 444640512) (.n 30 713031680 (.l 66931326991 1786817792) (.n 32 2860515328 (.l
 61562617871 7155526912) .r)))))))))))) (.n 6 8388608 (.l 22912368725 45801843626) (.n 15 33554432 (.n 35
 11453071360 (.l 22906535947 45812853504) (.n 33 2863136769 (.l 11453115093 57266361610) (.n 33 2 (.l
 11442105047 57276847400) (.n 25 21474836481 (.l 22850611925 45859165450) (.n 25 34359738368 (.l 34393336535
 17145746728) (.n 25 2 (.l 34393336535 14317999400) (.n 25 1073741824 (.l 22850611925 45859165450) (.n 25
 268435456 (.l 22850611925 45859165450) (.n 1 134217728 (.l 11319028397 57400448258) (.n 1 11307843840 (.l
 22912041013 45801843458) (.n 1 80 (.l 11453246125 57266230610) (.n 6 8 (.l 93 45812984738) (.n 1 8388608 (.l
 22906535989 45812339970) .r))))))))))))) (.n 6 33554432 (.l 22929014869 45768299946) (.n 15 134217728 (.n 35
 11453071360 (.l 22906535947 45812853504) (.n 29 134217729 (.l 22145968853 46530254090) (.n 29 17179869184 (.l
 22145968853 46530254090) (.n 29 4294967296 (.l 22145968853 46530254090) (.n 31 715653121 (.l 2863180501
 57266361610) (.n 27 22548578305 (.l 22682839765 45993383178) (.n 6 536870912 (.l 23085449301 45343266218) (.n
 6 2147483648 (.l 24696062037 43866871210) (.n 1 45768246016 (.l 22906535989 45768289026) (.n 27 41943042 (.l
 176204503 68542747944) (.n 27 2097152 (.l 22726879925 45992596810) (.n 27 524288 (.l 17358695093 48676427082)
 (.n 27 2147483648 (.l 23756581589 43888891178) (.n 33 2852126720 (.l 11452590805 57266623754) (.n 31
 17179869184 (.l 19998485173 48676427082) (.n 1 44564720 (.l 22906535949 45812864498) (.n 6 8 (.l 22906491997
 45812984738) (.n 6 8589934592 (.l 25769803861 38654137770) (.n 27 8589934592 (.l 25904021589 38486365610) (.n
 27 8 (.l 176160861 57267628962) (.n 27 131072 (.l 178956373 57266231210) (.n 33 1 (.l 11442061397 57267628970)
 (.l 34493956181 14361253290))))))))))))))))))))))) (.n 6 134217728 (.l 22996123733 45634071466) (.n 15
 536870912 (.n 29 1 (.l 22011751125 46618334474) (.n 29 134217728 (.l 68047208459 671132416) (.n 29 33554432
 (.l 68013654027 704686848) (.n 29 8388608 (.l 68005265419 713075456) (.n 29 2621440 (.l 22906535947 715696896)
 (.n 29 17179869184 (.l 22011751125 46618334474) (.n 29 4294967296 (.l 22011751125 46618334474) (.n 6
 2147483648 (.l 25053954133 43665513898) (.n 33 2684354560 (.l 57444007947 11274332928) (.n 1 45812810624 (.l
 22906601485 45812853730) (.n 1 80 (.l 22906535949 45634071410) (.n 1 32 (.l 22906535949 45634071394) (.n 31
 536870912 (.l 22906535997 2684398336) (.n 31 134217728 (.l 22906535989 2818616064) (.n 31 8 (.l 2684398269
 57358898434) (.n 31 524288 (.l 22906535989 2863180544) (.n 29 8 (.l 536914621 57358898434) (.n 33 134217728
 (.l 11450450013 57267628962) (.n 33 33554432 (.l 11450450013 57267628962) (.n 35 11274289152 (.l 22995927043
 45634082136) (.n 6 8 (.l 125 57266361602) (.n 29 2 (.l 536914647 68114404616) (.n 31 1 (.l 19864267477
 48676427010) (.n 31 17179869184 (.l 19864267477 48676427010) (.n 6 8589934592 .r (.n 29 8589934592 (.l
 26306674773 37983049130) (.n 29 131072 (.l 715827285 57266231210) .r))))))))))))))))))))))))))) (.n 6
 536870912 (.l 23264559189 45097211306) (.n 15 8589934592 (.n 6 2147483648 (.l 24338432085 42949727658) (.n 33
 2147483648 (.l 57980878859 10737462016) (.n 33 536870912 (.l 57444007947 11274332928) (.n 33 134217728 (.l
 57309790219 11408550656) (.n 33 33554432 (.l 57276235787 11442105088) (.n 33 10485760 (.l 22906535947
 11452590848) (.n 33 524288 (.l 22906535947 11453115136) (.n 1 42949673216 (.l 22906601485 42949716834) (.n 1
 576 (.l 24338366517 42949716802) (.n 1 2147483648 (.l 22906535989 45097200386) (.n 1 128 (.l 22906535997
 42949716866) (.n 1 715653120 (.l 22906535949 45812853506) (.n 1 32 (.l 22906535949 42949716834) (.n 33 8 (.l
 11453115053 57266361682) (.n 1 16 (.l 22906535981 42949716818) (.n 6 8 (.l 22906491997 45812984738) (.n 33
 131072 (.l 11453202517 57266230698) (.n 35 8589934592 (.l 22906601485 45097211136) (.l 8589934679
 58698192296))))))))))))))))))) (.n 1 35074998592 (.n 15 8 (.l 43693 46886769986) (.n 31 671088640 (.l
 65899724811 2818616064) (.n 1 35064381696 .r (.n 35 10737418240 (.l 23264362509 45097211136) (.n 1 10485824
 (.l 22906535989 45812329410) (.n 6 8 (.l 125 57266361602) (.n 31 17179869193 (.l 19327396525 49034253570)
 .r))))))) .r)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c110 : chk [D109, D22, D85, D111, D101, D112] D110 t110 = true := by decide +kernel

theorem g110 : Good D110 := fun a ha => chk_sound a [D109, D22, D85, D111, D101, D112] (refs_cons g109 (refs_cons g22 (refs_cons g85 (refs_cons g111 (refs_cons g101 (refs_cons g112 refs_nil)))))) t110 D110 c110 (by decide) ha

def D113 : List ℕ := [F, 45768245618, F, 22907889736, F, 22906473760, 125, F, F, 2863309449, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 22906209578, F]

set_option maxRecDepth 100000 in
def t113 : Nd :=
  (.n 34 32 (.l 45812982491 22906494240) (.n 9 2684354560 (.l 45634028213 23085182282) (.n 3 64 (.l 45812984501
 22906492234) (.n 6 32 (.l 117 57269026698) (.n 9 134217728 (.l 22907889677 45768246130) (.n 9 33554432 (.l
 22907889677 45801800562) (.n 9 8388608 (.l 22907889677 45810189170) (.n 9 2097152 (.l 45812286165 22906514730)
 (.n 9 688128 (.l 45812974293 22906498346) (.n 9 8192 (.l 45812982485 22906494250) .r))))))))))

set_option maxRecDepth 100000 in
theorem c113 : chk [D23] D113 t113 = true := by decide +kernel

theorem g113 : Good D113 := fun a ha => chk_sound a [D23] (refs_cons g23 refs_nil) t113 D113 c113 (by decide) ha

def D106 : List ℕ := [F, 45812984818, F, 2795592, F, 2147658272, 11453071465, 11453245579, F, 45812982282, F, 68719462443, F, 68719419691, F, 68719247403, F, 68718559274, 68717838379, 68715981355, 68712661035, 68705495595, 68692738095, 68663552555, 68617240623, 68495780395, 68294279215, 67824691755, 67019210799, 65140337195, 61918937135, 54402919083, 41517842475, 11453246123, 28632940842, 45812984744]

set_option maxRecDepth 100000 in
def t106 : Nd :=
  (.n 5 32768 (.n 11 1 (.l 22906489557 45812987178) (.n 11 17179869184 (.l 22906489557 45812987178) (.n 13 1 (.l
 22906481365 45812995370) (.n 13 17179869184 (.l 22906481365 45812995370) (.n 11 4294967296 (.l 22906489557
 45812987178) (.n 13 4294967296 (.l 22906481365 45812995370) (.n 11 34359738368 (.l 34359741141 28633117994)
 (.n 11 1342177280 (.l 22906489557 45812987178) (.n 13 1073741824 (.l 22906481365 45812995370) (.n 13 268435456
 (.l 22906481365 45812995370) (.n 13 67108864 (.l 22906481365 45812995370) (.n 13 16777216 (.l 22906481365
 45812995370) (.n 13 4194304 (.l 22906481365 45812995370) (.n 13 1048576 (.l 22906481365 45812995370) (.n 13
 262144 (.l 22906481365 45812995370) (.n 13 65536 (.l 22906481365 45812995370) (.n 31 128 (.l 65140337195
 3579139456) (.n 11 83886080 (.l 22906489557 45812987178) (.n 11 4194304 (.l 22906489557 45812987178) (.n 11
 1376256 (.l 22906489557 45812987178) (.n 11 16384 (.l 22906489557 45812987178) (.n 9 8192 (.l 22906495701
 45812976938) (.n 19 8192 (.l 68718592043 881920) (.n 19 512 (.l 68718592043 874368) (.n 19 2048 (.l
 68718592043 875776) (.n 33 128 (.l 54402918955 14316557696) (.n 35 128 (.l 11453245995 57266230736) (.n 21
 8192 (.l 68715970603 3503360) (.n 21 512 (.l 68715970603 3495808) (.n 21 2048 (.l 68715970603 3497216) (.n 23
 8192 (.l 68705484843 13989120) (.n 23 512 (.l 68705484843 13981568) (.n 23 2048 (.l 68705484843 13982976) (.n
 25 8192 (.l 68663541803 55932160) (.n 25 512 (.l 68663541803 55924608) (.n 27 512 (.l 68495779883 223696768)
 (.n 29 512 (.l 67824691243 894785408) (.n 25 2048 (.l 68663541803 55926016) (.n 27 8192 (.l 68495769643
 223704320) (.n 27 2048 (.l 68495769643 223698176) (.n 29 8192 (.l 67824681003 894792960) (.n 29 2048 (.l
 67824681003 894786816) (.n 31 8192 (.l 65140326443 3579147520) (.n 31 512 (.l 65140326443 3579139968) (.n 33
 512 (.l 54402918443 14316558208) (.n 35 512 (.l 11453245483 57266231168) (.n 9 2 (.l 22906471127 45813005608)
 (.n 31 2048 (.l 65140326443 3579141376) (.n 33 8192 (.l 54402908203 14316567808) (.n 35 8192 (.l 11453237931
 57266238720) (.n 33 2048 (.l 54402916395 14316559616) (.n 35 2048 (.l 11453243435 57266232576) (.n 1 10240 (.l
 22906497027 45812974440) (.n 13 2 (.l 10967 45812995368) (.n 3 2752512 .r (.n 3 64 .r (.n 6 32 (.l 22906490997
 45812985098) (.n 13 32 (.l 34359722077 14240) (.n 3 10240 (.l 22906519605 45812956426) (.n 17 32 (.l
 34359476315 219040) (.n 19 32 (.l 68718602251 873824) (.n 21 32 (.l 68715980811 3495264) (.n 23 32 (.l
 68705495051 13981024) (.n 25 32 (.l 68663552011 55924064) (.n 27 32 (.l 68495779851 223696224) (.n 29 32 (.l
 67824691211 894784864) (.n 31 32 (.l 65140336651 3579139424) (.n 33 32 (.l 54402908171 14316558176) (.n 35 32
 (.l 11453246043 57266230688) (.n 1 45812941568 (.n 6 8 (.l 22906491997 45812984738) (.n 13 8 (.l 34359590997
 34359749546) (.l 22906519565 45812951810))) (.n 13 131072 (.n 29 178913281 (.l 22190631637 46528845066) (.n 27
 17224564737 (.l 22727502549 45991974154) (.n 17 17179869184 (.l 17180011221 48676328714) (.n 17 4294967296 (.l
 22906284757 45813191946) (.n 17 1073741824 (.l 22906284757 45813191946) (.n 19 131073 (.l 22905760469
 45813716234) (.n 1 64 .r (.n 1 128 .r (.n 1 32 (.l 22906503181 45812954466) (.n 33 2863267849 (.l 11453213357
 57266263378) (.n 17 268435456 (.l 22884264621 45813716306) (.n 1 16 .r (.n 21 655360 (.l 22903663277
 45815813378) (.n 23 2752512 (.l 22895274669 45824201986) (.n 25 11141120 (.l 22861720237 45857756418) (.n 6 8
 (.l 22905094237 45814033314) (.n 25 51539607553 (.l 51584314037 14316590346) (.n 17 67108864 (.l 22884264621
 45813716226) (.n 17 16777216 (.l 22901041837 45813716226) (.n 17 4194304 (.l 22905236141 45813716226) (.n 19
 22817013760 (.l 22817680045 45813716226) (.n 19 67108864 (.l 22884788909 45813716226) (.n 19 16777216 (.l
 22901566125 45813716226) (.n 19 4194304 (.l 22905760429 45813716226) (.n 6 2097152 (.l 22907191381
 45810887594) (.n 17 2097152 (.l 22908381877 45811094794) (.n 17 1048576 (.l 22906284717 45813191938) (.n 6
 524288 (.l 22906667093 45810406826) (.n 23 1 (.l 22559730349 45824201986) (.n 29 17179869184 (.l 22190631597
 46528845058) (.n 29 4294967296 (.l 22190631597 46528845058) (.n 21 1 (.l 2763437 57266263298) (.n 27
 4294967296 (.l 22727502509 45991974146) (.n 27 2147483648 (.l 23801244341 43844490506) (.n 27 1073741824 (.l
 22727502509 45991974146) (.n 35 11453202432 (.l 22906519563 45812951808) (.n 25 5637144576 (.l 22861720237
 45857756418) (.n 6 536870912 (.l 24427626581 43173391786) (.n 6 2147483648 (.l 23622320213 43173402026) (.n 6
 134217728 (.l 22951231573 45689984426) (.n 21 22900899840 (.l 22903663277 45815813378) (.n 6 8388608 (.l
 22913482837 45804792746) (.n 35 8 .r (.n 23 17179869184 (.l 17191021229 45857756418) (.n 23 4294967296 (.l
 21485988525 45857756418) (.n 23 1073741824 (.l 22559730349 45857756418) (.n 23 268435456 (.l 22828165805
 45857756418) (.n 23 67108864 (.l 22895274669 45824201986) (.n 6 33554432 (.l 22917677141 45782259114) (.n 31 3
 (.l 2863278763 57266263296) (.n 31 17179869184 (.l 20043147949 48676328706) (.l 30064771157
 37223126442)))))))))))))))))))))))))))))))))))))))))))))))))))) (.n 1 128 (.n 27 44728321 (.l 178956301
 45991942114) .r) (.n 1 32800 (.n 33 2863267849 (.l 11453202525 57266252706) (.n 6 8 (.l 93 45812984738) (.n 13
 8 (.l 34359558229 34359752106) (.n 33 32768 (.l 11453245525 57266231210) (.n 1 32 (.l 22906568717 45812823394)
 (.n 35 11453071368 (.l 22906503171 45812820824) (.l 11453071451 57266318080)))))))
 .r))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.n 5 8192 (.n 11 1 (.l
 22906489557 45812987178) (.n 11 17179869184 (.l 22906489557 45812987178) (.n 11 4294967296 (.l 22906489557
 45812987178) (.n 11 34359738368 (.l 34359741141 28633117994) (.n 11 1409286144 (.l 22906489557 45812987178)
 (.n 11 16777216 (.l 22906489557 45812987178) (.n 11 4194304 (.l 22906489557 45812987178) (.n 11 1048576 (.l
 22906489557 45812987178) (.n 11 262144 (.l 22906489557 45812987178) (.n 11 65536 (.l 22906489557 45812987178)
 (.n 11 16384 (.l 22906489557 45812987178) (.n 19 2560 (.l 68718600235 876416) (.n 21 2560 (.l 68715978795
 3497856) (.n 23 2560 (.l 68705493035 13983616) (.n 25 2560 (.l 68663549995 55926656) (.n 27 2560 (.l
 68495777835 223698816) (.n 29 2560 (.l 67824689195 894787456) (.n 31 2688 (.l 65140334635 3579142016) (.n 33
 2560 (.l 54402916395 14316560256) (.n 33 128 (.l 54402916395 14316558208) (.n 35 2688 (.l 11453243435
 57266233296) (.n 9 2 (.l 727 45812987176) (.n 1 2048 (.l 22906492931 45812982632) (.n 11 2 (.l 2775
 45812987176) (.n 3 2048 (.n 6 32 (.l 117 57266232586) (.n 11 8 (.l 22906488845 45812987890) (.n 11 131072 (.l
 22906499125 45812976906) (.n 11 32768 (.l 22906499125 45812976906) (.n 11 2097152 (.l 22906499125 45812813066)
 (.n 11 8388608 (.l 22906499125 45810191626) (.n 11 33554432 (.l 22906499125 45801803018) (.n 11 134217728 (.l
 22906499125 45768248586) (.n 11 524288 (.l 22906499125 45812813066) (.n 11 536870912 (.l 22906499125
 45634030858) (.n 11 2147483648 (.l 22906499125 45097159946) (.n 11 8589934592 (.l 22906495029 42949676298) (.l
 28633157725 2976))))))))))))) (.n 11 32 (.l 22906489525 45812987210) (.n 3 2785280 (.l 22906495029
 45812976394) (.n 3 64 (.l 22906499125 45812976458) (.n 6 32 (.l 22906486901 45812987146) (.n 34 32 (.l
 45812983903 22906492832) (.n 17 32 (.l 34359476315 219040) (.n 19 32 (.l 68718600203 873824) (.n 21 32 (.l
 68715978763 3495264) (.n 23 32 (.l 68705493003 13981024) (.n 25 32 (.l 68663549963 55924064) (.n 27 32 (.l
 68495777803 223696224) (.n 29 32 (.l 67824689163 894784864) (.n 31 32 (.l 65140334603 3579139424) (.n 1
 45812982096 (.n 11 8 (.l 2733 45812987218) (.n 1 45812973888 (.l 22906499085 45812976482) (.n 1 16 (.l
 22906494989 45812976466) (.n 6 8 (.l 22906142813 45813263266) (.n 33 2863308801 (.l 11453243477 57266230698)
 (.n 34 8 (.l 45812984451 22906492248) (.n 34 2 (.l 45812809813 22906492330) (.n 32 1 (.l 40086364213
 28633107200) (.n 6 8589934592 (.l 25769803861 42949662122) (.n 31 715825153 (.l 2863308885 57266230698) (.n 31
 17179869184 (.l 20043006037 48676296106) (.n 31 34359738368 (.l 54402744405 14316557738) (.n 31 8 (.l
 2863136861 57266318242) (.n 35 11453235200 (.l 22906499125 45812976384) (.l 2863300695
 65856173480))))))))))))))) (.n 6 8 (.l 93 57266231202) (.n 11 32768 (.l 22906494989 45812976546) (.n 27
 22593314825 (.l 22727532557 45991942050) (.n 19 22905266185 (.l 22905792525 45813684130) (.n 11 131072 (.l
 22906494989 45812944802) (.n 21 22901596169 (.l 22903695373 45815781282) (.n 25 22828195849 (.l 22861752333
 45857724322) (.n 34 536870912 (.l 45276113663 23443363072) (.n 34 8388608 (.l 45804595927 22914880768) (.n 34
 2097152 (.l 45810887343 22908589312) (.n 34 134217728 (.l 45678766767 23040709888) (.n 34 8 (.l 45812983893
 22906492330) (.n 34 2 (.l 45812983893 22906492330) (.n 11 8 (.l 34359741183 33678161152) (.l 22906499085
 45812812722)))))))))))))))))))))))))))))))))))))))))))))))))))))) (.n 7 2 (.n 34 9137815552 (.l 175
 34359738192) (.n 6 8589934592 (.l 42949673045 25769457578) (.n 34 33554432 (.l 45768245483 22940046592) (.n 34
 134217728 (.l 45634027755 23040709888) (.n 34 2147483648 (.l 42949673195 25053975808) (.n 35 8 (.l 215
 45812985640) (.n 6 2863136768 (.l 45812984405 22906492330) (.n 6 8 (.l 22906490971 45812985760) (.n 3 2795520
 (.l 117 57269026058) (.n 5 2048 (.l 22906492981 45812982602) (.n 34 32 (.l 215 25054107432) (.l 45812984501
 22906492234)))))))))))) (.n 5 131072 (.n 11 1 (.l 22906489557 45812987178) (.n 11 17179869184 (.l 22906489557
 45812987178) (.n 15 17179869185 (.l 22906448597 45813028138) (.n 13 17179869185 (.l 22906481365 45812995370)
 (.n 11 4294967296 (.l 22906489557 45812987178) (.n 15 34359738368 (.l 34359782101 28633158954) (.n 15
 4294967296 (.l 22906448597 45813028138) (.n 13 4294967296 (.l 22906481365 45812995370) (.n 15 1073741824 (.l
 22906448597 45813028138) (.n 15 357826560 (.l 22906448597 45813028138) (.n 11 1073741824 (.l 22906489557
 45812987178) (.n 11 268435456 (.l 22906489557 45812987178) (.n 11 67108864 (.l 22906489557 45812987178) (.n 11
 16777216 (.l 22906489557 45812987178) (.n 11 4194304 (.l 22906489557 45812987178) (.n 11 1048576 (.l
 22906489557 45812987178) (.n 11 262144 (.l 22906489557 45812987178) (.n 11 65536 (.l 22906489557 45812987178)
 (.n 11 16384 (.l 22906489557 45812987178) (.n 9 8192 (.l 22906495701 45812976938) (.n 13 1342177280 (.l
 22906481365 45812995370) (.n 13 67108864 (.l 22906481365 45812995370) (.n 13 16777216 (.l 22906481365
 45812995370) .r))))))))))))))))))))))) (.n 7 8 (.n 1 536871680 (.l 22906492077 45812984658) (.n 33 715827712
 (.l 22906492079 11453246288) (.n 35 9305762304 (.l 22906492079 45812984656) (.n 1 10916372480 (.l 22548578541
 46081421058) (.n 1 2048 (.l 173 62997244674) (.n 1 32 (.l 17179869405 50108021538) .r)))))) (.n 6 40 (.n 34
 9126805504 (.l 107 28633116416) (.n 7 8589934592 (.l 42949673173 24338149162) (.n 29 512 (.l 56908316779
 1073741696) (.n 19 2048 (.l 57265881195 1047808) (.n 19 512 (.l 57265881195 1048448) (.n 19 8192 (.l
 57265881195 1045760) (.n 27 526336 (.l 57176752235 268434688) (.n 27 512 (.l 57176752235 268435328) (.n 27
 8192 (.l 57176752235 268434688) (.n 27 32768 (.l 57176752235 268434688) (.n 27 131072 (.l 57176752235
 268434688) (.n 25 526336 (.l 57243861099 67108096) (.n 25 512 (.l 57243861099 67108736) (.n 25 8192 (.l
 57243861099 67108096) (.n 25 32768 (.l 57243861099 67108096) (.n 25 131072 (.l 57243861099 67108096) (.n 23
 526336 (.l 57260638315 16776448) (.n 23 512 (.l 57260638315 16777088) (.n 23 8192 (.l 57260638315 16776448)
 (.n 23 32768 (.l 57260638315 16776448) (.n 23 131072 (.l 57260638315 16776448) (.n 23 2097152 (.l 57260638315
 16776448) (.n 27 2097152 (.l 57176752235 268434688) (.n 21 526336 (.l 57264832619 4193536) (.n 21 512 (.l
 57264832619 4194176) (.n 21 8192 (.l 57264832619 4193536) (.n 1 11451105536 (.l 22905094253 45814033282) (.n 1
 2132480 (.l 22900899949 45817245442) (.n 34 2097152 (.l 45810188395 22908589312) (.n 34 524288 (.l 45812285547
 22907016448) (.n 34 176160768 (.l 107 22998766848) (.n 1 8192 (.l 109 57266601218) (.n 35 512 (.l 127
 57266231040) (.n 1 128 (.l 17179869293 45812984706) (.n 35 128 (.l 22906492031 45812984704) (.n 34 2147483648
 (.l 42949673071 25053975808) (.n 5 512 (.l 45812984021 22906492714) (.n 9 2 (.l 727 45812985128) (.n 9
 34359738368 (.l 42949673685 24338148650) (.n 9 8589934592 (.l 42949673685 24338197802) (.n 1 64 (.n 9 8 (.l
 685 45813028162) (.n 3 2048 (.l 22906492941 45812982594) (.n 5 2048 .r (.n 29 2 (.l 23622320181 35433477450)
 (.n 31 2 (.l 65140337341 3579139394) (.n 29 34359738368 (.l 23622320181 44023412042) .r)))))) (.n 5 2147483648
 (.n 7 2048 (.l 22906494165 45812982570) (.n 11 22900899841 (.l 22900902613 45812987178) (.n 11 4194304 (.l
 22905096917 45813183786) (.n 11 1048576 (.l 22906145493 45813183786) (.n 11 262144 (.l 22906407637
 45812987178) (.n 11 65536 (.l 22906473173 45812987178) (.n 11 16384 (.l 22906489557 45812987178) (.n 7 8192
 (.l 22906495189 45812976938) (.n 13 1 (.l 10965 62992897322) (.n 13 17179869184 (.l 17179880149 45813781802)
 (.n 13 4294967296 (.l 21474847445 45813781802) (.n 13 1073741824 (.l 22900910805 45813781802) (.n 13 268435456
 (.l 22900910805 45813781802) (.n 13 67108864 (.l 22900910805 45813781802) (.n 13 16777216 (.l 22900910805
 45813781802) (.n 13 4194304 (.l 22905105109 45813781802) (.n 13 1048576 (.l 22906153685 45812995370) (.n 13
 262144 (.l 22906415829 45812995370) (.n 13 65536 (.l 22906481365 45812995370) (.n 7 32768 (.l 22906503381
 45812954410) (.n 15 22884122625 (.l 22900943573 45816173866) (.n 15 16777216 (.l 22900943573 45816173866) (.n
 15 4194304 (.l 22905137877 45813028138) (.n 15 1048576 (.l 22906186453 45813028138) (.n 15 262144 (.l
 22906448597 45813028138) (.n 7 131072 (.l 22906536149 45812864298) (.n 17 17179869184 (.l 17180043989
 45825742122) (.n 17 4294967296 (.l 21475011285 45825742122) (.n 17 1073741824 (.l 22548753109 45825742122) (.n
 17 268435456 (.l 22817188565 45825742122) (.n 17 67108864 (.l 22884297429 45825742122) (.n 17 16777216 (.l
 22905268949 45813159210) (.n 17 4194304 (.l 22905268949 45813159210) (.n 17 1048576 (.l 22906317525
 45813159210) (.n 7 524288 (.l 22906667221 45812471082) (.n 19 22884122625 (.l 22884821717 45815780650) (.n 19
 16777216 (.l 22901598933 45815780650) (.n 19 4194304 (.l 22905793237 45813683498) (.n 7 2097152 (.l
 22907191509 45810898218) (.n 21 1 (.l 2796245 45824169258) (.n 21 17179869184 (.l 17182665429 50823779626) (.n
 21 4294967296 (.l 22551374549 45824169258) (.n 21 1073741824 (.l 22551374549 45824169258) (.n 21 268435456 (.l
 22819810005 45815780650) (.n 21 67108864 (.l 22886918869 45815780650) (.n 21 16777216 (.l 22903696085
 45815780650) (.n 7 8388608 (.l 22909288661 45804606762) (.n 23 21474836481 (.l 21486021333 45824169258) (.n 23
 1073741824 (.l 22559763157 45824169258) (.n 23 268435456 (.l 22828198613 45824169258) (.n 23 67108864 (.l
 22895307477 45824169258) (.n 7 33554432 (.l 22917677269 45782226218) (.n 25 21474836481 (.l 21519575765
 45991941418) (.n 25 1073741824 (.l 22593317589 45857723690) (.n 25 268435456 (.l 22861753045 45857723690) (.n
 7 134217728 (.l 22951231701 45695718698) (.n 27 17179869193 (.l 17358826189 50823779634) (.n 27 4294967296 (.l
 22727535317 45991941418) (.n 27 1073741824 (.l 22727535317 45991941418) (.n 7 536870912 (.l 23085449429
 45278909738) (.n 29 17179869185 (.l 17895697109 46528812330) (.n 29 2 (.l 24696062005 35123101002) (.n 29
 42949672960 (.l 25052577845 43666898250) (.n 29 4294967296 (.l 22190664405 46528812330) (.n 29 8 (.l
 23622320309 35076963658) (.n 6 8 (.l 31138512987 717225376) (.n 3 64 (.l 715827893 46528812362) (.l 117
 46531607818))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
 .r)))))))))))))))))))))))))))))))))))))))))) .r))))))

set_option maxRecDepth 100000 in
theorem c106 : chk [D107, D29, D108, D109, D110, D104, D113, D21, D76] D106 t106 = true := by decide +kernel

theorem g106 : Good D106 := fun a ha => chk_sound a [D107, D29, D108, D109, D110, D104, D113, D21, D76] (refs_cons g107 (refs_cons g29 (refs_cons g108 (refs_cons g109 (refs_cons g110 (refs_cons g104 (refs_cons g113 (refs_cons g21 (refs_cons g76 refs_nil))))))))) t106 D106 c106 (by decide) ha

def D102 : List ℕ := [F, 45812984818, F, 2795592, F, 2317527584, 11453071465, 11453245579, F, 45812982282, F, 68719462443, F, 68719419691, F, 68719247403, F, 68718559275, 68717838379, 68715981355, 68712661035, 68705495723, 68692738095, 68663552683, 68617240623, 68495780523, 68294279215, 67824691883, 67019210799, 65140337323, 61918937131, 54402919083, 41517842475, 11453246123, 28632940842, 45812984744]

set_option maxRecDepth 100000 in
def t102 : Nd :=
  (.n 5 33554432 (.n 17 1 (.l 22906317525 45813159210) (.n 6 524288 .r (.n 23 45768245258 (.l 22934454325
 45780827466) (.n 6 2097152 .r (.n 6 8388608 .r (.n 23 22548578304 (.l 22895307477 45824169258) (.n 23
 268435456 (.l 22895307477 45824169258) (.n 23 67108864 (.l 22895307477 45824169258) (.n 6 11442061312 .r (.n 3
 64 (.l 11184821 57266230602) (.n 6 8 .r (.l 117 57267629322)))))))))))) (.n 5 134217728 (.n 25 22559763073 (.l
 22861753045 45857723690) (.n 21 524288 (.l 2796245 57400448298) (.n 21 2048 (.l 2796245 57400448298) (.n 21
 8192 (.l 2796245 57400448298) (.n 21 32768 (.l 2796245 57400448298) (.n 21 131072 (.l 2796245 57400448298) (.n
 25 8 (.l 62948114485 44760394) (.n 25 2 (.l 62948114485 44760394) (.n 21 22884122625 (.l 22886918869
 45815780650) (.n 21 16777216 (.l 22903696085 45815780650) (.n 6 8388608 (.l 22909288533 45805295530) (.n 17
 22817013761 (.l 22817188565 45859820842) (.n 6 524288 .r (.n 6 2097152 .r (.n 6 2147483648 .r (.n 25 268435456
 (.l 22861753045 45857723690) (.n 25 34359738368 (.l 22951231541 45684358474) (.n 6 134217728 .r (.n 6
 8589934592 .r (.n 6 33554432 .r (.n 6 536870912 .r (.n 25 10737418240 (.l 22951231541 45680164170) (.n 25
 536870912 (.l 23018340405 45680164170) (.n 6 8 (.l 28789702749 55924128) (.n 3 64 (.l 44739253 57266230602)
 (.l 117 57267629322)))))))))))))))))))))))))) (.n 5 2097152 (.n 11 1 (.l 22906489557 45812987178) (.n 7 2048
 (.l 22906493141 45812982570) (.n 9 34359738368 (.l 34359739093 28633115946) (.n 11 34359738368 (.l 34359741141
 28633117994) (.n 11 17179869184 (.l 22906489557 45812987178) (.n 11 4294967296 (.l 22906489557 45812987178)
 (.n 11 1073741824 (.l 22906489557 45812987178) (.n 11 268435456 (.l 22906489557 45812987178) (.n 11 67108864
 (.l 22906489557 45812987178) (.n 11 16777216 (.l 22906489557 45812987178) (.n 11 4194304 (.l 22906489557
 45812987178) (.n 11 1048576 (.l 22906489557 45812987178) (.n 11 262144 (.l 22906489557 45812987178) (.n 11
 65536 (.l 22906489557 45812987178) (.n 11 16384 (.l 22906489557 45812987178) (.n 7 8192 (.l 22906495189
 45812976426) (.n 9 8192 (.l 22906495701 45812976938) (.n 13 1 (.l 22906481365 45812995370) (.n 13 34359738368
 (.l 34359749333 28633126186) (.n 13 17179869184 (.l 22906481365 45812995370) (.n 13 4294967296 (.l 22906481365
 45812995370) (.n 13 1073741824 (.l 22906481365 45812995370) (.n 13 268435456 (.l 22906481365 45812995370) (.n
 13 67108864 (.l 22906481365 45812995370) (.n 13 16777216 (.l 22906481365 45812995370) (.n 13 4194304 (.l
 22906481365 45812995370) (.n 13 1048576 (.l 22906481365 45812995370) (.n 13 262144 (.l 22906481365
 45812995370) (.n 13 65536 (.l 22906481365 45812995370) (.n 7 32768 (.l 22906503381 45812951850) (.n 9 32768
 (.l 22906503893 45812952362) (.n 11 32768 (.l 22906505941 45812954410) (.n 15 22900899841 (.l 22906448597
 45813028138) (.n 15 4194304 (.l 22906448597 45813028138) (.n 15 1048576 (.l 22906448597 45813028138) (.n 15
 262144 (.l 22906448597 45813028138) (.n 7 131072 (.l 22906536149 45812864810) (.n 9 131072 (.l 22906536661
 45812864298) (.n 11 131072 (.l 22906538709 45812856106) (.n 13 131072 (.l 22906546901 45812864298) (.n 17 1
 (.l 22906317525 45813159210) (.n 17 17179869184 (.l 22906317525 45813159210) (.n 17 4294967296 (.l 22906317525
 45813159210) (.n 17 1073741824 (.l 22906317525 45813159210) (.n 17 268435456 (.l 22906317525 45813159210) (.n
 17 67108864 (.l 22906317525 45813159210) (.n 17 16777216 (.l 22906317525 45813159210) (.n 17 4194304 (.l
 22906317525 45813159210) (.n 17 1048576 (.l 22906317525 45813159210) (.n 6 524288 .r (.n 7 524288 (.l
 22906667221 45812504362) (.n 9 524288 (.l 22906667733 45812503850) (.n 11 524288 (.l 22906669781 45812503850)
 (.n 13 524288 (.l 22906677973 45812471082) (.n 19 174593 (.l 22905793237 45813683498) (.n 19 17179869184 (.l
 22905793237 45813683498) (.n 19 4294967296 (.l 22905793237 45813683498) (.n 19 1073741824 (.l 22905793237
 45813683498) (.n 19 268435456 (.l 22905793237 45813683498) (.n 19 67108864 (.l 22905793237 45813683498) (.n 19
 20971520 (.l 22905793237 45813683498) (.n 6 2097152 .r (.n 34 2097152 (.l 45810887423 22908589312) (.n 21 128
 (.l 34356592749 2796416) (.n 21 512 (.l 34356592749 2799360) (.n 21 655360 (.l 34355544173 4150528) (.n 21
 40960 (.l 34356592749 2815232) (.n 21 2048 (.l 34356592749 2796800) (.n 23 128 (.l 68704796715 13981568) (.n
 23 512 (.l 68704796715 13981568) (.n 23 696320 (.l 68704796715 14677248) (.n 23 2048 (.l 68704796715 13982976)
 (.n 25 128 (.l 68662853675 55924608) (.n 25 512 (.l 68662853675 55924608) (.n 25 8192 (.l 68662853675
 56276224) (.n 25 32768 (.l 68662853675 55948544) (.n 25 131072 (.l 68662853675 56063232) (.n 25 524288 (.l
 68662853675 56448256) (.n 25 2048 (.l 68662853675 55926016) (.n 27 128 (.l 68495081515 223696768) (.n 27 512
 (.l 68495081515 223696768) (.n 27 8192 (.l 68495081515 224048384) (.n 27 32768 (.l 68495081515 223720704) (.n
 27 131072 (.l 68495081515 223835392) (.n 27 524288 (.l 68495081515 224220416) (.n 27 2048 (.l 68495081515
 223698176) (.n 29 128 (.l 67823992875 894785408) (.n 29 524288 (.l 67823992875 895309056) (.n 29 512 (.l
 67823992875 894785408) (.n 29 40960 (.l 67823992875 895137024) (.n 29 131072 (.l 67823992875 894924032) (.n 29
 2048 (.l 67823992875 894786816) (.n 30 2621440 (.l 32925286507 1434277120) (.n 31 128 (.l 65139638315
 3579139968) (.n 31 524288 (.l 65139638315 3579663616) (.n 31 512 (.l 65139638315 3579139968) (.n 31 40960 (.l
 65139638315 3579491584) (.n 31 131072 (.l 65139638315 3579278592) (.n 31 2048 (.l 65139638315 3579141376) (.n
 32 2097152 (.l 62990756607 5728720128) (.n 33 128 (.l 54402220075 14316558208) (.n 33 8192 (.l 54402220075
 14316909824) (.n 33 32768 (.l 54402220075 14316582144) (.n 33 131072 (.l 54402220075 14316696832) (.n 33
 524288 (.l 54402220075 14317081856) (.n 33 512 (.l 54402220075 14316558208) (.n 33 2048 (.l 54402220075
 14316559616) (.n 34 524288 (.l 45812285663 22907016448) (.n 19 34359738368 (.l 34360437461 28633814314) (.n 35
 8192 (.l 11453235243 57266238720) (.n 35 32768 (.l 11453202475 57266263296) (.n 35 128 (.l 11453245483
 57266231248) (.n 7 2 (.l 22905094359 45814341416) (.n 35 512 (.l 11453245483 57266231168) (.n 9 2 (.l
 22884123351 45818535208) (.n 35 655360 (.l 11452547115 57266885888) (.n 35 2048 (.l 11453243435 57266232576)
 (.n 1 2048 (.l 22906918915 45812286312) (.n 1 8192 (.l 22906578947 45812286312) (.n 1 32768 (.l 22906906627
 45812286312) (.n 1 131072 (.l 22906841091 45812286312) (.n 1 524288 (.l 22906841091 45812286312) (.n 11 2 (.l
 22884125399 45813683496) (.n 13 2 (.l 22884133591 45817877800) (.n 19 2 (.l 22905793239 45813683496) (.n 3
 2048 (.n 23 2097185 (.l 22894608437 45824171274) (.n 23 17179869184 (.l 22894608437 45824171274) (.n 23
 4294967296 (.l 22894608437 45824171274) (.n 23 1073741824 (.l 22894608437 45824171274) (.n 23 268435456 (.l
 22894608437 45824171274) (.n 23 67108864 (.l 22894608437 45824171274) (.n 25 21485322273 (.l 22861054005
 45857725706) (.n 25 1073741824 (.l 22861054005 45857725706) (.n 25 268435456 (.l 22861054005 45857725706) (.n
 6 32 (.l 117 57266257162) (.n 7 33554432 (.l 22917677269 45780129578) (.n 7 134217728 (.l 22951231701
 45679466282) (.n 19 33554432 (.l 22908239925 45810892042) (.n 19 134217728 (.l 22908239925 45768949002) (.n 19
 8388608 (.l 22907191349 45810892042) (.n 27 22592618529 (.l 22726836277 45991943434) (.n 29 178257953 (.l
 22189965365 46528814346) (.n 7 536870912 (.l 23085449429 45276813098) (.n 19 536870912 (.l 22908239925
 45634731274) (.n 29 21474836480 (.l 22189965365 46528814346) (.n 7 2147483648 (.l 23622320341 43666200362) (.n
 33 2862612513 (.l 11452547125 57266232586) (.n 31 715128865 (.l 20042481717 48676297994) (.n 19 2147483648 (.l
 22908239925 45097856266) (.n 31 17179869184 (.l 20042481717 48676297994) (.n 7 8589934592 (.l 30064771285
 37223748906) (.n 1 45812286368 .r (.n 7 8 .r (.n 19 8589934592 (.l 22912434389 45802675466) (.l 699053
 57272522066)))))))))))))))))))))))))))))) (.n 3 8192 (.n 9 11452547072 (.l 22906501133 45812286450) (.n 1
 11452547072 (.l 22905094845 45813683458) (.n 1 32 (.l 733 57268327714) (.n 6 32 (.l 117 57272530186) (.n 13
 33554432 (.l 22911385645 45801813970) (.n 13 8388608 (.l 22907191349 45810201866) (.n 13 8 (.l 22906480653
 45812996082) (.n 19 8 (.l 698381 57266231282) (.n 13 2097152 (.l 22908248077 45811062770) (.n 13 8589934592
 (.l 23453106221 42949689298) (.n 13 134217728 (.l 22907846701 45801814994) (.n 13 536870912 (.l 22995927085
 45634042834) (.n 13 2147483648 (.l 22912073773 45097170898) (.l 28636250205 11680)))))))))))))) (.n 13 32 (.l
 22817024693 45880104266) (.n 3 32768 (.n 6 32 (.l 117 57266656522) (.n 1 45812286368 .r (.n 13 8 (.l
 17179880109 45813683538) (.l 22906503181 45812951890)))) (.n 3 131072 (.n 6 32 (.l 117 57272128778) (.n 19 8
 (.l 22905792525 45813684210) (.n 19 8388608 (.l 22908567605 45810887434) (.n 19 33554432 (.l 22908239925
 45802542346) (.n 19 134217728 (.l 22908567605 45768944394) (.n 19 536870912 (.l 22908239925 45634770186) (.n
 19 2147483648 (.l 22908239925 45097899274) (.n 19 8589934592 (.l 22908239925 42950677770) (.l 28635562077
 1004960))))))))) (.n 3 524288 (.n 11 2147483648 (.l 22906885133 45812288498) (.n 6 32 (.l 117 57266754826) (.n
 33 2862612513 (.l 11452547125 57266754826) (.n 11 536870912 (.l 22906885133 45812288498) (.n 11 8768192512 (.l
 22906667021 45812289522) (.n 1 45803896832 .r (.n 1 32 .r (.n 1 896 .r (.l 17179871917 45815780690)))))))))
 (.n 19 32 (.l 17180568245 45859820874) (.n 3 64 (.l 22907191349 45810888010) (.n 6 32 (.l 22905094261
 45813683466) (.n 30 32 (.l 24338147339 1431655776) (.n 34 32 (.l 45812983819 22906492768) (.n 19 8388608 (.n 1
 64 (.l 22907191309 45810887490) (.n 1 16 (.l 22907191309 45810890098) .r)) (.n 6 8388608 .r (.n 30 8388608 (.l
 67276636287 1440044800) (.n 32 8388608 (.l 62981668991 5735012096) (.n 34 8388608 (.l 45802498749 22914880832)
 (.n 19 33554432 (.n 23 45768245258 (.l 22918376149 45780129034) .r) (.n 6 33554432 .r (.n 30 33554432 (.l
 67243081855 1465210624) (.n 32 33554432 (.l 62948114559 5760177920) (.n 34 33554432 (.l 45768944317
 22931658048) (.n 19 134217728 (.n 1 45810188608 (.l 22908239925 45810931010) (.n 1 16 (.l 22911385613
 45769119218) .r)) (.n 6 134217728 .r (.n 32 134217728 (.l 62813896831 5860841216) (.n 34 134217728 (.l
 45634726589 23040709952) (.n 19 536870912 .r (.n 32 536870912 (.l 27917986539 6085235968) (.n 34 536870912 (.l
 45097855677 23443363136) (.n 6 536870912 .r (.n 30 536870912 (.l 32212254827 1790268672) (.n 19 8589934592 (.n
 1 576 (.l 22907191349 42950372162) (.n 1 16 (.l 24383586317 42950372178) .r)) (.n 1 35066478912 (.n 19 8 (.l
 21475535533 46887425346) (.n 32 2 (.l 27917986477 40444974402) (.n 32 34359738368 (.l 27917986477 40444974402)
 (.n 30 34359738368 (.l 23623019221 35793491242) (.n 30 8589934592 (.l 23623019221 44383425834) (.n 30
 17179869184 (.l 6443149997 53329876290) (.n 34 10 (.l 45097855669 22908589386) (.l 1567621131
 27918161152)))))))) (.n 19 2147483648 (.l 22907191309 45810887602) (.n 1 2147483648 (.l 22905793197
 45813683458) (.n 1 8589934592 (.l 22905793197 45813683458) (.n 1 8388608 (.l 22905793197 45813683458) (.n 33
 2862612489 (.l 11452547085 57266231218) (.n 1 16 (.l 699053 45813683538)
 .r)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
 (.n 21 128 (.l 68715981355 3495296) (.n 23 128 (.l 68705495595 13981056) (.n 25 128 (.l 68663552555 55924096)
 (.n 27 128 (.l 68495780395 223696256) (.n 29 128 (.l 67824691755 894784896) (.n 17 1 (.n 1 34362360128 (.l
 22906317485 45813159250) (.n 5 2147483648 (.l 21475011285 46886901034) (.n 1 11450450064 (.l 22901074477
 45813159378) (.n 7 8 (.l 17179869405 45812985634) (.n 6 8 (.l 93 45812984738) (.n 3 2621504 (.l 17180043957
 45817353546) (.n 6 32 (.l 22906142837 45813247242) (.n 33 2863136769 (.l 11453245525 57266231210) (.n 35
 11453071360 (.l 174847 68719301888) (.n 33 32 (.l 11453071477 57266318602) (.n 33 8 (.l 11453071453
 57266318242) (.n 33 2 (.l 11453071447 57266319272) (.n 35 128 (.l 174645 68719302016) (.n 7 2 (.l 215
 68719389480) (.n 33 512 (.l 11453246037 57266230698) (.n 33 172032 (.l 11453245525 57266231210) (.n 1 512 (.l
 11453245653 57266231042) (.n 1 32 (.l 11453246093 57266230626) (.n 33 2048 (.l 11453245525 57266231210) (.l
 51539781635 14316557728)))))))))))))))))))) .r)))))))))

set_option maxRecDepth 100000 in
theorem c102 : chk [D76, D103, D81, D104, D105, D82, D106] D102 t102 = true := by decide +kernel

theorem g102 : Good D102 := fun a ha => chk_sound a [D76, D103, D81, D104, D105, D82, D106] (refs_cons g76 (refs_cons g103 (refs_cons g81 (refs_cons g104 (refs_cons g105 (refs_cons g82 (refs_cons g106 refs_nil))))))) t102 D102 c102 (by decide) ha

def D78 : List ℕ := [F, 45812984818, F, 2795592, F, 45812984618, 11453071465, 45812983947, F, 45812982282, F, 68719462443, F, 68719419435, F, 68719247403, F, 68718559275, 68717838379, 68715981483, 68712661035, 68705495723, 68692738095, 68663552683, 68613046315, 68495780523, 68294279211, 67824691883, 67019210795, 65140337323, 61918937131, 54402919083, 41517842475, 11453246123, 28632940842, 45812984744]

set_option maxRecDepth 100000 in
def t78 : Nd :=
  (.n 5 43486544138 (.n 11 1 (.l 22906489557 45812987178) (.n 13 1 (.l 22906481365 45812995370) (.n 15 1 (.l
 22906448597 45813028138) (.n 11 17179869184 (.l 22906489557 45812987178) (.n 17 1 (.l 22906317525 45813159210)
 (.n 27 44739201 (.l 22727535317 45991941418) (.n 27 17179869184 (.l 22727535317 45991941418) (.n 25 11184769
 (.l 22861753045 45857723690) (.n 25 17179869184 (.l 22861753045 45857723690) (.n 23 2796161 (.l 22895307477
 45824169258) (.n 11 5726601216 (.l 22906489557 45812987178) (.n 11 16384 (.l 22906489557 45812987178) (.n 9
 8192 (.l 22906495701 45812976938) (.n 13 22906470400 (.l 22906481365 45812995370) (.n 9 32768 (.l 22906503893
 45812952362) (.n 15 22884122624 (.l 22906448597 45813028138) (.n 19 174721 (.l 22905793237 45813683498) (.n 25
 4294967296 (.l 22861753045 45857723690) (.n 23 21474836480 (.l 22895307477 45824169258) (.n 21 21475535489 (.l
 22903696085 45815780650) (.n 27 4294967296 (.l 22727535317 45991941418) (.n 27 1073741824 (.l 22727535317
 45991941418) (.n 6 536870912 (.l 23085449301 45276113834) (.n 15 16777216 (.l 22906448597 45813028138) (.n 15
 4194304 (.l 22906448597 45813028138) (.n 15 1048576 (.l 22906448597 45813028138) (.n 15 262144 (.l 22906448597
 45813028138) (.n 34 536870912 (.l 45276113643 23443363072) (.n 29 128 (.l 67824517227 894785408) (.n 29 512
 (.l 67824517227 894959488) (.n 29 2048 (.l 67824517227 894958848) (.n 29 163840 (.l 67824517227 894958848) (.n
 29 8192 (.l 67824517227 894958848) (.n 25 1073741824 (.l 22861753045 45857723690) (.n 25 268435456 (.l
 22861753045 45857723690) (.n 6 134217728 (.l 22951231573 45678767018) (.n 9 131072 (.l 22906536661
 45812864298) (.n 23 1073741824 (.l 22895307477 45824169258) (.n 23 268435456 (.l 22895307477 45824169258) (.n
 23 134217728 (.l 22962416341 45689951530) (.n 23 67108864 (.l 22895307477 45824169258) (.n 6 33554432 (.l
 22917677141 45645212586) (.n 9 134217728 (.l 22984786645 45645223210) (.n 9 33554432 (.l 22917677781
 45645223210) (.n 17 22900899840 (.l 22906317525 45813159210) (.n 17 33554432 (.l 22917851861 45648008490) (.n
 17 134217728 (.l 22984960725 45648008490) (.n 17 4194304 (.l 22906317525 45813159210) (.n 17 1048576 (.l
 22906317525 45813159210) (.n 6 524288 (.l 22906667093 45812460458) (.n 9 524288 (.l 22906667733 45812471082)
 (.n 19 22905094144 (.l 22905793237 45813683498) (.n 6 2097152 (.l 22907191381 45810887594) (.n 19 134217728
 (.l 22985485013 45645911338) (.n 19 33554432 (.l 22918376149 45645911338) (.n 21 1073741824 (.l 22903696085
 45815780650) (.n 21 352321536 (.l 22903696085 45815780650) (.n 6 8388608 (.l 22909288533 45804596138) (.n 9
 2097152 (.l 22907192021 45810898218) (.n 9 8388608 (.l 22909289173 45804606762) (.n 17 2097152 (.l 22907366101
 45811062058) (.n 17 8388608 (.l 22909463253 45804770602) (.n 19 8388608 (.l 22909987541 45805294890) (.n 21
 33554432 (.l 22920473301 45648008490) (.n 21 134217728 (.l 22987582165 45648008490) (.n 29 42467328 (.l
 67914170475 735925504) (.n 29 2097152 (.l 67914170475 767556864) (.n 34 134217728 (.l 45634726635 23040709888)
 (.n 34 33554432 (.l 45768944363 22940046592) (.n 34 8388608 (.l 45804595947 22914880768) (.n 34 2097152 (.l
 45097156715 22909287680) (.n 34 524288 (.l 45097156715 22907190528) (.n 9 536870912 (.n 5 42949673226 .r (.n 7
 34359738368 (.l 34359738581 28812072234) (.n 27 34359738368 (.l 23085449909 45276134730) (.n 21 2147483648 (.l
 23530046133 45099973962) (.n 27 2147483648 (.l 23353885365 45276134730) (.n 27 8589934592 (.l 24159191093
 43134221642) (.n 27 10 (.l 24517104693 34538695498) (.n 3 64 (.l 178956981 57266230602) .r)))))))) (.n 5
 536870912 (.n 29 33 (.l 22187868213 46530231626) (.n 7 34359738368 (.l 34359738581 32928082730) (.n 29
 17179869184 (.l 22187868213 46530231626) (.n 29 4294967296 (.l 22187868213 46530231626) (.n 9 2147483648 (.l
 24964498133 43668297002) (.n 21 2147483648 (.l 23530045493 45099973962) (.n 27 2147483648 (.l 23353884725
 45276134730) (.n 3 64 (.l 23264405557 42949673802) .r))))))))
 .r)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.n 7 34359738368 (.l 34359738581
 28633120554) (.n 5 524288 (.n 11 1 (.l 22906489557 45812987178) (.n 17 1 (.l 22906317525 45813159210) (.n 11
 17179869184 (.l 22906489557 45812987178) (.n 17 17179869184 (.l 22906317525 45813159210) (.n 15 1 (.l
 22906448597 45813028138) (.n 15 17179869184 (.l 22906448597 45813028138) (.n 13 1 (.l 22906481365 45812995370)
 (.n 13 17179869184 (.l 22906481365 45812995370) (.n 11 4294967296 (.l 22906489557 45812987178) (.n 17
 4294967296 (.l 22906317525 45813159210) (.n 9 34359738368 (.l 34359739093 28633126186) (.n 15 4294967296 (.l
 22906448597 45813028138) (.n 17 34359738368 (.l 34359913173 28633290026) (.n 13 4294967296 (.l 22906481365
 45812995370) (.n 11 1426063360 (.l 22906489557 45812987178) (.n 11 5242880 (.l 22906489557 45812987178) (.n 17
 1073741824 (.l 22906317525 45813159210) (.n 13 1073741824 (.l 22906481365 45812995370) (.n 15 1073741824 (.l
 22906448597 45813028138) (.n 13 268435456 (.l 22906481365 45812995370) (.n 15 268435456 (.l 22906448597
 45813028138) (.n 17 268435456 (.l 22906317525 45813159210) (.n 13 83886080 (.l 22906481365 45812995370) (.n 15
 83886080 (.l 22906448597 45813028138) (.n 17 83886080 (.l 22906317525 45813159210) (.n 15 5505024 (.l
 22906448597 45813028138) (.n 13 4194304 (.l 22906481365 45812995370) (.n 17 4194304 (.l 22906317525
 45813159210) (.n 11 262144 (.l 22906489557 45812987178) (.n 11 65536 (.l 22906489557 45812987178) (.n 11 16384
 (.l 22906489557 45812987178) (.n 9 131072 (.l 22906536661 45812854058) (.n 9 8192 (.l 22906495701 45812976938)
 (.n 13 1441792 (.l 22906546901 45812864298) (.n 13 65536 (.l 22906481365 45812995370) (.n 17 1048576 (.l
 22906317525 45813159210) (.n 6 524288 (.l 22906667093 45812460458) (.n 9 32768 (.l 22906569429 45812821290)
 (.n 32 524288 (.l 28632416363 5727147264) (.n 34 524288 (.l 45812285547 22907016448) (.n 19 128 (.l
 34358952043 699264) (.n 19 131072 (.l 28632416363 1004800) (.n 19 512 (.l 34358952043 702208) (.n 19 32768 (.l
 34358689899 906496) (.n 19 8192 (.l 34358689899 881920) (.n 19 2048 (.l 34358689899 875776) (.n 21 131072 (.l
 68715806763 3626240) (.n 21 512 (.l 68715806763 3495808) (.n 21 32768 (.l 68715806763 3527936) (.n 21 8192 (.l
 68715806763 3503360) (.n 21 2048 (.l 68715806763 3497216) (.n 21 128 (.l 68715806763 3495808) (.n 22 524288
 (.l 34353447019 6116608) (.n 23 131072 (.l 68705321003 14112000) (.n 23 512 (.l 68705321003 13981568) (.n 23
 32768 (.l 68705452075 14005504) (.n 23 8192 (.l 68705321003 14071040) (.n 23 2048 (.l 68705321003 13982976)
 (.n 23 128 (.l 68705321003 13981568) (.n 24 524288 (.l 34336669803 22893824) (.n 25 128 (.l 68663377963
 55924608) (.n 25 131072 (.l 68663377963 56055040) (.n 25 512 (.l 68663377963 55924608) (.n 25 32768 (.l
 68663509035 55948544) (.n 25 8192 (.l 68663377963 56014080) (.n 25 2048 (.l 68663377963 55926016) (.n 26
 524288 (.l 34269560939 90002688) (.n 27 128 (.l 68495605803 223696768) (.n 27 131072 (.l 68495605803
 223827200) (.n 27 512 (.l 68495605803 223696768) (.n 27 32768 (.l 68495736875 223720704) (.n 27 8192 (.l
 68495605803 223786240) (.n 27 2048 (.l 68495605803 223698176) (.n 28 524288 (.l 34001125483 358438144) (.n 29
 128 (.l 67824517163 894785408) (.n 29 131072 (.l 67824517163 894915840) (.n 29 512 (.l 67824517163 894785408)
 (.n 29 32768 (.l 67824648235 894809344) (.n 29 8192 (.l 67824517163 894874880) (.n 29 2048 (.l 67824517163
 894786816) (.n 30 524288 (.l 32927383659 1432179968) (.n 31 128 (.l 65140162603 3579139968) (.n 31 131072 (.l
 65140162603 3579270400) (.n 31 512 (.l 65140162603 3579139968) (.n 31 32768 (.l 65140293675 3579163904) (.n 31
 8192 (.l 65140162603 3579229440) (.n 31 2048 (.l 65140162603 3579141376) (.n 33 174080 (.l 54402744363
 14316731648) (.n 33 512 (.l 54402744363 14316558208) (.n 33 128 (.l 54402744363 14316558208) (.n 35 174080 (.l
 11453071403 57266404608) (.n 35 128 (.l 11453245483 57266231248) (.n 35 512 (.l 11453245483 57266231168) (.n 9
 2 (.l 22906143447 45813159208) (.n 1 2048 (.l 22906525699 45812810600) (.n 1 8192 (.l 22906578947 45812810600)
 (.n 1 32768 (.l 22906578947 45812810600) (.n 1 131072 (.l 22906578947 45812810600) (.n 17 2 (.l 22906317527
 45813159208) (.n 3 64 (.n 17 32 (.l 22906317493 45813159242) (.l 22906929205 45812503882)) (.n 6 32 (.l
 22906490997 45812985098) (.n 26 32 (.l 22995970699 89478496) (.n 28 32 (.l 23264406155 357913952) (.n 30 32
 (.l 24338147979 1431655776) (.n 32 32 (.l 28633115275 5726623072) (.n 34 32 (.l 45812983819 22906492768) (.n
 24 32 (.l 22928861835 22369632) (.n 22 32 (.l 57271822347 5592416) (.n 20 32 (.l 57267628043 1398112) (.n 17
 32 (.l 34359476315 179104) (.n 3 2228224 (.l 22906994741 45812460298) (.n 3 8192 (.l 22906667061 45812479242)
 (.n 3 32768 (.l 22906667061 45812536586) (.n 3 2048 (.l 22906929205 45812505866) (.n 19 32 (.l 34358689883
 873888) (.n 21 32 (.l 68715806731 3495264) (.n 23 32 (.l 68705320971 13981024) (.n 25 32 (.l 68663377931
 55924064) (.n 27 32 (.l 68495605771 223696224) (.n 29 32 (.l 67824517131 894784864) (.n 31 32 (.l 65140162571
 3579139424) (.n 33 32 (.l 54402744331 14316557664) (.n 35 32 (.l 11453246091 57266230624) (.n 6 2097152 (.n 17
 10737418248 (.l 22907191381 45810363306) (.n 21 22817013761 (.l 22819809365 45815781290) (.n 29 178257921 (.l
 22189965397 46528812458) (.n 21 67108864 (.l 22886219861 45815780778) (.n 21 16777216 (.l 22902997077
 45815780778) (.n 17 8388608 (.l 22909026389 45810363306) (.n 23 4294967296 (.l 21485322325 45824169386) (.n 23
 1073741824 (.l 22559064149 45824169386) (.n 23 268435456 (.l 22827499605 45824169386) (.n 23 67108864 (.l
 22894608469 45824169386) (.n 17 33554432 (.l 22908764245 45810363306) (.n 25 22828023809 (.l 22861578325
 45857723818) (.n 27 44564481 (.l 178782293 57266230698) (.n 23 134217728 (.l 23028826197 45689951658) (.n 27
 17179869184 (.l 17358127189 45991941546) (.n 27 4294967296 (.l 21653094485 45991941546) (.n 27 1073741824 (.l
 22726836309 45991941546) (.n 17 134217728 (.l 22908764245 45810363818) (.n 17 536870912 (.l 22909026389
 45810363818) (.n 29 21475360768 (.l 22190489685 46528812458) (.n 31 715653121 (.l 2863136853 57266230698) (.n
 22 2097152 (.l 68712661007 6466400) (.n 33 2863136769 (.l 11453071445 57266230698) (.n 23 536870912 (.l
 23364370517 45287298474) (.n 25 34359738368 (.l 51583647829 11497985450) (.n 25 536870912 (.l 23397924949
 45320852906) (.n 25 2147483648 (.l 24740102229 43710240170) (.n 27 34359738368 (.l 51717865557 11632203178)
 (.n 27 2147483648 (.l 24874319957 43844457898) (.n 31 17179869184 (.l 20042481749 48676296106) (.n 25
 8589934592 (.l 25813844053 37268313514) (.n 27 8589934592 (.l 25948061781 37402531242) (.n 31 34359738368 (.l
 54402918997 14316557738) (.n 19 8388618 (.l 22908502101 45810887594) (.n 19 9261023232 (.l 22907191381
 45769119146) (.n 19 33554432 (.l 22907191381 45802673578) (.n 19 2147483648 (.l 22907191381 45098030506) (.n
 22 536870922 (.l 22928861781 45639620010) (.n 22 33554432 (.l 22912084565 45807392170) (.n 19 16777216 (.l
 68658659413 51205546) (.n 22 2147483648 (.l 22928861781 45102749098) (.n 22 134217728 (.l 22912084565
 45773837738) (.n 22 8589934592 (.l 22928861781 42955265450) (.n 24 8724152330 (.l 22928861781 45790614954) (.n
 19 67108864 (.l 68478304341 202200490) (.n 22 67108864 (.l 68479003221 206919082) (.n 26 45634027530 (.l
 22995970645 45723506090) (.n 19 268435456 (.l 22663921749 45903336874) (.n 22 268435456 (.l 22677203541
 45908055466) (.n 28 134217728 (.l 62825081519 492131584) (.n 28 8 (.l 62992853589 357914026) (.n 28 2 (.l
 62992853589 357914026) (.n 28 34359738368 (.l 28633115221 34717652394) (.n 28 2147483648 (.l 23264406101
 45455070634) (.n 19 1073741824 (.l 30444355669 37581837738) (.n 22 1073741824 (.l 64871901781 3763688874) (.n
 30 8 (.l 62992853589 1431655850) (.n 30 536870912 (.l 62288210607 1968526592) (.n 30 134217728 (.l 62825081519
 1565873408) (.n 30 33554432 (.l 62959299247 1465210112) (.n 30 8388608 (.l 62984465071 1440044288) (.n 30 2
 (.l 62992853589 1431655850) (.n 30 34359738368 (.l 28633115221 35791394218) (.n 30 8589934592 (.l 24338147925
 44381328810) (.n 19 4294967296 (.l 18612224085 47245514154) (.n 22 4294967296 (.l 18617117269 47250232746) (.n
 32 34359738378 (.l 28633115221 40086361514) (.n 19 17179869184 (.l 7178551381 51540481450) (.n 22 17179869184
 (.l 7242164821 51545200042) .r))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.n 21
 524288 (.l 34356854875 2796448) (.n 22 2097152 (.l 34351349867 7165184) (.n 26 2097152 (.l 34267463791
 91576064) (.n 28 2097152 (.l 68358766719 360011520) (.n 30 2097152 (.l 67285024895 1433753344) (.n 32 2097152
 (.l 62990057599 5728720640) (.n 34 2097152 (.l 45810188413 22908589312) (.n 1 45634028416 (.n 6 8 (.l
 22906491997 45812984738) (.n 17 2097152 (.l 22906667021 45812460418) (.n 17 8388608 (.l 22906929165
 45810363362) (.n 17 33554432 (.l 22906929165 45801974754) (.n 27 22593142793 (.l 22727360525 45992029154) (.n
 6 536870912 (.l 23085449301 45276900266) (.n 17 536870912 (.l 22906667021 45634202498) (.n 17 134217728 (.l
 22906667061 45768420226) (.n 17 10737418240 (.l 22996058125 45634202498) (.l 29435625557 34359956906))))))))))
 (.n 13 2097152 (.n 1 178258016 (.l 22906667021 45812299106) (.n 17 8 (.l 22905268909 45814207826) .r)) (.n 17
 2097152 (.n 1 178257920 (.l 22906667061 45812460290) (.n 1 64 (.l 22906667021 45812460354) .r)) (.n 9 2097152
 (.n 21 1 (.l 2097877 45816304938) (.n 31 715128833 (.l 20042482389 48676910378) (.n 21 17179869184 (.l
 22902997717 45816304906) (.n 21 4294967296 (.l 22819111637 45858073898) (.n 21 1073741824 (.l 22550676181
 45816173866) (.n 21 268435456 (.l 22902997717 45816304906) (.n 21 83886080 (.l 22902997717 45816304906) (.n 23
 2097153 (.l 17190355669 45824693546) (.n 23 17179869184 (.l 17190355669 45824693546) (.n 23 4294967296 (.l
 21485322965 45824693546) (.n 23 1073741824 (.l 22559064789 45824693546) (.n 23 268435456 (.l 22827500245
 45824693546) (.n 23 67108864 (.l 22894609109 45824693546) (.n 21 33554432 (.l 22919774933 45782750506) (.n 25
 10485761 (.l 17223910101 45858247978) (.n 25 17179869184 (.l 17223910101 45858247978) (.n 25 4294967296 (.l
 21518877397 45858247978) (.n 25 1073741824 (.l 22592619221 45858247978) (.n 25 268435456 (.l 22861054677
 45858247978) (.n 21 134217728 (.l 22953329365 45682087210) (.n 27 22592618497 (.l 22726836949 45992465706) (.n
 6 8388608 (.l 22926065749 45771741098) (.n 6 33554432 (.l 22934454357 45771741098) (.n 6 134217728 (.l
 22951231573 45637523370) (.n 6 536870912 (.l 23437770837 45281356714) (.n 13 8388608 (.l 22909299413
 45637883178) (.n 17 536870912 (.l 23085624021 45321377066) (.n 17 8388608 .r (.n 17 33554432 .r (.n 17
 134217728 .r (.n 31 17179869184 (.l 20042482389 48676820234) (.n 1 178257920 (.l 22906841141 45812286210) (.n
 6 8589934592 (.l 31490834517 37224098730) .r))))))))))))))))))))))))))))))))) (.n 13 8388608 (.n 1 176160864
 (.l 22907093005 45812296546) (.n 1 16 (.l 22906667021 45810199378) (.n 17 8 .r (.n 1 2097152 .r (.n 6 8 (.l 93
 45824693666) (.n 35 11450449920 (.l 22906667019 45810406656) .r)))))) (.n 17 8388608 .r
 .r)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
 (.n 19 128 (.l 68718602795 873940) (.n 5 8388608 (.n 21 699009 (.l 22903696085 45815780650) (.n 21 17179869184
 (.l 22903696085 45815780650) (.n 21 4294967296 (.l 22903696085 45815780650) (.n 21 1073741824 (.l 22903696085
 45815780650) (.n 21 268435456 (.l 22903696085 45815780650) (.n 21 67108864 (.l 22903696085 45815780650) (.n 21
 16777216 (.l 22903696085 45815780650) .r))))))) .r)))))

set_option maxRecDepth 100000 in
theorem c78 : chk [D79, D80, D66, D83, D86, D88, D89, D91, D94, D87, D84, D74, D102] D78 t78 = true := by decide +kernel

theorem g78 : Good D78 := fun a ha => chk_sound a [D79, D80, D66, D83, D86, D88, D89, D91, D94, D87, D84, D74, D102] (refs_cons g79 (refs_cons g80 (refs_cons g66 (refs_cons g83 (refs_cons g86 (refs_cons g88 (refs_cons g89 (refs_cons g91 (refs_cons g94 (refs_cons g87 (refs_cons g84 (refs_cons g74 (refs_cons g102 refs_nil))))))))))))) t78 D78 c78 (by decide) ha

def D1 : List ℕ := [F, 51539607538, F, 68719476682, 45812989850, 68719476522, 45812984427, 68719475883, F, 68719473323, F, 68719463083, 68719450751, 68719422123, 68719372863, 68719258283, 68719061567, 68718602923, 68717816363, 68715981483, 68712835627, 68705495723, 68692912683, 68663552683, 68613220907, 68495780523, 68294453803, 67824691883, 67019385387, 65140337323, 61919111723, 54402919083, 41518017067, 11453246143, 34359738366, 45812984828]

set_option maxRecDepth 100000 in
def t1 : Nd :=
  (.n 1 4294967296 (.l 22906491907 45812984828) (.n 1 1073741824 (.l 22906491907 45812984828) (.n 1 268435456
 (.l 22906491907 45812984828) (.n 1 67108864 (.l 22906491907 45812984828) (.n 1 16777216 (.l 22906491907
 45812984828) (.n 1 4194304 (.l 22906491907 45812984828) (.n 1 1048576 (.l 22906491907 45812984828) (.n 1
 262144 (.l 22906491907 45812984828) (.n 1 65536 (.l 22906491907 45812984828) (.n 1 16384 (.l 22906491907
 45812984828) (.n 1 4096 (.l 22906491907 45812984828) (.n 1 1024 (.l 22906491907 45812984828) (.n 3 22817013760
 (.l 22906491917 45812984818) (.n 3 67108864 (.l 22884122637 45833956338) (.n 3 16777216 (.l 22900899853
 45818227698) (.n 3 4194304 (.l 22905094157 45814295538) (.n 3 1048576 (.l 22906142733 45813312498) (.n 3
 262144 (.l 22906404877 45813066738) (.n 3 65536 (.l 22906470413 45813005298) (.n 3 16384 (.l 22906486797
 45812984818) (.n 3 4096 (.l 22906490893 45812984818) (.n 3 1024 (.l 22906491917 45812984818) (.n 5 22906490880
 (.l 22906491957 45812984778) (.n 5 1024 (.l 22906491957 45812984778) (.n 7 22900899840 (.l 22906492117
 45812984618) (.n 7 4194304 (.l 22905094357 45814382378) (.n 7 1048576 (.l 22906142933 45813333802) (.n 7
 262144 (.l 22906405077 45813071658) (.n 7 65536 (.l 22906470613 45813006122) (.n 7 16384 (.l 22906486997
 45812989738) (.n 7 4096 (.l 22906491093 45812985642) (.n 7 1024 (.l 22906492117 45812984618) (.n 12 512 (.l
 62992853163 5952) (.n 14 512 (.l 62992853163 22336) (.n 16 512 (.l 62992853163 87872) (.n 18 512 (.l
 62992853163 350016) (.n 20 512 (.l 62992853163 1398592) (.n 22 512 (.l 62992853163 5592896) (.n 24 512 (.l
 62992853163 22370112) (.n 26 512 (.l 62992853163 89478976) (.n 28 512 (.l 62992853163 357914432) (.n 30 512
 (.l 62992853163 1431656256) (.n 32 512 (.l 62992853163 5726623552) (.n 33 16 (.l 54402919083 14316557652) (.n
 33 4 (.l 54402919083 14316557652) (.n 34 5726623056 (.l 45812984491 22906492244) (.n 34 4 (.l 45812984491
 22906492244) (.n 4 34359738368 (.l 34359738389 28633115562) (.n 6 34359738368 (.l 34359738453 28633115562) (.n
 35 80 (.l 11453246123 57266230612) (.n 34 512 (.l 45812983979 22906492736) (.n 34 128 (.l 45812984427
 22906492288) (.n 35 4 (.l 11453246123 57266230612) (.n 4 2 (.l 22906491927 45812984808) (.n 6 2 (.l
 22906491991 45812984744) (.n 4 512 .r (.n 4 128 .r (.n 6 512 (.n 9 17179869184 (.l 22906491477 45812985258)
 (.n 9 4294967296 (.l 22906491477 45812985258) (.n 9 1073741824 (.l 22906491477 45812985258) (.n 9 268435456
 (.l 22906491477 45812985258) (.n 9 67108864 (.l 22906491477 45812985258) (.n 9 16777216 (.l 22906491477
 45812985258) (.n 9 4194304 (.l 22906491477 45812985258) (.n 9 1048576 (.l 22906491477 45812985258) (.n 9
 262144 (.l 22906491477 45812985258) (.n 9 65536 (.l 22906491477 45812985258) (.n 9 16384 (.l 22906491477
 45812985258) (.n 9 4096 (.l 22906491477 45812985258) (.n 11 22817014273 (.l 22906489429 45812987306) (.n 11
 67108864 (.l 22906489429 45812987306) (.n 11 16777216 (.l 22906489429 45812987306) (.n 11 4194304 (.l
 22906489429 45812987306) (.n 11 1048576 (.l 22906489429 45812987306) (.n 11 262144 (.l 22906489429
 45812987306) (.n 11 65536 (.l 22906489429 45812987306) (.n 11 16384 (.l 22906489429 45812987306) (.n 9 8192
 (.l 22906499669 45812977066) (.n 13 2561 (.l 22906481237 45812995498) (.n 13 22884122624 (.l 22906481237
 45812995498) (.n 13 16777216 (.l 22906481237 45812995498) (.n 13 4194304 (.l 22906481237 45812995498) (.n 13
 1048576 (.l 22906481237 45812995498) (.n 13 262144 (.l 22906481237 45812995498) (.n 13 65536 (.l 22906481237
 45812995498) (.n 11 32768 (.l 22906505813 45812954538) (.n 15 22905104897 (.l 22906448469 45813028266) (.n 15
 1048576 (.l 22906448469 45813028266) (.n 15 262144 (.l 22906448469 45813028266) (.n 11 131072 (.l 22906538581
 45812856234) (.n 17 22884166145 (.l 22906317397 45813159338) (.n 17 16777216 (.l 22906317397 45813159338) (.n
 17 5242880 (.l 22906317397 45813159338) (.n 11 524288 (.l 22906931797 45812503978) (.n 19 22905268737 (.l
 22905793109 45813683626) (.n 11 2097152 (.l 22908242517 45811062186) (.n 21 22817712641 (.l 22903695957
 45815780778) (.n 21 67108864 (.l 22903695957 45815780778) (.n 21 16777216 (.l 22903695957 45815780778) (.n 11
 8388608 (.l 22913485397 45805295018) (.n 23 22819809793 (.l 22895307349 45824169386) (.n 23 67108864 (.l
 22895307349 45824169386) (.n 11 33554432 (.l 22934456917 45782226346) (.n 21 33554432 (.l 22920473173
 45782226346) (.n 25 22828198401 (.l 22861752917 45857723818) (.n 11 134217728 (.l 23018342997 45689951658) (.n
 21 134217728 (.l 22954027605 45681563050) (.n 27 44739073 (.l 22727535189 45991941546) (.n 27 17179869184 (.l
 22727535189 45991941546) (.n 27 4294967296 (.l 22727535189 45991941546) (.n 27 1073741824 (.l 22727535189
 45991941546) (.n 11 536870912 (.l 23353887317 45320852906) (.n 21 536870912 (.l 23088245333 45278909866) (.n
 29 178956801 (.l 22190664277 46528812458) (.n 29 17179869184 (.l 22190664277 46528812458) (.n 29 4294967296
 (.l 22190664277 46528812458) (.n 11 2147483648 (.l 24696064597 43844457898) (.n 31 715827713 (.l 20043180629
 48676296106) (.n 31 17179869184 (.l 20043180629 48676296106) (.n 11 8589934592 (.l 30064773717 37402006954)
 (.n 34 40 .r (.n 34 10240 (.l 45812974251 22906502400)
 .r))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.n 9 128 (.l 68719475839 896) (.n 3
 45810189186 (.n 6 32 (.l 22906492021 45812984714) (.n 32 32 (.l 28633114717 5726623648) (.n 34 32 (.l
 45812983901 22906492832) (.n 30 32 (.l 28633114717 1431656352) (.n 28 32 (.l 32928082013 357914528) (.n 26 32
 (.l 34001823837 89479072) (.n 24 32 (.l 34270259293 22370208) (.n 22 32 (.l 34337368157 5592992) (.n 20 32 (.l
 34354145373 1398688) (.n 18 32 (.l 34358339677 350112) (.n 16 32 (.l 34359388253 87968) (.n 14 32 (.l
 34359650397 22432) (.n 12 32 (.l 34359715933 6048) (.n 9 32 (.l 68719475807 928) (.n 4 134217728 (.n 25
 34370224682 (.l 22951231509 45678767978) (.n 27 1 (.l 22727535253 45991941482) (.n 27 22548578304 (.l
 22727535125 45991941546) (.n 6 536870912 (.l 23085449301 45276114858) (.n 31 17850957825 (.l 20043180693
 48676296042) (.n 6 8589934592 (.l 30064771157 38296793002) (.n 25 128 (.l 25188106261 34404543402) (.n 29
 30198988801 (.l 30735859733 37983617002) (.n 6 2147483648 (.l 23622320213 35075567530) (.n 33 2818572289 (.l
 11453246101 57266230634) (.n 31 34359738368 (.l 37178310677 14361296874) (.n 27 34359738368 (.l 34493956117
 14361296874) (.n 25 8589934592 (.l 22951231509 43005597034) (.n 25 2147483648 (.l 22951231509 45153080682) (.n
 25 536870912 (.l 22951231509 45689951594) (.n 6 44738560 (.l 22861752917 45857723818) (.n 27 33554432 (.l
 178956309 57266231210) (.n 27 11184128 (.l 17358825493 47065683882) (.n 27 8589934592 (.l 43083890709
 3623878634) (.n 27 2147483648 (.l 28051505173 35299262442) (.n 27 512 (.l 17358826005 50286908906) (.n 27 128
 (.l 17358826133 50286908778) (.n 31 33554432 (.l 2863310869 57266231210) (.n 31 11184128 (.l 2863310869
 57266231210) (.n 31 512 (.l 2863311381 57266230698) (.n 31 128 (.l 2863311509 57266230634) (.n 33 33554432 (.l
 11453245461 57266231210) (.n 1 45768245504 (.l 22861753005 45857723650) (.n 33 10485760 (.l 11453246101
 57266230634) (.n 33 524288 (.l 11453246101 57266230634) (.n 33 131072 (.l 11453246101 57266230634) (.n 33
 32768 (.l 11453246101 57266230634) (.n 33 8192 (.l 11453246101 57266230634) (.n 33 2048 (.l 11453246101
 57266230634) (.n 33 512 (.l 11453245973 57266230698) (.n 33 128 (.l 11453246101 57266230634) (.n 1 64 (.l
 22861753005 45857723714) (.n 1 16 (.l 22861753005 45857723730) (.n 6 8 .r (.n 27 8 (.l 134217821 57288600482)
 (.n 3 536870912 (.l 22861753013 45857723722) (.n 3 2147483648 (.l 22861753013 45857723722) (.n 3 8589934592 .r
 (.n 31 8 (.l 2818572381 57288600482) (.n 3 134217986 (.l 22861753013 45857723658) (.n 27 32 (.l 134217845
 57288600458) (.n 31 32 (.l 2818572405 57288600458) (.n 35 11408506880 .r (.l 22682796119
 46014332840))))))))))))))))))))))))))))))))))))))))))))))))) (.n 4 33554432 (.n 25 21486021249 (.l 22861752981
 45857723754) (.n 25 1342177280 (.l 22861752981 45857723754) (.n 6 134217728 (.l 22951231573 45689951658) (.n
 27 22582132737 (.l 22727535253 45991941482) (.n 27 8388608 (.l 176160789 63174606250) (.n 27 2097152 (.l
 22727535253 45991941482) (.n 27 524288 (.l 178956309 57266231210) (.n 27 131072 (.l 178956309 57266231210) (.n
 27 32768 (.l 22727535253 45991941482) (.n 27 8192 (.l 22727535253 45991941482) (.n 27 2048 (.l 178956309
 63171810730) (.n 27 512 (.l 178956821 57266230698) (.n 27 128 (.l 178956949 57266230634) (.n 29 167772161 (.l
 22190664341 46528812394) (.n 6 536870912 (.l 23085449301 45287298474) (.n 25 536870912 (.l 23130188437
 45320852842) (.n 29 11184768 (.l 17895697045 48676296042) (.n 29 17179869184 (.l 22190664341 46528812394) (.n
 29 4294967296 (.l 22190664341 46528812394) (.n 33 2852126721 (.l 11453246101 57266230634) (.n 25 2147483648
 (.l 25009236629 43710240106) (.n 27 2147483648 (.l 24875018901 43844457834) (.n 31 704643073 (.l 20043180693
 48676296042) (.n 6 2147483648 (.l 24696062037 43139814826) (.n 25 34359738368 (.l 34393292821 11643387882) (.n
 27 34359738368 (.l 34527510549 14327742442) (.n 31 11184768 (.l 20043180693 48676296042) (.n 31 17179869184
 (.l 20043180693 48676296042) (.n 6 8589934592 (.l 31138512981 37502670250) (.n 25 8589934592 (.l 31451687573
 37267789162) (.n 27 8589934592 (.l 31317469845 37402006890) (.n 23 32 (.l 22917677077 42963654122) (.n 23
 2787976 (.l 22917677077 45779431402) (.n 23 536870914 (.l 22917677077 45648008554) (.n 5 33554698 (.l
 68126681813 55924010) (.n 5 536870912 .r (.n 23 134217728 (.l 22917677077 45782226282) (.n 5 134217728 (.l
 67992464085 190141738) (.n 23 34359738368 (.l 22917677077 34373719402) (.n 5 34359738368 .r (.n 23 2147483648
 (.l 22917677077 45108341674) (.n 5 2147483648 .r (.n 23 8589934592 (.l 22917677077 42960858026) (.n 3
 45801799938 (.l 22895307445 45824169290) (.n 35 2852126720 (.l 22895307437 45824169216) (.n 1 45801799936 (.l
 22895307477 45824169218) (.n 25 32 (.l 25713879691 55924064) (.n 5 8589934592 .r (.n 25 2 (.l 22850568215
 45863316392) (.n 1 11184128 (.l 33554461 57271823266) (.n 1 512 (.l 22593316957 45991942050) (.n 1 32 (.l
 44738589 57266231202) (.l 44739117 57266230738)))))))))))))))))))))))))))))))))))))))))))))))))))))
 .r)))))))))))))))) (.n 9 33 (.l 22906491573 45812985162) (.n 7 32 (.l 22906492085 45812984650) (.n 9
 22900899840 (.l 22906491573 45812985162) (.n 9 4194304 (.l 22906491573 45812985162) (.n 9 1048576 (.l
 22906491573 45812985162) (.n 9 262144 (.l 22906491573 45812985162) (.n 9 65536 (.l 22906491573 45812985162)
 (.n 9 16384 (.l 22906491573 45812985162) (.n 9 4096 (.l 22906491573 45812985162) (.n 6 2048 (.l 22906493013
 45812982698) (.n 11 512 (.l 68719472747 3968) (.n 11 128 (.l 68719472747 3968) (.n 18 2048 (.l 68719124587
 351488) (.n 20 2048 (.l 68718076011 1400064) (.n 22 2048 (.l 68713881707 5594368) (.n 24 2048 (.l 68697104491
 22371584) (.n 26 2048 (.l 68629995627 89480448) (.n 28 2048 (.l 68361560171 357915904) (.n 30 2048 (.l
 67287818347 1431657728) (.n 32 2048 (.l 62992851051 5726625024) (.n 34 2048 (.l 45812981867 22906494208) (.n 6
 172032 .r (.n 13 128 (.l 68719296619 16256) (.n 15 128 (.l 68719280235 65408) (.n 15 8192 (.l 68719280235
 62720) (.n 13 512 (.l 68719296619 16256) (.n 15 512 (.l 68719280235 65408) (.n 13 2048 (.l 68719296619 15616)
 (.n 15 2048 (.l 68719280235 64768) (.n 17 8320 (.l 68719214699 262016) (.n 17 512 (.l 68719214699 262016) (.n
 17 2048 (.l 68719214699 261376) (.n 17 32768 (.l 68719214699 251136) (.n 18 8192 (.l 68718952555 521472) (.n
 18 32768 (.l 68718952555 513280) (.n 20 131072 (.l 68717903979 1529088) (.n 20 32768 (.l 68717903979 1561856)
 (.n 20 8192 (.l 68717903979 1570048) (.n 22 131072 (.l 68713709675 5766400) (.n 22 32768 (.l 68713709675
 5766400) (.n 22 8192 (.l 68713709675 5766400) (.n 24 131072 (.l 68696932459 22543616) (.n 24 32768 (.l
 68696932459 22543616) (.n 24 8192 (.l 68696932459 22543616) (.n 26 131072 (.l 68629823595 89652480) (.n 26
 32768 (.l 68629823595 89652480) (.n 26 8192 (.l 68629823595 89652480) (.n 28 131072 (.l 68361388139 358087936)
 (.n 28 32768 (.l 68361388139 358087936) (.n 28 8192 (.l 68361388139 358087936) (.n 34 131072 (.l 45812809835
 22906666240) (.n 34 32768 (.l 45812809835 22906666240) (.n 34 8192 (.l 45812809835 22906666240) (.n 32 8192
 (.l 62992679019 5726797056) (.n 32 131072 (.l 62992679019 5726797056) (.n 32 32768 (.l 62992679019 5726797056)
 (.n 30 8192 (.l 67287646315 1431829760) (.n 30 131072 (.l 67287646315 1431829760) (.n 30 32768 (.l 67287646315
 1431829760)
 .r)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c1 : chk [D2, D3, D4, D5, D12, D18, D19, D24, D50, D78] D1 t1 = true := by decide +kernel

theorem g1 : Good D1 := fun a ha => chk_sound a [D2, D3, D4, D5, D12, D18, D19, D24, D50, D78] (refs_cons g2 (refs_cons g3 (refs_cons g4 (refs_cons g5 (refs_cons g12 (refs_cons g18 (refs_cons g19 (refs_cons g24 (refs_cons g50 (refs_cons g78 refs_nil)))))))))) t1 D1 c1 (by decide) ha

set_option maxRecDepth 100000 in
def t_root : Nd :=
  (.n 1 1 (.l 3 68719476732) (.n 3 5 (.l 13 68719476722) (.n 4 17179869189 (.l 22906491925 45812984746) (.n 4
 4294967296 (.l 21474836501 46528812906) (.n 4 1073741824 (.l 22548578325 45991941994) (.n 4 268435456 (.l
 22817013781 45857724266) (.n 4 67108864 (.l 22884122645 45824169834) (.n 4 16777216 (.l 22900899861
 45815781226) (.n 4 4194304 (.l 22905094165 45813684074) (.n 4 1048576 (.l 22906142741 45813159786) (.n 4
 262144 (.l 22906404885 45813028714) (.n 4 65536 (.l 22906470421 45812995946) (.n 4 16384 (.l 22906486805
 45812984682) (.n 5 21 (.l 53 68719476682) (.n 6 21 (.l 22906491989 45812984746) (.n 6 17179869184 (.l
 22906491989 45812984746) (.n 6 4294967296 (.l 21474836565 46528812970) (.n 6 1073741824 (.l 22548578389
 45991942058) (.n 6 268435456 (.l 22817013845 45857724330) (.n 6 67108864 (.l 22884122709 45824169898) (.n 6
 16777216 (.l 22900899925 45815781290) (.n 6 4194304 (.l 22905094229 45813684138) (.n 6 1048576 (.l 22906142805
 45813159850) (.n 6 262144 (.l 22906404949 45813028778) (.n 6 65536 (.l 22906470485 45812996010) (.n 6 16384
 (.l 22906491989 45812984746) (.n 6 4096 (.l 22906491989 45812984746) (.n 6 1024 (.l 22906491989 45812984746)
 (.n 7 85 (.l 213 68719476522) (.n 9 340 (.l 68719475883 852) (.n 11 1344 (.l 68719473323 3408) (.n 11 16 (.l
 68719473323 3412) (.n 11 4 (.l 68719473323 3412) (.n 12 1344 (.l 22906497707 5456) (.n 12 128 (.l 45812984427
 5504) (.n 13 5456 (.l 68719463083 13652) (.n 13 4 (.l 68719463083 13652) (.n 14 5376 (.l 68719454975 21760)
 (.n 14 64 (.l 22906514091 21840) (.n 14 128 (.l 45812984427 21888) (.n 15 21840 (.l 68719422123 54612) (.n 15
 4 (.l 68719422123 54612) (.n 16 21760 (.l 68719389439 87296) (.n 16 64 (.l 22906579627 87376) (.n 16 128 (.l
 45812984427 87424) (.n 17 87376 (.l 68719258283 218452) (.n 17 4 (.l 68719258283 218452) (.n 18 87376 (.l
 22906841771 349524) (.n 18 4 (.l 22906841771 349524) (.n 18 128 (.l 45812984427 349568) (.n 19 349520 (.l
 68718602923 873812) (.n 19 4 (.l 68718602923 873812) (.n 20 349520 (.l 22907890347 1398100) (.n 20 4 (.l
 22907890347 1398100) (.n 20 128 (.l 45812984427 1398144) (.n 21 1398096 (.l 68715981483 3495252) (.n 21 4 (.l
 68715981483 3495252) (.n 22 1398096 (.l 22912084651 5592404) (.n 22 4 (.l 22912084651 5592404) (.n 22 128 (.l
 45812984427 5592448) (.n 23 5592400 (.l 68705495723 13981012) (.n 23 4 (.l 68705495723 13981012) (.n 24
 5592400 (.l 22928861867 22369620) (.n 24 4 (.l 22928861867 22369620) (.n 24 128 (.l 45812984427 22369664) (.n
 25 22369616 (.l 68663552683 55924052) (.n 25 4 (.l 68663552683 55924052) (.n 26 22369616 (.l 22995970731
 89478484) (.n 26 4 (.l 22995970731 89478484) (.n 26 128 (.l 45812984427 89478528) (.n 27 89478480 (.l
 68495780523 223696212) (.n 27 4 (.l 68495780523 223696212) (.n 28 89478480 (.l 23264406187 357913940) (.n 28 4
 (.l 23264406187 357913940) (.n 28 128 (.l 45812984427 357913984) (.n 29 357913936 (.l 67824691883 894784852)
 (.n 29 4 (.l 67824691883 894784852) (.n 30 357913936 (.l 24338148011 1431655764) (.n 30 4 (.l 24338148011
 1431655764) (.n 30 128 (.l 45812984427 1431655808) (.n 31 1431655760 (.l 65140337323 3579139412) (.n 31 4 (.l
 65140337323 3579139412) (.n 32 1431655680 (.l 62992853759 5726622976) (.n 32 64 (.l 28633115307 5726623056)
 (.n 32 16 (.l 28633115307 5726623060) (.n 32 4 (.l 28633115307 5726623060) (.n 32 128 (.l 45812984427
 5726623104) (.n 33 5726623040 (.l 54402919083 14316557648) (.n 35 22906492160 (.l 11453246207 57266230528) (.n
 1 17179869184 (.l 22906491907 45812984828)
 .r))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c_root : chk [D1] D0 t_root = true := by decide +kernel

theorem g_root : Good D0 := fun a ha => chk_sound a [D1] (refs_cons g1 refs_nil) t_root D0 c_root (by decide) ha

theorem main (M : List (List ℕ)) (hl : M.length = 36)
    (hM : ∀ v : ℕ, v < 36 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 36 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  classical
  have needy_lt : ∀ v ∈ needy, v < 36 := by decide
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
  have succ : ∀ S : ℕ, Works a S → ∀ v, v < 36 → S.testBit v = true →
      ∃ w ∈ M.getD v [], S.testBit w = true := by
    intro S hS v hv hvS
    rcases hS v hv hvS with ⟨w, hw, hwS⟩ | ⟨hn, haS⟩
    · exact ⟨w, (hM v hv).1 w hw, hwS⟩
    · exact ⟨a v, (ha_mem v hn).1, haS⟩
  let sP : ℕ → ℕ := fun v => if h : ∃ w ∈ M.getD v [], P.testBit w = true then h.choose else 0
  let sQ : ℕ → ℕ := fun v => if h : ∃ w ∈ M.getD v [], Q.testBit w = true then h.choose else 0
  let p : ℕ → ℕ := fun m => Nat.rec 0 (fun _ x => sP x) m
  let q : ℕ → ℕ := fun m => Nat.rec 8 (fun _ x => sQ x) m
  have hpP : ∀ m, p m < 36 ∧ P.testBit (p m) = true := by
    intro m
    induction m with
    | zero => exact ⟨(by decide : 0 < 36), h3⟩
    | succ m ih =>
      have h := succ P hP (p m) ih.1 ih.2
      show sP (p m) < 36 ∧ P.testBit (sP (p m)) = true
      simp only [sP, dif_pos h]
      exact ⟨((hM (p m) ih.1).2.1 _ h.choose_spec.1).1, h.choose_spec.2⟩
  have hqQ : ∀ m, q m < 36 ∧ Q.testBit (q m) = true := by
    intro m
    induction m with
    | zero => exact ⟨(by decide : 8 < 36), h7⟩
    | succ m ih =>
      have h := succ Q hQ (q m) ih.1 ih.2
      show sQ (q m) < 36 ∧ Q.testBit (sQ (q m)) = true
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

end PEqualNP.Outside.L_lib_31080

theorem PEqualNP.Outside.L_lib_31080 : (
  let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [20, 21], [21, 22], [22, 23], [23, 24], [24, 25], [25, 26], [26, 27], [27, 28], [28, 29], [29, 30], [30, 31], [31, 32], [32, 33], [33, 34], [34, 35], [0, 35], [0, 1]]
  ∀ M : List (List ℕ), M.length = 36 →
    (∀ v : ℕ, v < 36 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 36 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 8 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hl hM
  exact PEqualNP.Outside.L_lib_31080.main M hl hM
