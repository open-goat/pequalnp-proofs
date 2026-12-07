import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30952

def NN : List (List ℕ) := [[1, 13], [14, 15], [16, 17], [4, 18], [5, 19], [6, 7], [20, 21], [8, 9], [9, 24], [10, 25], [11, 12], [0, 12], [0, 1], [1, 2], [2, 3, 15], [2, 3], [3, 4, 17], [3, 4], [4, 5], [5, 6], [7, 8, 21, 22], [7, 8, 22, 23], [7, 8, 23], [7, 8], [9, 10], [10, 11]]

def needy : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 23, 24, 25]

inductive Nd where
  | l : ℕ → ℕ → Nd
  | n : ℕ → ℕ → Nd → Nd → Nd
  | r : Nd

def NNL : List (ℕ × List ℕ) := [(0, [1, 13]), (1, [14, 15]), (2, [16, 17]), (3, [4, 18]), (4, [5, 19]), (5, [6, 7]), (6, [20, 21]), (7, [8, 9]), (8, [9, 24]), (9, [10, 25]), (10, [11, 12]), (11, [0, 12]), (12, [0, 1]), (13, [1, 2]), (14, [2, 3, 15]), (15, [2, 3]), (16, [3, 4, 17]), (17, [3, 4]), (18, [4, 5]), (19, [5, 6]), (20, [7, 8, 21, 22]), (21, [7, 8, 22, 23]), (22, [7, 8, 23]), (23, [7, 8]), (24, [9, 10]), (25, [10, 11])]

def D0 : List ℕ := [67100668, 67059709, 66912251, 66846695, 66584527, 67108639, 63963071, 67107967, 50330879, 33552895, 67101695, 67102718, 67104764, 67100665, 67059699, 67076083, 66912231, 66977767, 66846671, 66584479, 59768447, 52428415, 54525567, 58719871, 50330111, 33551359]

def F : ℕ := 67108863

theorem NNL_mem : ∀ v, v < 26 → (v, NN.getD v []) ∈ NNL := by decide +kernel

def relOK (dom : List ℕ) (S : ℕ) : Bool :=
  NNL.all (fun c => !S.testBit c.1 || c.2.any (fun w => S.testBit w) ||
    (needy.contains c.1 && (dom.getD c.1 0 &&& S) == dom.getD c.1 0))

def leafOK (dom : List ℕ) (P Q : ℕ) : Bool :=
  relOK dom P && relOK dom Q && P.testBit 0 && Q.testBit 7 && (P &&& Q) == 0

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
  ∀ v, v < 26 → S.testBit v = true →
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

theorem needy_lt0 : ∀ v ∈ needy, v < 26 := by decide

def Good (dom : List ℕ) : Prop :=
  ∀ a : ℕ → ℕ, (∀ v ∈ needy, (dom.getD v 0).testBit (a v) = true) →
    ∃ P Q : ℕ, Works a P ∧ Works a Q ∧
      P.testBit 0 = true ∧ Q.testBit 7 = true ∧ (P &&& Q) = 0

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
    chk refs dom t = true → dom.length = 26 → (∀ v ∈ needy, (dom.getD v 0).testBit (a v) = true) →
    ∃ P Q : ℕ, Works a P ∧ Works a Q ∧
      P.testBit 0 = true ∧ Q.testBit 7 = true ∧ (P &&& Q) = 0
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

theorem D0spec : ∀ v, v < 26 → ∀ w, w < 26 →
    (D0.getD v 0).testBit w = (decide (w ≠ v) && !((NN.getD v []).contains w)) := by decide +kernel


def D2 : List ℕ := [F, F, F, F, F, F, F, F, F, F, F, 48868052, F, F, 0, F, 0, F, F, 2727956, 0, 0, 0, F, F, F]

set_option maxRecDepth 100000 in
def t2 : Nd :=
  (.n 11 64 (.l 19510549 47467242) (.l 18109803 48867988))

set_option maxRecDepth 100000 in
theorem c2 : chk [] D2 t2 = true := by decide +kernel

theorem g2 : Good D2 := fun a ha => chk_sound a [] refs_nil t2 D2 c2 (by decide) ha

def D4 : List ℕ := [F, F, F, F, 16009176, 33564705, F, F, F, F, 1288, F, F, F, 0, 49256178, 0, F, F, F, 0, 0, 0, F, F, F]

set_option maxRecDepth 100000 in
def t4 : Nd :=
  (.n 15 33554432 (.l 33601539 31720872) (.n 15 524320 (.l 34125859 16009176) (.n 15 262144 (.l 18425181
 48536226) (.n 15 131072 (.l 33892909 32150994) (.l 33957933 15308498)))))

set_option maxRecDepth 100000 in
theorem c4 : chk [] D4 t4 = true := by decide +kernel

theorem g4 : Good D4 := fun a ha => chk_sound a [] refs_nil t4 D4 c4 (by decide) ha

def D3 : List ℕ := [F, F, F, F, 16009178, 33556513, F, F, F, F, 1290, 48908988, 15530156, F, 0, 49264370, 0, F, F, F, 0, 0, 0, F, F, F]

set_option maxRecDepth 100000 in
def t3 : Nd :=
  (.n 12 8192 (.l 33835051 32060884) (.n 15 8192 (.l 17872195 48908988) (.n 12 524288 (.l 33646647 16258752) (.n
 12 16388 (.l 33859627 32069076) (.n 4 2 (.l 90135 32284136) (.n 10 2 (.l 18441559 48536232) .r))))))

set_option maxRecDepth 100000 in
theorem c3 : chk [D4] D3 t3 = true := by decide +kernel

theorem g3 : Good D3 := fun a ha => chk_sound a [D4] (refs_cons g4 refs_nil) t3 D3 c3 (by decide) ha

def D5 : List ℕ := [F, F, F, F, F, 33843755, F, F, F, F, F, F, 32110044, F, 0, 33589763, 0, F, F, F, 0, 0, 0, F, F, F]

set_option maxRecDepth 100000 in
def t5 : Nd :=
  (.n 12 557060 (.l 33843755 32085460) (.l 33589763 32077276))

set_option maxRecDepth 100000 in
theorem c5 : chk [] D5 t5 = true := by decide +kernel

theorem g5 : Good D5 := fun a ha => chk_sound a [] refs_nil t5 D5 c5 (by decide) ha

def D8 : List ℕ := [F, F, F, F, F, F, F, F, F, F, F, 47196800, 48249536, 46148288, 0, F, 0, F, F, 50146206, 0, 0, 0, F, F, F]

set_option maxRecDepth 100000 in
def t8 : Nd :=
  (.n 19 2 (.l 868379 48249536) (.n 19 262144 (.l 868379 48249536) (.n 19 8 (.l 868379 48249536) (.n 19 2097408
 (.l 19485975 47196864) (.l 19158379 47786644)))))

set_option maxRecDepth 100000 in
theorem c8 : chk [] D8 t8 = true := by decide +kernel

theorem g8 : Good D8 := fun a ha => chk_sound a [] refs_nil t8 D8 c8 (by decide) ha

def D7 : List ℕ := [F, F, F, 39922348, 32593371, F, F, F, F, F, F, 33565316, 48820876, 50293752, 0, 516147, 0, 16384487, 860173, 524314, 0, 0, 0, 13975659, F, F]

set_option maxRecDepth 100000 in
def t7 : Nd :=
  (.n 15 16 (.l 18404691 40184492) (.n 15 262144 (.l 18666835 39922348) (.n 15 65536 (.l 18470227 40250028) (.n
 15 131072 (.l 18535763 40184492) (.n 18 524288 (.l 18634059 48310964) (.n 15 32 (.l 335885 48815778) (.n 12
 524288 (.l 57347 48832212) (.n 17 15728800 (.l 540699 49524388) (.n 17 256 (.l 13975659 35827588) (.n 17 64
 (.l 17323291 48409284) (.n 4 5243008 (.l 19682667 47262356) (.n 4 2097152 (.l 18109803 48310932) (.n 4 8388608
 (.l 18634091 48310932) (.n 17 524288 (.l 17913179 48933540) (.n 12 8 (.l 57347 48832220) (.n 12 16384 (.l
 172039 48847576) (.n 12 32768 (.l 155655 48863960) (.n 12 4 (.l 57347 48831188) (.n 13 5243264 (.l 542747
 49297280) (.n 11 4 (.l 17888579 48827060) (.n 13 64 .r (.n 13 278568 (.l 18519383 48589480) (.n 13 589840 (.l
 147463 48839376) (.l 18437463 48638632))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c7 : chk [D8] D7 t7 = true := by decide +kernel

theorem g7 : Good D7 := fun a ha => chk_sound a [D8] (refs_cons g8 refs_nil) t7 D7 c7 (by decide) ha

def D6 : List ℕ := [F, F, F, 39922348, 32593371, F, F, F, F, F, F, 33565316, 48820876, 50293752, 0, 1040435, 0, 16384487, 860173, 524314, 0, 0, 0, 13975659, F, F]

set_option maxRecDepth 100000 in
def t6 : Nd :=
  (.n 15 524288 (.l 26793283 39922356) .r)

set_option maxRecDepth 100000 in
theorem c6 : chk [D7] D6 t6 = true := by decide +kernel

theorem g6 : Good D6 := fun a ha => chk_sound a [D7] (refs_cons g7 refs_nil) t6 D6 c6 (by decide) ha

def D10 : List ℕ := [F, F, F, 39922348, 16848153, F, F, F, F, F, F, 34089604, 48820876, 50293752, 0, 516147, 0, 16384487, 860173, 524314, 0, 0, 0, 13975659, F, F]

set_option maxRecDepth 100000 in
def t10 : Nd :=
  (.n 11 524288 (.l 16889117 48761536) .r)

set_option maxRecDepth 100000 in
theorem c10 : chk [D7] D10 t10 = true := by decide +kernel

theorem g10 : Good D10 := fun a ha => chk_sound a [D7] (refs_cons g7 refs_nil) t10 D10 c10 (by decide) ha

def D9 : List ℕ := [F, F, F, 39922348, 48355034, 927789, F, F, F, F, F, 34089604, 48820876, 50293752, 0, 114706, 0, 16384487, 860173, 524314, 0, 0, 0, 13975659, F, F]

set_option maxRecDepth 100000 in
def t9 : Nd :=
  (.n 4 8 .r (.l 927789 48355026))

set_option maxRecDepth 100000 in
theorem c9 : chk [D10] D9 t9 = true := by decide +kernel

theorem g9 : Good D9 := fun a ha => chk_sound a [D10] (refs_cons g10 refs_nil) t9 D9 c9 (by decide) ha

def D13 : List ℕ := [F, F, F, 548907, 15729112, 532513, F, F, F, F, 18613611, 34081408, 22017468, 49429440, 0, 1026611, 0, F, 4991626, 33297802, 0, 0, 0, 8659051, F, F]

set_option maxRecDepth 100000 in
def t13 : Nd :=
  (.n 4 8 (.l 17134619 48761792) (.n 4 4194560 (.l 22132053 44845738) (.n 4 1048576 (.l 17937749 49040042) (.n 4
 64 (.l 17937749 49040042) (.n 13 1048896 (.l 17839425 49105578) (.n 13 131072 (.l 925737 48323222) (.n 13
 2097152 (.l 18887937 47712960) (.n 13 4194304 (.l 20985089 44911274) (.n 13 8388608 (.l 25179393 40716970) (.n
 18 8192 (.l 389133 65538976) (.n 10 262144 (.l 553003 49546896) (.n 15 2048 (.l 598069 48290754) (.n 12 8192
 (.l 33539455 33569408) (.n 15 512 (.l 600117 48289410) (.n 15 131072 (.l 34433581 31626706) (.n 15 65552 (.l
 927789 31577554) (.n 10 8 (.l 831523 49284824) (.n 12 196632 (.l 18654563 48454296) (.n 12 4 (.l 845867
 31528404) (.n 12 16384 (.l 34384427 31544724) (.n 12 32768 (.l 34368043 31561108) (.n 12 262144 (.l 18376043
 48503440) (.n 18 2560 (.l 33892877 31987168) (.n 19 14680192 (.l 18117995 48761472) (.n 23 32 (.l 10559605
 22828426) (.n 10 32 (.l 14528607 18875808) (.n 12 32 (.l 18638171 48241312) (.n 19 262154 (.l 17921397
 49056394) (.l 10772587 22549888)))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c13 : chk [] D13 t13 = true := by decide +kernel

theorem g13 : Good D13 := fun a ha => chk_sound a [] refs_nil t13 D13 c13 (by decide) ha

def D12 : List ℕ := [F, F, F, 8232, 15729112, 532513, F, F, F, F, 18613611, 34089604, 4780172, 49425344, 0, 1024051, 0, 16384487, 794632, 524298, 0, 0, 0, 8650859, F, F]

set_option maxRecDepth 100000 in
def t12 : Nd :=
  (.n 11 524288 .r .r)

set_option maxRecDepth 100000 in
theorem c12 : chk [D13, D6] D12 t12 = true := by decide +kernel

theorem g12 : Good D12 := fun a ha => chk_sound a [D13, D6] (refs_cons g13 (refs_cons g6 refs_nil)) t12 D12 c12 (by decide) ha

def D11 : List ℕ := [F, F, F, 8232, 14680272, 524321, F, F, F, F, 18351435, 34089604, 4780172, 49425344, 0, 565282, 0, 16384487, 794636, 524298, 0, 0, 0, 8650859, F, F]

set_option maxRecDepth 100000 in
def t11 : Nd :=
  (.n 10 8 (.l 571427 31475160) (.n 12 8192 (.l 804907 48314068) (.n 12 16392 (.l 18523479 48585384) (.n 12
 32768 (.l 18441559 48536232) (.n 15 8192 (.l 57347 49093332) (.n 18 4 (.l 335885 48798434) .r))))))

set_option maxRecDepth 100000 in
theorem c11 : chk [D12] D11 t11 = true := by decide +kernel

theorem g11 : Good D11 := fun a ha => chk_sound a [D12] (refs_cons g12 refs_nil) t11 D11 c11 (by decide) ha

def D14 : List ℕ := [F, F, F, 39922348, 16848153, F, F, F, F, F, F, 34089604, 48820876, 50293752, 0, 1040435, 0, 16384487, 335885, 524314, 0, 0, 0, 13975659, F, F]

set_option maxRecDepth 100000 in
def t14 : Nd :=
  (.n 15 524288 (.l 352269 48798386) .r)

set_option maxRecDepth 100000 in
theorem c14 : chk [D10] D14 t14 = true := by decide +kernel

theorem g14 : Good D14 := fun a ha => chk_sound a [D10] (refs_cons g10 refs_nil) t14 D14 c14 (by decide) ha

def D17 : List ℕ := [F, F, F, 13, F, F, F, F, F, F, 18769279, 48835300, 47184636, 50326520, 0, 240161, 0, F, 34368015, F, 0, 0, 0, F, F, F]

set_option maxRecDepth 100000 in
def t17 : Nd :=
  (.n 15 65536 (.l 139277 36035570) (.n 10 262144 (.l 86031 31721120) (.n 10 32 (.l 86031 31721120) (.n 11 64
 (.l 111629 65014720) (.n 11 524288 (.l 16888845 48761792) (.n 15 131072 (.l 18535763 48573100) (.n 15 32 (.l
 73741 48552610) (.n 15 2048 (.l 73741 49208242) (.n 15 512 (.l 73741 48551586) (.n 18 524288 (.l 18634059
 48310964) (.n 13 32768 (.l 40961 48519850) (.n 10 8 (.l 61443 48498344) (.n 11 4 (.l 16823299 49630124) (.n 12
 131120 (.l 33909263 32118192) (.n 12 65536 (.l 33974799 32052688) (.n 12 262144 (.l 81935 49028048) (.n 12
 16392 (.l 40963 48847836) (.n 12 32768 (.l 18507095 48601768) (.n 12 4 (.l 57347 48831444) (.n 13 2097536 (.l
 81935 48774096) (.n 13 14286928 (.l 81935 47856336) (.l 18519383 48589480))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c17 : chk [] D17 t17 = true := by decide +kernel

theorem g17 : Good D17 := fun a ha => chk_sound a [] refs_nil t17 D17 c17 (by decide) ha

def D16 : List ℕ := [F, F, F, 548878, 15991258, 535093, F, F, F, F, 18613611, 34089668, 1044668, 50326520, 0, 1026609, 0, 16646630, 797188, 16515466, 0, 0, 0, 8650859, F, F]

set_option maxRecDepth 100000 in
def t16 : Nd :=
  (.n 3 8192 (.n 13 8 (.l 24585 49191926) (.n 13 65536 (.l 73737 36068342) (.n 13 131072 (.l 172041 48585654)
 (.n 13 16384 (.l 24585 61250486) (.n 13 32768 (.l 40969 65428406) (.n 11 64 (.l 111629 65014720) (.n 11 524288
 (.l 16888845 48761792) (.n 15 524288 (.l 18404675 48573100) (.n 15 32 (.l 73741 48552610) (.n 15 262144 (.l
 73741 48552610) (.n 15 65552 (.l 18470227 48638636) (.n 15 131072 (.l 18535763 48573100) (.n 18 524288 (.l
 18650443 48327348) (.n 17 262144 (.l 34056709 31479226) (.n 4 10485888 (.l 18109803 48310932) (.n 4 4194304
 (.l 18109803 48310932) (.n 11 4 (.l 29707 65604308) (.n 17 2 (.l 16995335 50080752) (.n 15 512 (.l 73741
 49339010) (.n 15 2048 (.l 73741 49601186) (.n 12 950324 (.l 90123 49191860) (.n 4 262154 (.l 17126427
 49949668) (.n 12 65536 (.l 24587 48831188) (.n 12 16392 (.l 40963 48847580) (.n 13 32 (.l 18437463 48245408)
 (.n 13 524288 (.l 17913175 48769696) (.n 13 262144 (.l 18437463 48507552) (.n 13 2097152 (.l 18437463
 48245376) (.n 13 1048576 (.l 19486039 47196800) (.n 13 256 (.l 13975659 35666816) (.n 17 2097152 (.l 18175339
 48376452) (.n 17 8388608 (.l 18175339 48376452) (.n 17 4194304 (.l 18175339 48376452) (.n 17 160 (.l 18437467
 48376484) (.n 13 16 (.l 18568519 48245424) .r))))))))))))))))))))))))))))))))))) (.n 3 4 (.n 15 786448 (.l
 73741 36625362) .r) (.n 4 262144 (.l 401429 36264682) (.n 5 8212 (.l 73781 19552202) (.n 5 2560 (.l 33630773
 19584458) (.n 13 524320 (.l 532513 15849438) (.n 13 262144 (.l 794657 15849438) (.n 17 524320 (.l 729125
 32790490) (.n 17 262144 (.l 991269 32528346) (.n 13 16 (.l 532529 49437638) (.n 13 65536 (.l 598065 32692166)
 (.n 13 8 (.l 794665 49503174) (.n 13 16384 (.l 811049 66296774) (.n 13 32768 (.l 827433 66280390) (.n 11 64
 (.l 17413173 48237504) (.n 11 4 (.l 18380107 48302772) (.n 4 2 (.l 86039 67021800) (.n 18 4 (.l 348175
 49949680) (.n 11 8192 (.l 18371915 48310964) .r)))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c16 : chk [D8, D17, D13] D16 t16 = true := by decide +kernel

theorem g16 : Good D16 := fun a ha => chk_sound a [D8, D17, D13] (refs_cons g8 (refs_cons g17 (refs_cons g13 refs_nil))) t16 D16 c16 (by decide) ha

def D15 : List ℕ := [F, F, F, 548878, 15991258, 532533, F, F, F, F, 18613611, 34089668, 1044668, 50326520, 0, 34581041, 0, 16646630, 34351620, 16515466, 0, 0, 0, 8650859, F, F]

set_option maxRecDepth 100000 in
def t15 : Nd :=
  (.n 15 33556480 (.l 598077 48290754) (.n 18 33556480 (.l 598069 49732554) .r))

set_option maxRecDepth 100000 in
theorem c15 : chk [D16] D15 t15 = true := by decide +kernel

theorem g15 : Good D15 := fun a ha => chk_sound a [D16] (refs_cons g16 refs_nil) t15 D15 c15 (by decide) ha

def D1 : List ℕ := [F, F, F, 66846703, 15991258, 67108671, F, F, 50331135, 33553407, 33818282, 67104766, 67108860, 16771576, 0, 67108851, 0, 16646626, 67108815, 16516490, 0, 0, 0, 8651883, 31740330, 67105791]

set_option maxRecDepth 100000 in
def t1 : Nd :=
  (.n 19 1024 (.l 34155541 31904170) (.n 24 8388608 (.l 31007061 35936938) (.n 24 4096 (.l 18430293 44484266)
 (.n 24 2097152 (.l 32055637 284330) (.n 23 1024 (.l 12135509 21418410) (.n 24 4194304 (.l 31007061 2381482)
 (.n 8 128 (.l 67108479 384) (.n 9 128 (.l 67108223 640) (.n 9 4194304 (.l 62913919 4194944) (.n 9 8388608 (.l
 58719615 8389248) (.n 9 2097152 (.l 65011071 2097792) (.n 9 1048576 (.l 66059647 1049216) (.n 9 32 (.l
 31225179 2097824) (.n 9 262144 (.l 30963035 2359968) (.n 9 8 (.l 31028567 2392744) (.n 9 16384 (.l 31044951
 2376360) (.n 9 32768 (.l 31028567 2392744) (.n 9 65536 (.l 31094103 2425512) (.n 9 131072 (.l 31028567
 2491048) (.n 9 2 (.l 31012181 2376362) (.n 9 4096 (.l 31010133 2380458) (.n 9 256 (.l 31323263 2098048) (.n 9
 16777216 (.l 50331007 16777856) (.n 10 128 (.l 14545023 18875776) (.n 10 512 (.l 14545023 35653248) (.n 10
 33554432 (.l 13918315 35653504) (.n 11 16778624 (.l 14545023 18877824) (.n 11 2097664 (.l 31454591 35654272)
 (.n 11 5242880 (.l 28308863 38800000) (.n 11 41943072 (.l 22623573 44321450) (.n 11 262144 (.l 31012181
 35932842) (.n 11 8 (.l 31012181 35965610) (.n 11 16384 (.l 31044951 35932840) (.n 11 32768 (.l 31028567
 35949224) (.n 11 65536 (.l 31094103 35981992) (.n 11 131072 (.l 31028567 36047528) (.n 11 2 (.l 31012181
 35965610) (.n 3 16387 (.l 30496011 36350676) (.n 3 4096 (.l 30496011 36350676) (.n 3 1024 (.l 30496011
 36350676) (.n 3 16777216 (.l 30496011 36350676) (.n 3 65536 (.l 30496011 36350676) (.n 3 131072 (.l 30561547
 36285140) (.n 3 256 (.l 30496011 36350676) (.n 3 4194304 (.l 30496011 36350676) (.n 3 8388608 (.l 30496011
 36350676) (.n 3 1048576 (.l 30496011 36350676) (.n 3 2097152 (.l 23155979 35302100) (.n 3 32768 (.l 30512395
 36334292) (.n 5 278539 (.l 278571 32222676) (.n 5 4096 (.l 17060907 48999380) (.n 5 32768 (.l 294955 32075220)
 (.n 5 1024 (.l 17060907 48999380) (.n 5 16777216 (.l 17060907 48999380) (.n 5 65536 (.l 360491 32140756) (.n 5
 131072 (.l 426027 32075220) (.n 5 8388608 (.l 26498347 40610516) (.n 5 4194304 (.l 22304043 44804820) (.n 5
 1048576 (.l 18109739 48999124) (.n 5 256 (.l 30692651 36285140) (.n 5 2097152 (.l 23418155 35302100) (.n 15
 21507 (.l 30463235 36317908) (.n 15 16777216 (.l 16815107 35613692) (.n 15 256 (.l 17880323 44968700) (.n 15
 1048576 (.l 30463235 36317908) (.n 15 2097152 (.l 34155061 27317698) (.n 15 4194304 (.l 22074627 44968700) (.n
 15 8388608 (.l 27317507 39398100) (.n 18 16395 (.l 30758155 36350676) (.n 18 4096 (.l 30758155 36350676) (.n
 18 32768 (.l 30774539 36334292) (.n 18 1024 (.l 30758155 36350676) (.n 18 16777216 (.l 30758155 36350676) (.n
 18 65536 (.l 30758155 36350676) (.n 18 131072 (.l 30823691 36285140) (.n 18 256 (.l 18175243 44739316) (.n 18
 4194304 (.l 34155061 31741322) (.n 18 8388608 (.l 27612427 39496404) (.n 18 1048576 (.l 30758155 36350676) (.n
 18 2097152 (.l 34155061 19158474) (.n 24 128 (.l 50331263 16777600) (.n 3 192 (.l 34155061 18896330) (.n 12
 18875776 (.l 34155061 32511424) (.n 12 46139904 (.l 20964735 46144128) (.n 12 64 (.l 34155061 31462848) (.n 12
 1048576 (.l 32499071 34609792) (.n 15 128 (.l 34155061 18929090) (.n 15 64 (.l 34155061 18929090) (.n 18 192
 (.l 34155061 19322314) (.n 25 14680704 (.l 18873727 48235136) (.n 25 16777472 (.l 14510207 52429696) (.n 25
 1048576 (.l 32505215 34603648) (.n 25 262144 (.l 18427221 48681642) (.n 25 8 (.l 18427221 48681642) (.n 25
 16384 (.l 18459989 48648874) (.n 25 32768 (.l 18443605 48665258) (.n 25 131072 (.l 18435415 48661160) (.n 25 2
 (.l 18427221 48681642) (.n 25 4096 (.l 18427221 48681642) (.n 3 33557024 (.n 4 262144 (.l 335893 36200426) (.n
 10 262144 (.l 18720085 48257706) (.n 19 262144 (.l 860181 41049002) (.n 13 32768 (.n 4 8 (.l 40985 50289638)
 (.n 5 33565184 (.l 33860137 32069078) (.n 5 524288 (.l 827433 66149334) (.n 15 8192 (.l 40961 48519850) (.n 15
 33556480 (.l 33597441 31806902) (.n 15 512 (.l 33597953 31806902) (.n 18 33556992 (.l 33860105 32069078) (.n
 18 524288 (.l 73781 49208266) (.n 11 524352 (.l 17151245 48761568) (.n 11 16 (.l 18183503 48761520) (.n 15
 131120 (.l 335885 48421810) (.l 18732371 48376492)))))))))))) (.n 11 64 (.n 5 16 (.l 372797 48238272) (.n 5
 524288 (.l 897069 48238272) (.n 18 8196 (.l 17118221 48237536) (.n 15 8192 (.l 30471427 36637436) (.n 18
 524288 (.l 33630773 32429514) (.n 12 524288 (.l 33843723 31987136) (.n 12 131072 (.l 33843723 32118224) (.n 12
 8192 (.l 33835531 32060884) (.n 12 65536 (.l 33843723 32183760) (.n 12 4 (.l 33843723 32052692) (.n 12 32768
 (.l 33843723 32085460) (.n 15 33556480 (.l 33597443 14964728) (.n 15 512 (.l 33597955 31741432) (.n 15 655376
 (.l 33892877 32167410) (.n 15 65536 (.l 33958413 31561138) (.n 15 262144 (.l 33630765 32298450) (.l 33892877
 31512034))))))))))))))))) (.n 19 4194688 (.l 10764395 22785428) (.n 19 2097152 .r (.n 9 64 (.l 60779803
 6292160) (.n 19 1048576 (.l 19158379 47950484) (.n 19 8388608 (.l 18109803 48999060) (.n 10 32 (.l 34433567
 24118688) (.n 12 262176 (.l 26821979 40114848) (.n 24 32 (.l 34602527 32506336) (.n 12 16 (.l 34433551
 32511408) (.n 12 65536 (.l 34499087 32576944) (.n 12 131072 (.l 34433551 32642480) (.n 25 64 (.l 17397023
 48235200) (.n 5 2048 (.n 13 262184 (.l 272425 49927894) (.n 13 65536 (.l 337961 66737622) (.n 13 131072 (.l
 403497 66672086) (.n 13 16384 (.l 288809 33199574) (.n 13 524288 (.l 534561 49567706) (.n 17 262176 (.l 469029
 48781018) (.n 13 16 (.l 10289 33183174) (.n 11 8192 (.l 868383 49294272) (.n 15 8192 .r (.n 12 8192 (.l
 33966123 15284180) (.n 12 524288 (.l 354351 15210448) (.n 12 32772 (.l 419883 32085460) (.n 4 2 (.l 237591
 49044456) (.n 10 2 (.l 18457943 48519848) (.n 15 2048 .r .r))))))))))))))) (.n 3 2048 (.l 34153013 32529802)
 (.n 15 2048 (.l 34169397 24157570) (.n 18 2048 (.l 34153013 32792010) (.n 17 262144 (.n 5 524288 (.l 1026085
 66082778) (.n 5 33554432 (.l 34023461 15226586) (.n 5 512 (.l 34023973 32003546) (.n 18 8196 (.l 401413
 49830618) (.l 73781 50255562))))) (.n 3 512 (.n 5 532500 (.l 630837 48257674) (.n 13 8 (.l 33860137 32069078)
 (.n 13 65536 (.l 33925673 32134614) (.n 13 131072 (.l 33729033 33117654) (.n 13 16384 (.l 33843753 33199574)
 (.n 13 32 (.l 33565217 33117654) (.n 13 262144 (.l 33827361 33117654) (.n 13 524288 (.l 34089505 32855514) (.n
 15 33554432 .r (.n 17 524320 (.l 34318885 32789978) (.n 13 16 (.l 34089521 32724422) (.n 15 131072 (.l
 33892909 33215954) (.n 11 8192 (.l 544795 32517568) (.n 15 8192 (.l 46083 65604572) (.n 12 8192 (.l 33573387
 31798708) (.n 12 524288 (.l 33581627 31987136) (.n 12 32772 (.l 33581579 32085460) (.n 10 2 (.l 18457943
 48519848) (.n 15 544 (.l 18425181 48536226) (.l 33696269 32363954)))))))))))))))))))) (.n 5 512 (.n 3 33554432
 (.l 633397 66213258) (.n 13 393256 (.l 33958441 24729046) (.n 13 65536 (.l 33892905 24794582) (.n 13 16384 (.l
 33843753 33199574) (.n 13 524288 (.l 34089505 32789978) (.n 18 524288 (.l 33630773 32429514) (.n 15 524288 (.l
 33892877 32036306) (.n 15 32 (.l 33892877 33068514) (.n 17 524320 (.l 34318885 32789978) (.n 15 131072 (.l
 33892877 33215922) (.n 15 65552 (.l 33958413 31577586) (.n 13 16 (.l 33565241 33281478) (.n 11 8192 (.l 544795
 32517568) (.n 15 8192 (.l 16823299 48843708) (.n 19 8 (.l 598045 48552610) (.n 11 524304 (.l 17905005
 49072786) (.n 15 262144 (.l 18740563 48368300) .r))))))))))))))))) (.n 15 512 (.l 34154557 31512514) (.n 18
 512 (.l 34154549 31905738) (.n 5 33554432 (.n 13 32 (.l 33564705 15292118) (.n 13 262144 (.l 33957929
 32069078) (.n 13 524288 (.l 34088993 16013274) (.n 13 16392 (.l 33843241 24745430) (.n 13 131072 (.l 33974313
 24745430) (.n 13 65536 (.l 33892393 24810966) (.n 17 524320 (.l 34318373 16013274) (.n 13 16 (.l 33826873
 33183174) (.n 11 8192 (.l 999455 15740864) .r))))))))) (.n 3 33554432 (.l 630837 48257674) (.n 15 33554432 (.l
 598069 40950722) (.n 18 33554432 (.l 598069 48683978) (.n 11 16 (.l 18691405 48237232) (.n 5 524288 (.n 13
 524320 (.l 532513 49306586) (.n 13 262144 (.l 796705 66082266) (.n 17 524320 (.l 761893 49568730) (.n 13 16408
 (.l 548921 32675270) (.n 13 65536 (.l 860201 32691654) (.n 15 131072 (.l 860205 32691650) (.n 4 258 (.n 11
 524288 (.l 17913175 49056424) .r) (.n 4 1048576 (.n 11 524288 (.l 17937685 49040042) .r) (.n 4 2097152 (.n 15
 65552 .r (.n 15 262144 (.l 19191059 47786732) .r)) (.n 4 4194304 (.n 15 65552 .r (.n 15 262144 (.l 21288211
 44641004) .r)) (.n 4 8388608 (.n 15 65552 .r (.n 15 262144 (.l 25482515 40446700) .r)) (.n 4 64 (.n 15 65552
 .r (.n 15 262144 (.l 18142547 48835244) .r)) (.n 15 65536 .r (.n 12 524288 (.n 18 4 (.l 337933 48764608) .r)
 (.n 13 131072 (.n 4 128 (.l 925737 48323222) (.n 18 4 .r .r)) (.n 11 8192 .r (.n 13 256 (.l 16790785 49105582)
 (.n 13 1048576 (.l 17839361 49105582) (.n 13 2097152 (.l 18887937 47008430) (.n 13 4194304 (.l 20985089
 44911278) (.n 13 64 (.l 17839425 49105582) (.n 12 8192 (.l 25150847 41958016) (.n 15 8192 (.l 17888579
 49089196) (.n 10 8 (.n 15 786464 (.l 833571 31475096) (.l 18687309 48274098)) (.n 12 8 (.l 18441559 48503464)
 (.n 12 16384 (.l 18457943 48519848) (.n 18 524288 (.l 18639179 48338612) (.n 4 128 (.l 18114923 48338580)
 .r)))))))))))))))))))))))))))) (.n 11 524288 (.l 77877 48762560) .r))))))))))))))))))))))))))))))))) (.n 9 16
 (.l 31012173 2097840) (.n 11 16 (.l 31012173 35785392) (.n 9 1 (.n 5 512 (.l 283179 65613268) (.n 19 128 (.n
 11 524288 (.l 33027455 34081408) (.n 11 8196 (.l 18109803 48999060) (.n 5 524308 .r (.n 3 524288 (.l 33663029
 15226570) (.l 16856077 49548256))))) (.n 19 8388608 (.n 11 532484 (.l 18109803 48999060) (.l 25802005
 40127210)) (.n 19 4194304 (.n 11 64 (.l 21607701 44321514) (.l 18109803 48999060)) (.n 19 2097152 .r (.n 11 64
 (.l 18724127 48237248) (.n 19 256 (.l 13910123 36417428) (.n 19 1048576 (.l 19158379 47950484) (.n 5 33556480
 (.n 13 262176 (.l 33826849 15292118) (.n 13 524288 (.l 34088993 16013274) (.n 13 8 (.l 33859625 15292118) (.n
 13 131072 (.l 33990697 15292118) (.n 13 16384 (.l 33843241 15308502) (.n 13 32768 (.l 33859625 15292118) (.n
 13 65536 (.l 33925161 15357654) (.n 17 262176 (.l 34056229 15226586) (.n 13 16 (.l 33564721 16504774) (.n 3
 524288 (.l 33663029 15226570) (.n 11 8192 (.l 17650719 49294272) (.n 3 8192 (.l 16806923 49089460) (.n 15
 34474032 (.l 73741 50256882) .r))))))))))))) .r))))))))) (.n 5 33554432 (.l 50615339 15281108) (.n 15 33554432
 (.l 50385923 11414508) (.n 18 33554432 (.l 50680843 11185140)
 .r))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c1 : chk [D2, D3, D5, D4, D6, D9, D11, D12, D14, D15, D17, D16] D1 t1 = true := by decide +kernel

theorem g1 : Good D1 := fun a ha => chk_sound a [D2, D3, D5, D4, D6, D9, D11, D12, D14, D15, D17, D16] (refs_cons g2 (refs_cons g3 (refs_cons g5 (refs_cons g4 (refs_cons g6 (refs_cons g9 (refs_cons g11 (refs_cons g12 (refs_cons g14 (refs_cons g15 (refs_cons g17 (refs_cons g16 refs_nil)))))))))))) t1 D1 c1 (by decide) ha

set_option maxRecDepth 100000 in
def t_root : Nd :=
  (.n 4 73733 (.l 73749 49208234) (.n 4 2048 (.l 75797 31741354) (.n 4 33554432 (.l 33630229 32429482) (.n 4
 16384 (.l 90133 48667562) (.n 4 32768 (.l 106517 48651178) (.n 4 131072 (.l 33778197 32806314) (.n 4 512 (.l
 33630741 31905194) (.n 8 1646677 (.l 5841237 44488362) (.n 8 33556480 (.l 39397717 10933930) (.n 4 16777216
 (.l 50407957 15127978) (.n 8 32768 (.l 5874005 44456618) (.n 8 131072 (.l 50047317 284330) (.n 8 4194304 (.l
 5841237 44489386) (.n 8 8388608 (.l 10035541 40295082) (.n 10 18424149 (.l 26813781 40295082) (.n 4 4096 (.l
 77845 48678570) (.n 10 32768 (.l 18457941 40131242) (.n 10 131072 (.l 18490709 40131242) (.n 10 16384 (.l
 18441557 40278698) (.n 10 2097152 (.l 27862357 34003626) (.n 10 4194304 (.l 22619477 44489386) (.n 10 8388608
 (.l 26813781 40295082) (.n 13 1 (.l 8193 33577658) (.n 13 33554432 (.l 33564673 16177066) (.n 13 512 (.l
 33565185 32953770) (.n 13 16777216 (.l 50342401 15652282) (.n 13 4096 (.l 14337 49727402) (.n 17 8197 (.l
 139269 49142714) (.n 17 2048 (.l 141317 32363962) (.n 17 4096 (.l 145413 49596330) (.n 17 33554432 (.l
 33695749 15587258) (.n 17 512 (.l 33696261 32822698) (.n 17 16777216 (.l 50473477 15029674) (.n 17 16384 (.l
 155653 49126330) (.n 17 32768 (.l 172037 49109946) (.n 17 65536 (.l 204805 49077178) (.n 19 73749 (.l 598037
 48683946) (.n 19 2048 (.l 600085 31905194) (.n 19 4096 (.l 604181 49727402) (.n 19 33554432 (.l 34154517
 15128490) (.n 19 512 (.l 34155029 31905194) (.n 19 16777216 (.l 50932245 15127978) (.n 19 16384 (.l 614421
 48667562) (.n 19 32768 (.l 630805 48651178) (.n 19 131072 (.l 663573 48618410) (.n 23 2695253 (.l 16326741
 34003882) (.n 23 2048 (.l 14231637 19322282) (.n 23 4096 (.l 14235733 36095914) (.n 23 33554432 (.l 47786069
 2545578) (.n 23 512 (.l 47786581 19322282) (.n 23 16777216 (.l 64563797 2545066) (.n 23 131072 (.l 14295125
 36035498) (.n 23 16384 (.l 14245973 36084650) (.n 23 32768 (.l 14262357 36068266) (.n 23 1048576 (.l 14229589
 36101034) (.n 23 4194304 (.l 14229589 36101034) (.n 24 1646933 (.l 31007061 2381482) (.n 24 32768 (.l 18456917
 35936938) (.n 24 131072 (.l 18555221 35936938) (.n 24 2048 (.l 26814805 6739626) (.n 24 33554432 (.l 51980629
 14964394) (.n 4 1024 (.l 33631253 31904170) (.n 13 1024 (.l 33565697 31969706) (.n 17 1024 (.l 33762309
 31773098) .r))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c_root : chk [D1] D0 t_root = true := by decide +kernel

theorem g_root : Good D0 := fun a ha => chk_sound a [D1] (refs_cons g1 refs_nil) t_root D0 c_root (by decide) ha

theorem main (M : List (List ℕ)) (hl : M.length = 26)
    (hM : ∀ v : ℕ, v < 26 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 26 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  classical
  have needy_lt : ∀ v ∈ needy, v < 26 := by decide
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
  have succ : ∀ S : ℕ, Works a S → ∀ v, v < 26 → S.testBit v = true →
      ∃ w ∈ M.getD v [], S.testBit w = true := by
    intro S hS v hv hvS
    rcases hS v hv hvS with ⟨w, hw, hwS⟩ | ⟨hn, haS⟩
    · exact ⟨w, (hM v hv).1 w hw, hwS⟩
    · exact ⟨a v, (ha_mem v hn).1, haS⟩
  let sP : ℕ → ℕ := fun v => if h : ∃ w ∈ M.getD v [], P.testBit w = true then h.choose else 0
  let sQ : ℕ → ℕ := fun v => if h : ∃ w ∈ M.getD v [], Q.testBit w = true then h.choose else 0
  let p : ℕ → ℕ := fun m => Nat.rec 0 (fun _ x => sP x) m
  let q : ℕ → ℕ := fun m => Nat.rec 7 (fun _ x => sQ x) m
  have hpP : ∀ m, p m < 26 ∧ P.testBit (p m) = true := by
    intro m
    induction m with
    | zero => exact ⟨(by decide : 0 < 26), h3⟩
    | succ m ih =>
      have h := succ P hP (p m) ih.1 ih.2
      show sP (p m) < 26 ∧ P.testBit (sP (p m)) = true
      simp only [sP, dif_pos h]
      exact ⟨((hM (p m) ih.1).2.1 _ h.choose_spec.1).1, h.choose_spec.2⟩
  have hqQ : ∀ m, q m < 26 ∧ Q.testBit (q m) = true := by
    intro m
    induction m with
    | zero => exact ⟨(by decide : 7 < 26), h7⟩
    | succ m ih =>
      have h := succ Q hQ (q m) ih.1 ih.2
      show sQ (q m) < 26 ∧ Q.testBit (sQ (q m)) = true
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

end PEqualNP.Outside.L_lib_30952

theorem PEqualNP.Outside.L_lib_30952 : (
  let N : List (List ℕ) := [[1, 13], [14, 15], [16, 17], [4, 18], [5, 19], [6, 7], [20, 21], [8, 9], [9, 24], [10, 25], [11, 12], [0, 12], [0, 1], [1, 2], [2, 3, 15], [2, 3], [3, 4, 17], [3, 4], [4, 5], [5, 6], [7, 8, 21, 22], [7, 8, 22, 23], [7, 8, 23], [7, 8], [9, 10], [10, 11]]
  ∀ M : List (List ℕ), M.length = 26 →
    (∀ v : ℕ, v < 26 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 26 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hl hM
  exact PEqualNP.Outside.L_lib_30952.main M hl hM
