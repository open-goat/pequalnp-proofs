import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31269

def NN : List (List ℕ) := [[1, 3], [2, 12], [0, 34], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 2], [2, 13], [0, 14], [2, 15], [0, 16], [2, 17], [0, 18], [2, 19], [0, 20], [2, 21], [0, 22], [2, 23], [0, 24], [2, 25], [0, 26], [2, 27], [0, 28], [2, 29], [0, 30], [2, 31], [0, 32], [2, 33], [0, 2], [0, 35], [0, 1]]

def needy : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]

inductive Nd where
  | l : ℕ → ℕ → Nd
  | n : ℕ → ℕ → Nd → Nd → Nd
  | r : Nd

def NNL : List (ℕ × List ℕ) := [(0, [1, 3]), (1, [2, 12]), (2, [0, 34]), (3, [1, 4]), (4, [2, 5]), (5, [1, 6]), (6, [2, 7]), (7, [1, 8]), (8, [2, 9]), (9, [1, 10]), (10, [2, 11]), (11, [1, 2]), (12, [2, 13]), (13, [0, 14]), (14, [2, 15]), (15, [0, 16]), (16, [2, 17]), (17, [0, 18]), (18, [2, 19]), (19, [0, 20]), (20, [2, 21]), (21, [0, 22]), (22, [2, 23]), (23, [0, 24]), (24, [2, 25]), (25, [0, 26]), (26, [2, 27]), (27, [0, 28]), (28, [2, 29]), (29, [0, 30]), (30, [2, 31]), (31, [0, 32]), (32, [2, 33]), (33, [0, 2]), (34, [0, 35]), (35, [0, 1])]

def D0 : List ℕ := [68719476724, 68719472633, 51539607546, 68719476709, 68719476683, 68719476637, 68719476539, 68719476349, 68719475963, 68719475197, 68719473659, 68719474681, 68719464443, 68719452158, 68719427579, 68719378430, 68719280123, 68719083518, 68718690299, 68717903870, 68716331003, 68713185278, 68706893819, 68694310910, 68669145083, 68618813438, 68518150139, 68316823550, 67914170363, 67108863998, 65498251259, 62277025790, 55834574843, 60129542138, 17179869182, 34359738364]

def F : ℕ := 68719476735

theorem NNL_mem : ∀ v, v < 36 → (v, NN.getD v []) ∈ NNL := by decide +kernel

def relOK (dom : List ℕ) (S : ℕ) : Bool :=
  NNL.all (fun c => !S.testBit c.1 || c.2.any (fun w => S.testBit w) ||
    (needy.contains c.1 && (dom.getD c.1 0 &&& S) == dom.getD c.1 0))

def leafOK (dom : List ℕ) (P Q : ℕ) : Bool :=
  relOK dom P && relOK dom Q && P.testBit 5 && Q.testBit 9 && (P &&& Q) == 0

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
      P.testBit 5 = true ∧ Q.testBit 9 = true ∧ (P &&& Q) = 0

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
      P.testBit 5 = true ∧ Q.testBit 9 = true ∧ (P &&& Q) = 0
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


set_option maxRecDepth 100000 in
def t_root : Nd :=
  (.n 1 34359738592 (.l 51539607778 1821) (.n 1 2048 (.l 16773245 51539611394) (.n 1 17179869184 (.l 16773245
 51539611394) (.n 12 34359738368 (.l 51539613922 1821) (.n 12 17179869184 (.l 51539613922 1821) (.n 12 2048 (.l
 51539613922 1821) (.n 13 34359742690 (.l 51539622114 1821) (.n 13 2048 (.l 51539607677 16258) (.n 14 12514 (.l
 51539638498 1821) (.n 33 8589930722 (.l 17179865314 17179871005) (.n 14 34359738368 (.l 16744573 51539637122)
 (.n 14 17179869184 (.l 16744573 51539637122) (.n 14 2048 (.l 17179869309 34359769986) (.n 15 34359767266 (.l
 51539669218 16713501) (.n 15 2048 (.l 17213358205 65282) (.n 16 34359800034 (.l 34359865570 17196517149) (.n
 16 17179869184 (.l 16646269 51539735426) (.n 16 2048 (.l 17179869309 34359868290) (.n 17 34359865570 (.l
 51539865826 66848541) (.n 17 2048 (.l 17246716029 261890) (.n 18 34359996642 (.l 34360258786 17196123933) (.n
 18 17179869184 (.l 16253053 51540128642) (.n 18 2048 (.l 17179869309 34360261506) (.n 19 34360258786 (.l
 51540652258 66062109) (.n 19 2048 (.l 17313038461 1048322) (.n 20 34360783074 (.l 34361831650 17194551069) (.n
 20 17179869184 (.l 14680189 51541701506) (.n 20 2048 (.l 17179869309 34361834370) (.n 21 34361831650 (.l
 51543797986 264242973) (.n 21 2048 (.l 17444110461 4194050) (.n 22 34363928802 (.l 34368123106 17188259613)
 (.n 22 17179869184 (.l 8388733 51547992962) (.n 22 2048 (.l 17179869309 34368125826) (.n 23 34368123106 (.l
 51556380898 251660061) (.n 23 2048 (.l 17699963005 16776962) (.n 24 34376511714 (.l 34393288930 17179871005)
 (.n 24 17179869184 (.l 125 51573158786) (.n 24 2048 (.l 17179869309 34393291650) (.n 25 34393288930 (.l
 51606712546 1006634781) (.n 25 2048 (.l 18186502269 67108610) (.n 26 34426843362 (.l 34493952226 17179871005)
 (.n 26 17179869184 (.l 125 51673822082) (.n 26 2048 (.l 17179869309 34493954946) (.n 27 34493952226 (.l
 51808039138 805308189) (.n 27 2048 (.l 19058917501 268435202) (.n 28 34628169954 (.l 34896605410 17179871005)
 (.n 28 17179869184 (.l 125 52076475266) (.n 28 2048 (.l 17179869309 34896608130) (.n 29 34896605410 (.l
 52613345506 3221227293) (.n 29 2048 (.l 20401094781 1073741570) (.n 30 35433476322 (.l 36507218146
 17179871005) (.n 30 17179869184 (.l 125 53687088002) (.n 30 2048 (.l 17179869309 36507220866) (.n 31
 36507218146 (.l 55834570978 12884903709) (.n 31 2048 (.l 12884902013 4294967042) (.n 32 38654701794 (.l
 42949669090 17179871005) (.n 32 17179869184 (.l 125 60129538946) (.n 32 2048 (.l 17179869309 42949671810) (.n
 33 34359738368 (.l 51539605538 17179871133) (.n 33 17179869184 (.l 125 68719476482) (.n 33 2048 (.l
 17179869309 17179868930) (.n 1 1792 (.l 17179869309 34359742210) (.n 12 1792 (.l 17179869309 34359746306) (.n
 35 17179983996 (.l 68719463548 13187) (.n 1 1 (.l 59 68719476612) (.n 35 1792 (.l 12347 51547983748) (.n 35
 2048 (.l 4190435 51543805724) (.n 35 17175674880 (.l 258275 68719216412) (.n 1 8388608 (.l 260046883
 51816431516) (.n 1 16777216 (.l 1056964643 51547996060) (.n 1 8589934592 (.l 16911433763 51673825180) (.n 1
 4294967296 (.l 16911433763 51673825180) (.n 13 1792 (.l 125 16130) (.n 14 1792 (.l 125 32514) (.n 15 1792 (.l
 125 65282) (.n 16 1792 (.l 125 130818) (.n 17 1792 (.l 125 261890) (.n 18 1792 (.l 125 524034) (.n 19 1792 (.l
 125 1048322) (.n 20 1792 (.l 125 2096898) (.n 21 1792 (.l 125 51543801730) (.n 22 1792 (.l 125 51547996034)
 (.n 24 1792 (.l 125 51573161858) (.n 26 1792 (.l 125 51673825154) (.n 28 1792 (.l 125 52076478338) (.n 30 1792
 (.l 125 53687091074) (.n 32 1792 (.l 125 60129542018) (.n 23 1792 (.l 17179869309 16776962) (.n 25 1792 (.l
 17179869309 67108610) (.n 27 1792 (.l 17179869309 268435202) (.n 29 1792 (.l 17179869309 1073741570) (.n 33
 1792 (.l 125 68719476610) (.n 0 1540 (.l 17179867386 17179870981) (.n 0 17179869440 (.l 51539603706
 17179870981) (.n 0 2048 (.l 68719472890 3845) (.n 0 128 (.l 68719472698 1925) (.n 0 4096 (.l 68719468794 5637)
 (.n 35 4063232 (.l 3758108707 52068075268) (.n 1 131072 (.l 53620011492 66978307) (.n 1 65536 (.l 51539636724
 4294902283) (.n 1 524288 (.l 53620013540 66585091) (.n 1 262144 (.l 51539636708 4294705675) (.n 1 2097152 (.l
 53418783204 266338819) (.n 1 1048576 (.l 51539636708 4293919243) (.n 1 4194304 (.l 51539636708 4290773515) (.n
 35 128 (.l 60129479164 61955) (.n 35 4096 (.l 4261470459 51573102340) (.n 12 17179836441 (.l 17179840763
 51539635972) (.n 13 4 (.l 4261466363 51573106436) (.n 13 16 (.l 4261466347 51573106452) (.n 13 33488896 (.l
 3221278971 51573106436) (.n 13 67108864 (.l 2163790075 51607185156) (.n 13 33554432 (.l 3237007611
 51640739588) (.n 13 268435456 (.l 65065211 51810084612) (.n 13 134217728 (.l 2213597435 51942729476) (.n 13
 1073741824 (.l 266391803 52615390980) (.n 13 536870912 (.l 266391803 53152261892) (.n 13 4294967296 (.l
 1065406715 55842907908) (.n 13 2147483648 (.l 1069601019 57984100100) (.n 13 8589934592 (.l 4286632187
 60137875204) (.n 13 8 (.l 16765155 51539617564) (.n 14 16 (.l 4261433595 51573139204) (.n 14 8 (.l 4294856955
 51539715844) (.n 14 17179738112 (.l 17179758843 51539715844) (.n 14 1 (.l 4294856955 51539715844) (.n 15
 33292292 (.l 4228075771 51572942596) (.n 15 16 (.l 4228075755 51572942612) (.n 15 67108864 (.l 2162381051
 51606759172) (.n 15 33554432 (.l 3234025723 51640313604) (.n 15 268435456 (.l 66277627 51808085764) (.n 15
 134217728 (.l 2212712699 51942303492) (.n 15 1073741824 (.l 268128507 52613392132) (.n 15 536870912 (.l
 267604219 53150263044) (.n 15 4294967296 (.l 1073697019 55834617604) (.n 15 2147483648 (.l 1073434875
 57982101252) (.n 15 8589934592 (.l 4294922491 60129584900) (.n 15 8 (.l 217315 51539650332) (.n 16 17179344920
 (.l 17179431163 51540043524) (.n 16 1 (.l 4294529275 51540043524) (.n 17 133169156 (.l 4161622267 51672950532)
 (.n 17 16 (.l 4161622251 51672950548) (.n 17 268435456 (.l 63787259 51808216836) (.n 17 134217728 (.l
 2207076603 51942434564) (.n 17 1073741824 (.l 267211003 52613523204) (.n 17 536870912 (.l 265113851
 53150394116) (.n 17 4294967296 (.l 1073565947 55834748676) (.n 17 2147483648 (.l 1072517371 57982232324) (.n
 17 8589934592 (.l 4294791419 60129715972) (.n 17 8 (.l 872675 51539781404) (.n 18 16 (.l 4161097979
 51673474820) (.n 18 8 (.l 4293218555 51541354244) (.n 18 17177772032 (.l 17178120443 51541354244) (.n 18 1 (.l
 4293218555 51541354244) (.n 19 130023428 (.l 4030025979 51670329092) (.n 19 16 (.l 4030025963 51569665812) (.n
 19 268435456 (.l 53825787 51808741124) (.n 19 134217728 (.l 2184532219 51942958852) (.n 19 1073741824 (.l
 263540987 52614047492) (.n 19 536870912 (.l 255152379 53150918404) (.n 19 4294967296 (.l 1073041659
 55835272964) (.n 19 2147483648 (.l 1068847355 57982756612) (.n 19 8589934592 (.l 4294267131 60130240260) (.n
 19 8 (.l 3494115 51540305692) (.n 20 17171480600 (.l 17172877563 51546597124) (.n 20 1 (.l 4287975675
 51546597124) (.n 21 520093700 (.l 3772076283 52062496516) (.n 21 16 (.l 3772076267 51542402836) (.n 21
 1073741824 (.l 248860923 52616144644) (.n 21 536870912 (.l 215306491 53153015556) (.n 21 4294967296 (.l
 1070944507 55837370116) (.n 21 2147483648 (.l 1054167291 57984853764) (.n 21 8589934592 (.l 4292169979
 60132337412) (.n 21 8 (.l 13979875 51542402844) (.n 22 16 (.l 3763687675 51567568644) (.n 22 8 (.l 4267004155
 51567568644) (.n 22 17146314752 (.l 17151906043 51567568644) (.n 22 1 (.l 4267004155 51567568644) (.n 0
 4210688 (.l 68715264058 4212613) (.n 0 131072 (.l 68719343674 132997) (.n 0 524288 (.l 68718950458 526213) (.n
 0 65536 (.l 68719409210 67461) (.n 0 1048576 (.l 68718426170 1050501) (.n 0 262144 (.l 68719212602 264069) (.n
 0 32768 (.l 68719441978 34693) (.n 0 8192 (.l 17179859194 17179879173) (.n 0 2097152 (.l 68717377594 2099077)
 (.n 0 8388608 (.l 68711086138 8390533) (.n 24 1 (.l 22368483 68697106204) (.n 0 33554432 (.l 68685920314
 33556357) (.n 23 17112760348 (.l 55922915 68663551772) (.n 0 16777216 (.l 68702697530 16779141) (.n 24
 17045651480 (.l 17068019963 51651454724) (.n 26 1 (.l 89477347 68629997340) (.n 0 134217728 (.l 68585257018
 134219653) (.n 25 16911433756 (.l 223695075 68495779612) (.n 0 67108864 (.l 68652365882 67110789) (.n 26 16
 (.l 2236961019 51986999044) (.n 26 8 (.l 68451041397 134214410) (.n 26 8589934592 (.l 16732475619 51986999044)
 (.n 26 8053063680 (.l 16732475619 51986999044) (.n 27 8 (.l 68451041397 268432138) (.n 27 16106127380 (.l
 894783723 67824690964) (.n 28 8 (.l 15390298363 53329176324) (.n 28 1 (.l 2505396451 53329176324) (.n 28
 15032385552 (.l 15390298363 53329176324) (.n 29 4 (.l 3579138299 52255434500) (.n 29 16 (.l 3579138283
 52255434516) (.n 0 268435456 (.l 68451039290 268437381) (.n 0 1073741824 (.l 67645732922 1073743749) (.n 0
 536870912 (.l 68182603834 536872837) (.n 30 8 (.l 66571995253 2147480458) (.n 29 8 (.l 66571995253 1073738634)
 (.n 29 12884901888 (.l 3579138275 65140336388) (.n 30 8589934608 (.l 10021589243 58697885444) (.n 31 28 (.l
 14316556515 54402918172) (.l 5726621947
 62992852740))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c_root : chk [] D0 t_root = true := by decide +kernel

theorem g_root : Good D0 := fun a ha => chk_sound a [] refs_nil t_root D0 c_root (by decide) ha

theorem main (M : List (List ℕ)) (hl : M.length = 36)
    (hM : ∀ v : ℕ, v < 36 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 36 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 9 ∧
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
  let p : ℕ → ℕ := fun m => Nat.rec 5 (fun _ x => sP x) m
  let q : ℕ → ℕ := fun m => Nat.rec 9 (fun _ x => sQ x) m
  have hpP : ∀ m, p m < 36 ∧ P.testBit (p m) = true := by
    intro m
    induction m with
    | zero => exact ⟨(by decide : 5 < 36), h3⟩
    | succ m ih =>
      have h := succ P hP (p m) ih.1 ih.2
      show sP (p m) < 36 ∧ P.testBit (sP (p m)) = true
      simp only [sP, dif_pos h]
      exact ⟨((hM (p m) ih.1).2.1 _ h.choose_spec.1).1, h.choose_spec.2⟩
  have hqQ : ∀ m, q m < 36 ∧ Q.testBit (q m) = true := by
    intro m
    induction m with
    | zero => exact ⟨(by decide : 9 < 36), h7⟩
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

end PEqualNP.Outside.L_lib_31269

theorem PEqualNP.Outside.L_lib_31269 : (
  let N : List (List ℕ) := [[1, 3], [2, 12], [0, 34], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 2], [2, 13], [0, 14], [2, 15], [0, 16], [2, 17], [0, 18], [2, 19], [0, 20], [2, 21], [0, 22], [2, 23], [0, 24], [2, 25], [0, 26], [2, 27], [0, 28], [2, 29], [0, 30], [2, 31], [0, 32], [2, 33], [0, 2], [0, 35], [0, 1]]
  ∀ M : List (List ℕ), M.length = 36 →
    (∀ v : ℕ, v < 36 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 36 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 9 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hl hM
  exact PEqualNP.Outside.L_lib_31269.main M hl hM
