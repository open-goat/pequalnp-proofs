import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31163

def NN : List (List ℕ) := [[1, 5], [2, 8], [3, 14], [4, 19], [0, 25], [1, 6], [2, 7], [1, 2], [2, 9], [3, 10], [2, 11], [3, 12], [2, 13], [2, 3], [3, 15], [4, 16], [3, 17], [4, 18], [3, 4], [4, 20], [0, 21], [4, 22], [0, 23], [4, 24], [0, 4], [0, 26], [1, 27], [0, 28], [1, 29], [0, 30], [0, 1]]

def needy : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]

inductive Nd where
  | l : ℕ → ℕ → Nd
  | n : ℕ → ℕ → Nd → Nd → Nd
  | r : Nd

def NNL : List (ℕ × List ℕ) := [(0, [1, 5]), (1, [2, 8]), (2, [3, 14]), (3, [4, 19]), (4, [0, 25]), (5, [1, 6]), (6, [2, 7]), (7, [1, 2]), (8, [2, 9]), (9, [3, 10]), (10, [2, 11]), (11, [3, 12]), (12, [2, 13]), (13, [2, 3]), (14, [3, 15]), (15, [4, 16]), (16, [3, 17]), (17, [4, 18]), (18, [3, 4]), (19, [4, 20]), (20, [0, 21]), (21, [4, 22]), (22, [0, 23]), (23, [4, 24]), (24, [0, 4]), (25, [0, 26]), (26, [1, 27]), (27, [0, 28]), (28, [1, 29]), (29, [0, 30]), (30, [0, 1])]

def D0 : List ℕ := [2147483612, 2147483385, 2147467251, 2146959335, 2113929198, 2147483549, 2147483451, 2147483513, 2147482875, 2147482103, 2147480571, 2147477495, 2147471355, 2147475443, 2147434487, 2147385327, 2147287031, 2147090415, 2147221479, 2145910767, 2144337918, 2141192175, 2134900734, 2122317807, 2130706414, 2046820350, 1946157053, 1744830462, 1342177277, 536870910, 1073741820]

def F : ℕ := 2147483647

theorem NNL_mem : ∀ v, v < 31 → (v, NN.getD v []) ∈ NNL := by decide +kernel

def relOK (dom : List ℕ) (S : ℕ) : Bool :=
  NNL.all (fun c => !S.testBit c.1 || c.2.any (fun w => S.testBit w) ||
    (needy.contains c.1 && (dom.getD c.1 0 &&& S) == dom.getD c.1 0))

def leafOK (dom : List ℕ) (P Q : ℕ) : Bool :=
  relOK dom P && relOK dom Q && P.testBit 2 && Q.testBit 5 && (P &&& Q) == 0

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
  ∀ v, v < 31 → S.testBit v = true →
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

theorem needy_lt0 : ∀ v ∈ needy, v < 31 := by decide

def Good (dom : List ℕ) : Prop :=
  ∀ a : ℕ → ℕ, (∀ v ∈ needy, (dom.getD v 0).testBit (a v) = true) →
    ∃ P Q : ℕ, Works a P ∧ Works a Q ∧
      P.testBit 2 = true ∧ Q.testBit 5 = true ∧ (P &&& Q) = 0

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
    chk refs dom t = true → dom.length = 31 → (∀ v ∈ needy, (dom.getD v 0).testBit (a v) = true) →
    ∃ P Q : ℕ, Works a P ∧ Works a Q ∧
      P.testBit 2 = true ∧ Q.testBit 5 = true ∧ (P &&& Q) = 0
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

theorem D0spec : ∀ v, v < 31 → ∀ w, w < 31 →
    (D0.getD v 0).testBit w = (decide (w ≠ v) && !((NN.getD v []).contains w)) := by decide +kernel


def D1 : List ℕ := [F, F, F, F, F, F, F, 101105905, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2046299912, F, F, F, F, F, 2147434472]

set_option maxRecDepth 100000 in
def t1 : Nd :=
  (.n 7 67108864 (.l 49175 2147434472) (.l 2046299918 33997041))

set_option maxRecDepth 100000 in
theorem c1 : chk [] D1 t1 = true := by decide +kernel

theorem g1 : Good D1 := fun a ha => chk_sound a [] refs_nil t1 D1 c1 (by decide) ha

def D2 : List ℕ := [F, F, F, F, F, F, F, 2117649400, F, F, F, F, F, F, F, F, F, F, 29868033, F, F, F, F, F, F, F, F, F, F, F, 2117600248]

set_option maxRecDepth 100000 in
def t2 : Nd :=
  (.n 7 49152 (.l 101187614 31965409) (.l 29883399 2117600248))

set_option maxRecDepth 100000 in
theorem c2 : chk [] D2 t2 = true := by decide +kernel

theorem g2 : Good D2 := fun a ha => chk_sound a [] refs_nil t2 D2 c2 (by decide) ha

def D4 : List ℕ := [F, F, F, F, F, F, F, 2147450856, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 536359688, F, F, F, F, F, 2147434472]

set_option maxRecDepth 100000 in
def t4 : Nd :=
  (.n 7 16384 (.l 536359694 49393) (.l 49175 2147434472))

set_option maxRecDepth 100000 in
theorem c4 : chk [] D4 t4 = true := by decide +kernel

theorem g4 : Good D4 := fun a ha => chk_sound a [] refs_nil t4 D4 c4 (by decide) ha

def D3 : List ℕ := [F, F, F, F, F, F, F, 2113929440, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 536408840, F, F, F, F, F, 2147434472]

set_option maxRecDepth 100000 in
def t3 : Nd :=
  (.n 24 49152 (.l 33160206 2113929441) .r)

set_option maxRecDepth 100000 in
theorem c3 : chk [D4] D3 t3 = true := by decide +kernel

theorem g3 : Good D3 := fun a ha => chk_sound a [D4] (refs_cons g4 refs_nil) t3 D3 c3 (by decide) ha

def D7 : List ℕ := [F, F, F, F, F, F, F, 2147483624, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 536359688, F, F, F, F, F, 2147434472]

set_option maxRecDepth 100000 in
def t7 : Nd :=
  (.n 7 32768 (.l 536376078 229617) .r)

set_option maxRecDepth 100000 in
theorem c7 : chk [D4] D7 t7 = true := by decide +kernel

theorem g7 : Good D7 := fun a ha => chk_sound a [D4] (refs_cons g4 refs_nil) t7 D7 c7 (by decide) ha

def D6 : List ℕ := [F, F, F, F, F, F, F, 2147483624, F, F, F, F, F, 503726067, F, F, F, F, F, F, F, F, F, F, 536392456, F, F, F, F, F, 2147434472]

set_option maxRecDepth 100000 in
def t6 : Nd :=
  (.n 24 32768 (.l 33128460 503726067) .r)

set_option maxRecDepth 100000 in
theorem c6 : chk [D7] D6 t6 = true := by decide +kernel

theorem g6 : Good D6 := fun a ha => chk_sound a [D7] (refs_cons g7 refs_nil) t6 D6 c6 (by decide) ha

def D5 : List ℕ := [F, F, F, F, F, F, F, 2147483624, F, F, F, F, F, 503332643, F, F, F, F, F, F, F, F, F, F, 536408840, F, F, F, F, F, 2147434472]

set_option maxRecDepth 100000 in
def t5 : Nd :=
  (.n 24 16384 (.l 33112076 2113945379) .r)

set_option maxRecDepth 100000 in
theorem c5 : chk [D6] D5 t5 = true := by decide +kernel

theorem g5 : Good D5 := fun a ha => chk_sound a [D6] (refs_cons g6 refs_nil) t5 D5 c5 (by decide) ha

def D8 : List ℕ := [F, F, F, F, F, F, F, 101105905, F, F, F, F, F, 1006649315, F, F, F, F, F, F, F, F, F, F, 2046349064, F, F, F, F, F, 2147434472]

set_option maxRecDepth 100000 in
def t8 : Nd :=
  (.n 24 49152 (.l 33144844 1006649315) .r)

set_option maxRecDepth 100000 in
theorem c8 : chk [D1] D8 t8 = true := by decide +kernel

theorem g8 : Good D8 := fun a ha => chk_sound a [D1] (refs_cons g1 refs_nil) t8 D8 c8 (by decide) ha

def D9 : List ℕ := [F, F, F, F, F, F, F, 2113978592, F, F, F, F, F, F, F, F, F, F, 167756001, F, F, F, F, F, 536408840, F, F, F, F, F, 2147434472]

set_option maxRecDepth 100000 in
def t9 : Nd :=
  (.n 7 32768 (.l 100663326 167756001) (.n 7 16384 (.l 100663326 167756001) .r))

set_option maxRecDepth 100000 in
theorem c9 : chk [D3] D9 t9 = true := by decide +kernel

theorem g9 : Good D9 := fun a ha => chk_sound a [D3] (refs_cons g3 refs_nil) t9 D9 c9 (by decide) ha

def D11 : List ℕ := [F, F, F, F, F, F, F, F, 100662571, F, F, F, F, 100662563, F, F, F, F, 100662563, F, F, F, F, F, F, 2046820892, F, F, F, F, 2046820884]

set_option maxRecDepth 100000 in
def t11 : Nd :=
  (.n 8 8 (.l 2116220436 5833195) (.l 2046820892 100662563))

set_option maxRecDepth 100000 in
theorem c11 : chk [] D11 t11 = true := by decide +kernel

theorem g11 : Good D11 := fun a ha => chk_sound a [] refs_nil t11 D11 c11 (by decide) ha

def D10 : List ℕ := [F, F, F, F, F, F, F, F, 100662571, F, F, F, F, 100662563, F, F, F, F, 100662563, F, F, F, F, F, F, 2046820380, F, F, F, F, 2046820892]

set_option maxRecDepth 100000 in
def t10 : Nd :=
  (.n 30 8 (.l 2046820380 100663267) .r)

set_option maxRecDepth 100000 in
theorem c10 : chk [D11] D10 t10 = true := by decide +kernel

theorem g10 : Good D10 := fun a ha => chk_sound a [D11] (refs_cons g11 refs_nil) t10 D10 c10 (by decide) ha

def D21 : List ℕ := [F, F, F, F, F, F, F, 206029025, F, F, F, F, F, 524258, F, F, F, F, 67616994, F, F, F, F, F, F, 171458334, F, F, F, F, 2050490396]

set_option maxRecDepth 100000 in
def t21 : Nd :=
  (.n 25 134217728 (.l 2050490396 67633122) (.n 18 2 (.l 2117599260 524258) (.l 37240606 206029025)))

set_option maxRecDepth 100000 in
theorem c21 : chk [] D21 t21 = true := by decide +kernel

theorem g21 : Good D21 := fun a ha => chk_sound a [] refs_nil t21 D21 c21 (by decide) ha

def D20 : List ℕ := [F, F, F, F, F, F, F, 206029025, F, F, F, F, F, 524258, F, F, F, F, 67616994, F, F, F, F, F, F, 2050506526, F, F, F, F, 1110966300]

set_option maxRecDepth 100000 in
def t20 : Nd :=
  (.n 25 1073741824 (.l 1110966300 67633122) (.n 25 536870912 (.l 1647837212 67633122) (.n 25 268435456 (.l
 1916272668 67633122) .r)))

set_option maxRecDepth 100000 in
theorem c20 : chk [D21] D20 t20 = true := by decide +kernel

theorem g20 : Good D20 := fun a ha => chk_sound a [D21] (refs_cons g21 refs_nil) t20 D20 c20 (by decide) ha

def D19 : List ℕ := [F, F, F, F, F, F, F, 201572576, F, F, F, F, F, 262112, F, F, F, F, 67616994, F, F, F, F, F, F, 2050506526, F, F, F, F, 1110967068]

set_option maxRecDepth 100000 in
def t19 : Nd :=
  (.n 30 512 (.l 7864335 2114191344) (.n 30 256 (.l 7864335 2114191344) .r))

set_option maxRecDepth 100000 in
theorem c19 : chk [D20] D19 t19 = true := by decide +kernel

theorem g19 : Good D19 := fun a ha => chk_sound a [D20] (refs_cons g20 refs_nil) t19 D19 c19 (by decide) ha

def D18 : List ℕ := [F, F, F, F, F, F, F, 245984, F, F, F, F, F, 262112, F, F, F, F, 67617250, F, F, F, F, F, F, 2050506526, F, F, F, F, 1110967068]

set_option maxRecDepth 100000 in
def t18 : Nd :=
  (.n 18 256 (.l 2146959391 524256) .r)

set_option maxRecDepth 100000 in
theorem c18 : chk [D19] D18 t18 = true := by decide +kernel

theorem g18 : Good D18 := fun a ha => chk_sound a [D19] (refs_cons g19 refs_nil) t18 D18 c18 (by decide) ha

def D17 : List ℕ := [F, F, F, F, F, F, F, 245984, F, F, F, F, F, 261856, F, F, F, F, 67617762, F, F, F, F, F, F, 2050506526, F, F, F, F, 1110967068]

set_option maxRecDepth 100000 in
def t17 : Nd :=
  (.n 18 512 (.l 2146959647 524000) .r)

set_option maxRecDepth 100000 in
theorem c17 : chk [D18] D17 t17 = true := by decide +kernel

theorem g17 : Good D17 := fun a ha => chk_sound a [D18] (refs_cons g18 refs_nil) t17 D17 c17 (by decide) ha

def D16 : List ℕ := [F, F, F, F, 2080387870, F, F, 245984, F, F, F, F, F, 261856, F, F, F, F, 2114438115, F, F, F, F, F, F, 2050506526, F, F, F, F, 1110967068]

set_option maxRecDepth 100000 in
def t16 : Nd :=
  (.n 18 134217761 (.l 101187614 164085985) (.n 18 536870912 (.l 103300126 566739169) (.n 18 268435456 (.l
 103300126 835174625) (.n 18 1073741824 (.l 103300126 1103610081) (.n 18 33554432 (.l 2080387870 63422689)
 .r)))))

set_option maxRecDepth 100000 in
theorem c16 : chk [D17] D16 t16 = true := by decide +kernel

theorem g16 : Good D16 := fun a ha => chk_sound a [D17] (refs_cons g17 refs_nil) t16 D16 c16 (by decide) ha

def D15 : List ℕ := [F, F, F, 114700, 2081436478, F, F, 33603824, F, F, F, F, F, 1612185121, F, F, F, F, 2114437923, F, F, F, F, F, F, 2050506558, F, F, F, F, 1110967068]

set_option maxRecDepth 100000 in
def t15 : Nd :=
  (.n 13 1048576 (.l 114700 1920220979) (.n 4 1048576 (.l 3145756 2118647587) (.n 13 1073741824 (.l 114700
 1338392563) (.n 13 262144 (.l 114700 1919172403) (.n 25 32 (.l 2113879823 33603824) (.n 13 536870913 (.l
 114700 1919172403) (.n 7 33554432 (.l 469892110 1652031713) (.n 4 32 (.l 2147434255 49392) (.n 7 16 (.l 114700
 1885733105) .r)))))))))

set_option maxRecDepth 100000 in
theorem c15 : chk [D16] D15 t15 = true := by decide +kernel

theorem g15 : Good D15 := fun a ha => chk_sound a [D16] (refs_cons g16 refs_nil) t15 D15 c15 (by decide) ha

def D14 : List ℕ := [F, F, F, 114700, 2081436478, F, F, 100712688, F, F, F, F, F, 1631059489, F, F, F, F, 2114437923, F, F, F, F, F, F, 2050506558, F, F, F, F, 1110967068]

set_option maxRecDepth 100000 in
def t14 : Nd :=
  (.n 7 67108864 (.l 268565518 1819803873) (.n 13 19005440 (.l 114700 1936080691) .r))

set_option maxRecDepth 100000 in
theorem c14 : chk [D15] D14 t14 = true := by decide +kernel

theorem g14 : Good D14 := fun a ha => chk_sound a [D15] (refs_cons g15 refs_nil) t14 D14 c14 (by decide) ha

def D13 : List ℕ := [F, F, F, 114700, 2081960766, F, F, 100712688, F, F, F, F, F, 2147483635, F, F, F, F, 2114437923, F, F, F, F, F, F, 2050506558, F, F, F, F, 1110967068]

set_option maxRecDepth 100000 in
def t13 : Nd :=
  (.n 13 516431858 (.l 114700 2130460659) (.n 4 524288 (.l 524444 2138570531) .r))

set_option maxRecDepth 100000 in
theorem c13 : chk [D14] D13 t13 = true := by decide +kernel

theorem g13 : Good D13 := fun a ha => chk_sound a [D14] (refs_cons g14 refs_nil) t13 D13 c13 (by decide) ha

def D24 : List ℕ := [F, F, F, F, F, F, F, 2126970864, F, F, F, F, F, 4210656, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2126970872]

set_option maxRecDepth 100000 in
def t24 : Nd :=
  (.n 30 8 (.l 2113978396 5783523) (.l 1638415 2126970864))

set_option maxRecDepth 100000 in
theorem c24 : chk [] D24 t24 = true := by decide +kernel

theorem g24 : Good D24 := fun a ha => chk_sound a [] refs_nil t24 D24 c24 (by decide) ha

def D23 : List ℕ := [F, F, F, F, F, F, F, 2126970864, F, F, F, F, F, 4210656, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2128019448]

set_option maxRecDepth 100000 in
def t23 : Nd :=
  (.n 30 1048576 (.l 2117648412 29376483) .r)

set_option maxRecDepth 100000 in
theorem c23 : chk [D24] D23 t23 = true := by decide +kernel

theorem g23 : Good D23 := fun a ha => chk_sound a [D24] (refs_cons g24 refs_nil) t23 D23 c23 (by decide) ha

def D22 : List ℕ := [F, F, F, F, F, F, F, 2126970864, F, F, F, F, F, 5259232, F, F, F, F, F, 32096461, F, F, F, F, 32096460, F, F, F, F, F, 2128019440]

set_option maxRecDepth 100000 in
def t22 : Nd :=
  (.n 19 1 (.l 589839 2146893808) (.n 13 1048576 (.l 32096460 504512307) .r))

set_option maxRecDepth 100000 in
theorem c22 : chk [D23] D22 t22 = true := by decide +kernel

theorem g22 : Good D22 := fun a ha => chk_sound a [D23] (refs_cons g23 refs_nil) t22 D22 c22 (by decide) ha

def D12 : List ℕ := [F, F, F, 32555016, 2081960766, F, F, 100712688, F, F, F, F, F, 1589216, F, F, F, F, 2114437923, 32096461, F, F, F, F, 31571980, 2050506558, F, F, F, F, 1108869912]

set_option maxRecDepth 100000 in
def t12 : Nd :=
  (.n 3 32768 .r (.n 3 31473664 (.l 31571980 1880637411) (.n 30 524288 (.l 2114502804 7618347) (.n 30 8 (.l
 2113978396 33046499) (.n 13 524288 (.l 32620556 2114863091) .r)))))

set_option maxRecDepth 100000 in
theorem c12 : chk [D13, D22] D12 t12 = true := by decide +kernel

theorem g12 : Good D12 := fun a ha => chk_sound a [D13, D22] (refs_cons g13 (refs_cons g22 refs_nil)) t12 D12 c12 (by decide) ha

def D29 : List ℕ := [F, F, F, F, F, F, F, 2139160560, F, F, F, F, F, 25182176, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2139160568]

set_option maxRecDepth 100000 in
def t29 : Nd :=
  (.n 30 8 (.l 2113978396 33046499) (.l 8323087 2139160560))

set_option maxRecDepth 100000 in
theorem c29 : chk [] D29 t29 = true := by decide +kernel

theorem g29 : Good D29 := fun a ha => chk_sound a [] refs_nil t29 D29 c29 (by decide) ha

def D28 : List ℕ := [F, F, F, F, F, F, F, 2139160560, F, F, F, F, F, 25182176, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2140209144]

set_option maxRecDepth 100000 in
def t28 : Nd :=
  (.n 30 1048576 (.l 2117124116 29376483) .r)

set_option maxRecDepth 100000 in
theorem c28 : chk [D29] D28 t28 = true := by decide +kernel

theorem g28 : Good D28 := fun a ha => chk_sound a [D29] (refs_cons g29 refs_nil) t28 D28 c28 (by decide) ha

def D30 : List ℕ := [F, F, F, F, F, F, F, 2122383344, F, F, F, F, F, 8404960, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2123431928]

set_option maxRecDepth 100000 in
def t30 : Nd :=
  (.n 30 1048584 (.l 2117124124 25182179) (.l 25100303 2122383344))

set_option maxRecDepth 100000 in
theorem c30 : chk [] D30 t30 = true := by decide +kernel

theorem g30 : Good D30 := fun a ha => chk_sound a [] refs_nil t30 D30 c30 (by decide) ha

def D31 : List ℕ := [F, F, F, F, F, F, F, 206029025, F, F, F, F, F, 2621410, F, F, F, F, 67616994, F, 2144387100, F, F, F, 31047692, 2050506526, F, F, F, F, 1108344860]

set_option maxRecDepth 100000 in
def t31 : Nd :=
  (.n 20 4194304 (.n 13 2097152 (.l 31047692 102776818) .r) (.n 13 2097152 (.l 2140192796 6307811) .r))

set_option maxRecDepth 100000 in
theorem c31 : chk [D20] D31 t31 = true := by decide +kernel

theorem g31 : Good D31 := fun a ha => chk_sound a [D20] (refs_cons g20 refs_nil) t31 D31 c31 (by decide) ha

def D27 : List ℕ := [F, F, F, 32620556, F, F, F, 49376, F, F, F, F, F, 32505568, F, F, F, F, 67617506, F, 2144387100, F, F, F, 30523404, 2050506526, F, F, F, F, 1108345368]

set_option maxRecDepth 100000 in
def t27 : Nd :=
  (.n 13 524288 (.l 32620556 101203954) (.n 30 512 (.l 1572879 2145910512) (.n 13 16777216 .r (.n 13 8388608 .r
 (.n 13 4194304 .r (.n 18 512 (.l 503840798 6815457) .r))))))

set_option maxRecDepth 100000 in
theorem c27 : chk [D28, D30, D23, D31] D27 t27 = true := by decide +kernel

theorem g27 : Good D27 := fun a ha => chk_sound a [D28, D30, D23, D31] (refs_cons g28 (refs_cons g30 (refs_cons g23 (refs_cons g31 refs_nil)))) t27 D27 c27 (by decide) ha

def D26 : List ℕ := [F, F, F, 32620556, F, F, F, 49376, F, F, F, F, F, 33554144, F, F, F, F, 67617506, 32096268, 2144387100, F, F, F, 29474828, 2050506526, F, F, F, F, 1108345368]

set_option maxRecDepth 100000 in
def t26 : Nd :=
  (.n 13 1048576 (.l 32096268 101728243) .r)

set_option maxRecDepth 100000 in
theorem c26 : chk [D27] D26 t26 = true := by decide +kernel

theorem g26 : Good D26 := fun a ha => chk_sound a [D27] (refs_cons g27 refs_nil) t26 D26 c26 (by decide) ha

def D25 : List ℕ := [F, 8142379, F, 32620556, F, F, F, 49376, F, F, F, F, F, 32767712, F, F, F, F, 67617506, 32096269, 2144387100, F, F, F, 29474828, 2050506526, F, F, F, F, 1108345616]

set_option maxRecDepth 100000 in
def t25 : Nd :=
  (.n 19 1 (.l 524303 2146697200) (.n 30 256 (.l 2114175380 8142379) .r))

set_option maxRecDepth 100000 in
theorem c25 : chk [D26] D25 t25 = true := by decide +kernel

theorem g25 : Good D25 := fun a ha => chk_sound a [D26] (refs_cons g26 refs_nil) t25 D25 c25 (by decide) ha

def D33 : List ℕ := [F, F, F, F, F, F, F, 2113929440, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2147009512, F, F, F, F, F, 2146960360]

set_option maxRecDepth 100000 in
def t33 : Nd :=
  (.n 24 32768 .r (.n 24 16384 .r (.l 523287 2146960360)))

set_option maxRecDepth 100000 in
theorem c33 : chk [D3] D33 t33 = true := by decide +kernel

theorem g33 : Good D33 := fun a ha => chk_sound a [D3] (refs_cons g3 refs_nil) t33 D33 c33 (by decide) ha

def D32 : List ℕ := [F, F, F, F, F, F, F, 2113978608, F, F, F, F, F, F, F, F, F, F, F, 1980236558, F, F, F, F, 2147009512, F, F, F, F, F, 2146960360]

set_option maxRecDepth 100000 in
def t32 : Nd :=
  (.n 7 16 (.l 2114454286 33014001) (.n 7 32768 (.l 2114470670 8618225) (.n 7 16384 (.l 1980236558 149995761)
 .r)))

set_option maxRecDepth 100000 in
theorem c32 : chk [D33] D32 t32 = true := by decide +kernel

theorem g32 : Good D32 := fun a ha => chk_sound a [D33] (refs_cons g33 refs_nil) t32 D32 c32 (by decide) ha

def D36 : List ℕ := [F, F, F, F, F, F, F, 1275068640, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2146991848, F, F, F, F, F, 2146975464]

set_option maxRecDepth 100000 in
def t36 : Nd :=
  (.n 24 16384 (.l 33159180 1275461873) (.l 49175 2146975464))

set_option maxRecDepth 100000 in
theorem c36 : chk [] D36 t36 = true := by decide +kernel

theorem g36 : Good D36 := fun a ha => chk_sound a [] refs_nil t36 D36 c36 (by decide) ha

def D35 : List ℕ := [F, F, F, F, F, F, F, 67551473, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2146975240, F, F, F, F, F, 2146975464]

set_option maxRecDepth 100000 in
def t35 : Nd :=
  (.n 7 67108864 .r (.l 2147040782 442609))

set_option maxRecDepth 100000 in
theorem c35 : chk [D36] D35 t35 = true := by decide +kernel

theorem g35 : Good D35 := fun a ha => chk_sound a [D36] (refs_cons g36 refs_nil) t35 D35 c35 (by decide) ha

def D34 : List ℕ := [F, F, F, F, F, F, F, 2147012328, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2146962952, F, F, F, F, F, 2146963176]

set_option maxRecDepth 100000 in
def t34 : Nd :=
  (.n 7 32768 .r (.n 7 16384 .r (.l 61463 2146963176)))

set_option maxRecDepth 100000 in
theorem c34 : chk [D35] D34 t34 = true := by decide +kernel

theorem g34 : Good D34 := fun a ha => chk_sound a [D35] (refs_cons g35 refs_nil) t34 D34 c34 (by decide) ha

def D37 : List ℕ := [F, F, F, F, F, F, F, 1275068640, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2147024616, F, F, F, F, F, 2146975464]

set_option maxRecDepth 100000 in
def t37 : Nd :=
  (.n 24 32768 (.l 33159180 1275461873) .r)

set_option maxRecDepth 100000 in
theorem c37 : chk [D36] D37 t37 = true := by decide +kernel

theorem g37 : Good D37 := fun a ha => chk_sound a [D36] (refs_cons g36 refs_nil) t37 D37 c37 (by decide) ha

def D38 : List ℕ := [F, F, F, F, F, F, F, 33947872, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2147483368, F, F, F, F, F, 2147434216]

set_option maxRecDepth 100000 in
def t38 : Nd :=
  (.n 24 201375744 (.l 2113535502 33947889) (.l 49175 2147434216))

set_option maxRecDepth 100000 in
theorem c38 : chk [] D38 t38 = true := by decide +kernel

theorem g38 : Good D38 := fun a ha => chk_sound a [] refs_nil t38 D38 c38 (by decide) ha

def D40 : List ℕ := [1014480901, F, F, F, F, F, F, 2114191344, F, F, F, F, F, 261920, F, F, F, F, 67617571, F, F, F, F, F, F, 2055749626, F, F, F, F, 2050491164]

set_option maxRecDepth 100000 in
def t40 : Nd :=
  (.n 30 512 (.l 1572879 2114191344) (.n 30 256 (.l 1572879 2114191344) (.n 25 1073741824 (.l 2050490524
 67632931) (.n 25 536870912 (.l 2050490524 67632931) (.n 25 268435456 (.l 2050490524 67632931) (.n 25 134217728
 (.l 2050490524 67632931) (.n 18 802 (.l 2117599260 4718371) (.l 1014480901 42483706))))))))

set_option maxRecDepth 100000 in
theorem c40 : chk [] D40 t40 = true := by decide +kernel

theorem g40 : Good D40 := fun a ha => chk_sound a [] refs_nil t40 D40 c40 (by decide) ha

def D39 : List ℕ := [1014480901, F, F, F, F, F, F, 2114191344, F, F, F, F, F, 261920, F, F, F, F, 67617571, F, F, F, F, F, F, 2056798202, F, F, F, F, 2050491164]

set_option maxRecDepth 100000 in
def t39 : Nd :=
  (.n 25 1048576 (.l 37224476 2085093155) .r)

set_option maxRecDepth 100000 in
theorem c39 : chk [D40] D39 t39 = true := by decide +kernel

theorem g39 : Good D39 := fun a ha => chk_sound a [D40] (refs_cons g40 refs_nil) t39 D39 c39 (by decide) ha

def D41 : List ℕ := [F, F, F, F, F, F, F, 67551473, F, F, F, F, F, 234897379, F, F, F, F, F, F, F, F, F, F, 100646924, F, F, F, F, F, 2146975464]

set_option maxRecDepth 100000 in
def t41 : Nd :=
  (.n 24 67108864 .r (.l 33538060 234897379))

set_option maxRecDepth 100000 in
theorem c41 : chk [D35] D41 t41 = true := by decide +kernel

theorem g41 : Good D41 := fun a ha => chk_sound a [D35] (refs_cons g35 refs_nil) t41 D41 c41 (by decide) ha

def D42 : List ℕ := [F, F, F, F, F, F, F, 101105905, F, F, F, F, F, 1007697891, F, F, F, F, F, 32096268, F, F, F, F, 2046349064, F, F, F, F, F, 2147434472]

set_option maxRecDepth 100000 in
def t42 : Nd :=
  (.n 24 32768 (.l 32096268 1007697891) (.n 24 16384 (.l 32096268 1007697891) .r))

set_option maxRecDepth 100000 in
theorem c42 : chk [D1] D42 t42 = true := by decide +kernel

theorem g42 : Good D42 := fun a ha => chk_sound a [D1] (refs_cons g1 refs_nil) t42 D42 c42 (by decide) ha

def D45 : List ℕ := [F, F, F, F, F, F, F, 234881248, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2146992872, F, F, F, F, F, 2146960104]

set_option maxRecDepth 100000 in
def t45 : Nd :=
  (.n 24 32768 (.l 33159692 235274481) (.l 523543 2146960104))

set_option maxRecDepth 100000 in
theorem c45 : chk [] D45 t45 = true := by decide +kernel

theorem g45 : Good D45 := fun a ha => chk_sound a [] refs_nil t45 D45 c45 (by decide) ha

def D44 : List ℕ := [F, F, F, 503332366, F, F, F, 234930416, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2147009256, F, F, F, F, F, 2146960104]

set_option maxRecDepth 100000 in
def t44 : Nd :=
  (.n 7 16 (.l 2114059790 31850737) (.n 7 32768 (.l 503348750 557297) (.n 7 16384 (.l 2113945102 25215217) (.n
 24 16384 (.l 33159692 235274481) .r))))

set_option maxRecDepth 100000 in
theorem c44 : chk [D45] D44 t44 = true := by decide +kernel

theorem g44 : Good D44 := fun a ha => chk_sound a [D45] (refs_cons g45 refs_nil) t44 D44 c44 (by decide) ha

def D48 : List ℕ := [F, F, F, F, F, F, F, 1275085024, F, F, F, F, F, F, F, F, F, F, F, 403177998, F, F, F, F, 2147024616, F, F, F, F, F, 2146975464]

set_option maxRecDepth 100000 in
def t48 : Nd :=
  (.n 7 16384 (.l 403177998 65257713) .r)

set_option maxRecDepth 100000 in
theorem c48 : chk [D37] D48 t48 = true := by decide +kernel

theorem g48 : Good D48 := fun a ha => chk_sound a [D37] (refs_cons g37 refs_nil) t48 D48 c48 (by decide) ha

def D47 : List ℕ := [F, F, F, F, F, F, F, 1275117792, F, F, F, F, F, F, F, F, F, F, F, 403177486, F, F, F, F, 2147024616, F, F, F, F, F, 2146975464]

set_option maxRecDepth 100000 in
def t47 : Nd :=
  (.n 7 32768 (.l 403177486 1676132593) .r)

set_option maxRecDepth 100000 in
theorem c47 : chk [D48] D47 t47 = true := by decide +kernel

theorem g47 : Good D47 := fun a ha => chk_sound a [D48] (refs_cons g48 refs_nil) t47 D47 c47 (by decide) ha

def D46 : List ℕ := [F, F, F, F, F, F, F, 1308672240, F, F, F, F, F, F, F, F, F, F, F, 403177486, F, F, F, F, 2147024616, F, F, F, F, F, 2146975464]

set_option maxRecDepth 100000 in
def t46 : Nd :=
  (.n 7 16 (.l 403177486 1677181169) (.n 7 33554432 (.l 2013920782 66453745) .r))

set_option maxRecDepth 100000 in
theorem c46 : chk [D47] D46 t46 = true := by decide +kernel

theorem g46 : Good D46 := fun a ha => chk_sound a [D47] (refs_cons g47 refs_nil) t46 D46 c46 (by decide) ha

def D49 : List ℕ := [F, F, F, F, F, F, F, 133611761, F, F, F, F, F, F, F, F, F, F, F, 403243022, F, F, F, F, 2147009512, F, F, F, F, F, 2146960360]

set_option maxRecDepth 100000 in
def t49 : Nd :=
  (.n 7 67108864 .r (.l 403243022 66502897))

set_option maxRecDepth 100000 in
theorem c49 : chk [D33] D49 t49 = true := by decide +kernel

theorem g49 : Good D49 := fun a ha => chk_sound a [D33] (refs_cons g33 refs_nil) t49 D49 c49 (by decide) ha

def D51 : List ℕ := [F, F, F, F, F, F, F, F, 7931371, F, F, F, F, 30948835, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2113978900]

set_option maxRecDepth 100000 in
def t51 : Nd :=
  (.n 8 1024 (.l 2116076060 30948835) (.l 2113994260 7930347))

set_option maxRecDepth 100000 in
theorem c51 : chk [] D51 t51 = true := by decide +kernel

theorem g51 : Good D51 := fun a ha => chk_sound a [] refs_nil t51 D51 c51 (by decide) ha

def D50 : List ℕ := [F, F, F, F, F, F, F, F, 7945707, F, F, F, F, 30948835, F, F, F, F, F, 29884907, F, F, F, F, F, F, F, F, F, F, 2115027476]

set_option maxRecDepth 100000 in
def t50 : Nd :=
  (.n 8 2048 (.l 2117137940 29886955) (.n 8 8192 (.l 2117131796 29893099) (.n 8 4096 (.l 2117125652 29897195)
 (.n 30 1048576 (.l 2117136404 30347243) .r))))

set_option maxRecDepth 100000 in
theorem c50 : chk [D51] D50 t50 = true := by decide +kernel

theorem g50 : Good D50 := fun a ha => chk_sound a [D51] (refs_cons g51 refs_nil) t50 D50 c50 (by decide) ha

def D52 : List ℕ := [F, F, F, F, F, F, F, F, 7945707, F, F, F, F, 30948835, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2113978900]

set_option maxRecDepth 100000 in
def t52 : Nd :=
  (.n 8 8192 (.l 2114248212 7938539) (.n 8 4096 (.l 2114242068 7942635) (.n 8 2048 (.l 2114254356 7932395) .r)))

set_option maxRecDepth 100000 in
theorem c52 : chk [D51] D52 t52 = true := by decide +kernel

theorem g52 : Good D52 := fun a ha => chk_sound a [D51] (refs_cons g51 refs_nil) t52 D52 c52 (by decide) ha

def D53 : List ℕ := [F, F, F, 15843340, F, F, F, F, F, F, F, F, F, 18497523, F, F, F, F, F, 15319052, F, F, F, 14794764, F, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t53 : Nd :=
  (.n 13 524288 (.l 15843340 117981170) (.l 15319052 17973235))

set_option maxRecDepth 100000 in
theorem c53 : chk [] D53 t53 = true := by decide +kernel

theorem g53 : Good D53 := fun a ha => chk_sound a [] refs_nil t53 D53 c53 (by decide) ha

def D54 : List ℕ := [F, F, F, F, F, F, F, F, 7945707, F, F, F, F, 30948835, F, F, F, F, F, 6832107, 2140192788, F, F, F, F, F, F, F, F, F, 2115027476]

set_option maxRecDepth 100000 in
def t54 : Nd :=
  (.n 30 1048576 (.l 2140192788 6832107) .r)

set_option maxRecDepth 100000 in
theorem c54 : chk [D52] D54 t54 = true := by decide +kernel

theorem g54 : Good D54 := fun a ha => chk_sound a [D52] (refs_cons g52 refs_nil) t54 D54 c54 (by decide) ha

def D58 : List ℕ := [F, F, F, F, F, F, F, F, 1836523, F, F, F, F, 31473123, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2114175508]

set_option maxRecDepth 100000 in
def t58 : Nd :=
  (.n 8 1024 (.l 2114699804 31473123) (.l 2114190868 1835499))

set_option maxRecDepth 100000 in
theorem c58 : chk [] D58 t58 = true := by decide +kernel

theorem g58 : Good D58 := fun a ha => chk_sound a [] refs_nil t58 D58 c58 (by decide) ha

def D57 : List ℕ := [F, F, F, F, F, F, F, F, 1850859, F, F, F, F, 31473123, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2114175508]

set_option maxRecDepth 100000 in
def t57 : Nd :=
  (.n 8 8192 (.l 2114182676 1843691) (.n 8 4096 (.l 2114176532 1847787) (.n 8 2048 (.l 2114188820 1837547) .r)))

set_option maxRecDepth 100000 in
theorem c57 : chk [D58] D57 t57 = true := by decide +kernel

theorem g57 : Good D57 := fun a ha => chk_sound a [D58] (refs_cons g58 refs_nil) t57 D57 c57 (by decide) ha

def D56 : List ℕ := [F, F, F, F, F, F, F, F, 3685867, F, F, F, F, 32521699, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2113978900]

set_option maxRecDepth 100000 in
def t56 : Nd :=
  (.n 8 2097152 (.l 2114056860 31457571) (.n 13 1048576 .r .r))

set_option maxRecDepth 100000 in
theorem c56 : chk [D52, D57] D56 t56 = true := by decide +kernel

theorem g56 : Good D56 := fun a ha => chk_sound a [D52, D57] (refs_cons g52 (refs_cons g57 refs_nil)) t56 D56 c56 (by decide) ha

def D55 : List ℕ := [F, F, F, F, F, F, F, F, 3685867, F, F, F, F, 32521699, F, F, F, F, F, 26165227, F, F, F, F, F, F, F, F, F, F, 2115027476]

set_option maxRecDepth 100000 in
def t55 : Nd :=
  (.n 30 1048576 (.l 2117124116 26165227) .r)

set_option maxRecDepth 100000 in
theorem c55 : chk [D56] D55 t55 = true := by decide +kernel

theorem g55 : Good D55 := fun a ha => chk_sound a [D56] (refs_cons g56 refs_nil) t55 D55 c55 (by decide) ha

def D59 : List ℕ := [969523213, F, F, F, F, F, F, 101105905, F, F, F, F, F, 1007697891, F, F, F, F, F, 971620365, F, F, F, F, 2046349064, F, F, F, F, F, 2147434472]

set_option maxRecDepth 100000 in
def t59 : Nd :=
  (.n 19 2097152 .r (.n 13 1048576 (.l 969523213 103825394) .r))

set_option maxRecDepth 100000 in
theorem c59 : chk [D42, D8] D59 t59 = true := by decide +kernel

theorem g59 : Good D59 := fun a ha => chk_sound a [D42, D8] (refs_cons g42 (refs_cons g8 refs_nil)) t59 D59 c59 (by decide) ha

def D60 : List ℕ := [F, F, F, F, F, F, F, 2126970864, F, F, F, F, F, 5259233, F, F, F, F, F, 32096461, F, F, F, F, 32096460, F, F, F, F, F, 2128019440]

set_option maxRecDepth 100000 in
def t60 : Nd :=
  (.n 13 1 (.l 33538252 234897203) .r)

set_option maxRecDepth 100000 in
theorem c60 : chk [D22] D60 t60 = true := by decide +kernel

theorem g60 : Good D60 := fun a ha => chk_sound a [D22] (refs_cons g22 refs_nil) t60 D60 c60 (by decide) ha

def D61 : List ℕ := [805306373, F, F, 1072742637, 2081960766, F, F, 100712688, F, F, F, F, F, 2147483635, F, F, F, F, 2147468067, 1072283885, F, F, F, F, 2147009512, 2050506558, F, F, F, F, 1110967048]

set_option maxRecDepth 100000 in
def t61 : Nd :=
  (.n 18 4194304 .r (.n 18 16777216 .r (.n 18 8388608 .r (.n 18 2097152 (.l 947384453 1174409018) (.n 18 1048576
 (.l 941092869 1174409018) (.n 18 524288 (.l 941617157 1174409018) (.n 13 1073749794 (.l 1040908317 1073757986)
 (.n 3 128 (.l 838909973 1074216938) (.n 3 64 (.l 1040236565 1074216938) (.n 13 33554432 (.l 2015035421
 100679458) (.n 13 16 (.l 2014904333 100679474) (.n 13 8388608 (.l 2014904333 109068082) (.n 13 4194304 (.l
 2014904333 113262386) (.n 13 16777216 (.l 2014904333 117456690) (.n 13 2097152 (.l 2014904333 102776626) (.n
 13 131072 (.l 806879245 1177026546) (.n 13 32768 (.l 806879245 1174667250) (.n 3 100663328 (.l 2015096853
 100667178) (.n 13 344064 (.l 813170701 1200095218) (.n 3 32768 .r (.n 19 224 (.l 2114187285 528362) (.n 19
 100663296 .r (.n 24 100663520 (.l 805355541 1207910378) (.n 13 524288 (.l 972046349 101433330)
 .r))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c61 : chk [D2, D13, D32, D59] D61 t61 = true := by decide +kernel

theorem g61 : Good D61 := fun a ha => chk_sound a [D2, D13, D32, D59] (refs_cons g2 (refs_cons g13 (refs_cons g32 (refs_cons g59 refs_nil)))) t61 D61 c61 (by decide) ha

def D63 : List ℕ := [F, F, F, F, F, F, F, F, 7945707, F, F, F, F, 30424547, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2113978908]

set_option maxRecDepth 100000 in
def t63 : Nd :=
  (.n 30 8 (.l 2116075548 30425059) .r)

set_option maxRecDepth 100000 in
theorem c63 : chk [D52] D63 t63 = true := by decide +kernel

theorem g63 : Good D63 := fun a ha => chk_sound a [D52] (refs_cons g52 refs_nil) t63 D63 c63 (by decide) ha

def D66 : List ℕ := [1572877, F, F, F, F, F, F, F, F, F, F, F, F, 535298035, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2117795868]

set_option maxRecDepth 100000 in
def t66 : Nd :=
  (.n 13 1 (.l 2117795868 29376483) (.l 1572877 535298034))

set_option maxRecDepth 100000 in
theorem c66 : chk [] D66 t66 = true := by decide +kernel

theorem g66 : Good D66 := fun a ha => chk_sound a [] refs_nil t66 D66 c66 (by decide) ha

def D65 : List ℕ := [1572877, F, F, F, F, F, F, F, 1850859, F, F, F, F, 31473123, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2115224092]

set_option maxRecDepth 100000 in
def t65 : Nd :=
  (.n 30 1048576 .r (.n 30 8 .r .r))

set_option maxRecDepth 100000 in
theorem c65 : chk [D66, D57] D65 t65 = true := by decide +kernel

theorem g65 : Good D65 := fun a ha => chk_sound a [D66, D57] (refs_cons g66 (refs_cons g57 refs_nil)) t65 D65 c65 (by decide) ha

def D64 : List ℕ := [1048589, F, F, F, F, F, F, F, 1850859, F, F, F, F, 165690867, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2115224092]

set_option maxRecDepth 100000 in
def t64 : Nd :=
  (.n 13 134217728 (.l 7454749 402669538) (.n 13 16 (.l 142196749 126238706) .r))

set_option maxRecDepth 100000 in
theorem c64 : chk [D65] D64 t64 = true := by decide +kernel

theorem g64 : Good D64 := fun a ha => chk_sound a [D65] (refs_cons g65 refs_nil) t64 D64 c64 (by decide) ha

def D67 : List ℕ := [770069, F, F, 32505865, F, F, F, 101105905, F, F, F, F, F, 470302515, F, F, F, F, F, F, F, F, F, F, 267895020, F, F, F, F, F, 2117546112]

set_option maxRecDepth 100000 in
def t67 : Nd :=
  (.n 3 1 (.l 2117595284 29364011) (.n 24 134217728 .r (.n 24 64 (.l 33013836 470302643) (.n 24 128 (.l 33013900
 470302515) (.n 24 67108864 (.l 2014298133 133185514) (.n 24 33554464 (.l 770069 535838698) (.l 33013772
 470302707)))))))

set_option maxRecDepth 100000 in
theorem c67 : chk [D1] D67 t67 = true := by decide +kernel

theorem g67 : Good D67 := fun a ha => chk_sound a [D1] (refs_cons g1 refs_nil) t67 D67 c67 (by decide) ha

def D69 : List ℕ := [234930197, F, F, 503316494, F, F, F, 2113978608, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 536409064, F, F, F, F, F, 2147434472]

set_option maxRecDepth 100000 in
def t69 : Nd :=
  (.n 7 32784 (.l 503332878 8356081) (.n 24 224 (.l 234930197 301940714) (.n 7 16384 (.l 503316494 7913713)
 .r)))

set_option maxRecDepth 100000 in
theorem c69 : chk [D3] D69 t69 = true := by decide +kernel

theorem g69 : Good D69 := fun a ha => chk_sound a [D3] (refs_cons g3 refs_nil) t69 D69 c69 (by decide) ha

def D68 : List ℕ := [234930197, F, F, 503316526, F, F, F, 2113978608, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 536409064, F, F, F, F, F, 2147434472]

set_option maxRecDepth 100000 in
def t68 : Nd :=
  (.n 3 32 (.l 2115760149 3882) .r)

set_option maxRecDepth 100000 in
theorem c68 : chk [D69] D68 t68 = true := by decide +kernel

theorem g68 : Good D68 := fun a ha => chk_sound a [D69] (refs_cons g69 refs_nil) t68 D68 c68 (by decide) ha

def D71 : List ℕ := [234930197, F, F, 503316654, F, F, F, 2113978608, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 536409064, F, F, F, F, F, 2147434472]

set_option maxRecDepth 100000 in
def t71 : Nd :=
  (.n 3 128 (.l 264290325 1074216874) .r)

set_option maxRecDepth 100000 in
theorem c71 : chk [D68] D71 t71 = true := by decide +kernel

theorem g71 : Good D71 := fun a ha => chk_sound a [D68] (refs_cons g68 refs_nil) t71 D71 c71 (by decide) ha

def D70 : List ℕ := [234930197, F, F, 503316718, F, F, F, 2113978608, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 536409064, F, F, F, F, F, 2147434472]

set_option maxRecDepth 100000 in
def t70 : Nd :=
  (.n 3 64 (.l 264290325 1074216938) .r)

set_option maxRecDepth 100000 in
theorem c70 : chk [D71] D70 t70 = true := by decide +kernel

theorem g70 : Good D70 := fun a ha => chk_sound a [D71] (refs_cons g71 refs_nil) t70 D70 c70 (by decide) ha

def D74 : List ℕ := [F, F, F, F, F, F, F, 2122383344, F, F, F, F, F, 8404976, F, F, F, F, F, F, F, F, F, F, 33144844, F, F, F, F, F, 2123431928]

set_option maxRecDepth 100000 in
def t74 : Nd :=
  (.n 13 16 (.l 33144844 100679666) .r)

set_option maxRecDepth 100000 in
theorem c74 : chk [D30] D74 t74 = true := by decide +kernel

theorem g74 : Good D74 := fun a ha => chk_sound a [D30] (refs_cons g30 refs_nil) t74 D74 c74 (by decide) ha

def D73 : List ℕ := [33554437, F, F, F, 3146554, F, F, 2122383328, F, F, F, F, F, 536870899, F, F, F, F, 2113929186, F, F, F, F, F, 66633728, F, F, F, F, F, 2123382760]

set_option maxRecDepth 100000 in
def t73 : Nd :=
  (.n 24 33554432 .r (.n 13 33554432 .r (.n 13 1 .r (.n 18 536870912 (.l 575139973 1076888378) (.n 18 1073741824
 (.l 1313337477 3146554) (.n 13 16 .r (.l 33554461 503316450)))))))

set_option maxRecDepth 100000 in
theorem c73 : chk [D7, D5, D74] D73 t73 = true := by decide +kernel

theorem g73 : Good D73 := fun a ha => chk_sound a [D7, D5, D74] (refs_cons g7 (refs_cons g5 (refs_cons g74 refs_nil))) t73 D73 c73 (by decide) ha

def D72 : List ℕ := [33554437, 2080424178, F, F, 2083521338, F, F, 2122383328, F, F, F, F, F, 536870899, F, F, F, F, 2113929186, F, F, F, F, F, 66633728, F, F, F, F, F, 2123382760]

set_option maxRecDepth 100000 in
def t72 : Nd :=
  (.n 4 2080374818 (.l 35208973 2080424178) .r)

set_option maxRecDepth 100000 in
theorem c72 : chk [D73] D72 t72 = true := by decide +kernel

theorem g72 : Good D72 := fun a ha => chk_sound a [D73] (refs_cons g73 refs_nil) t72 D72 c72 (by decide) ha

def D75 : List ℕ := [F, 2113929251, F, F, F, F, F, 2147483624, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 536392456, F, F, F, F, F, 2147434472]

set_option maxRecDepth 100000 in
def t75 : Nd :=
  (.n 24 32768 (.l 33143820 2113929251) .r)

set_option maxRecDepth 100000 in
theorem c75 : chk [D7] D75 t75 = true := by decide +kernel

theorem g75 : Good D75 := fun a ha => chk_sound a [D7] (refs_cons g7 refs_nil) t75 D75 c75 (by decide) ha

def D79 : List ℕ := [33669133, F, F, 65126413, 2080391154, F, F, 2147483624, F, F, F, F, F, 536362803, F, F, F, F, F, F, F, F, F, F, 133742600, F, F, F, F, F, 2147434472]

set_option maxRecDepth 100000 in
def t79 : Nd :=
  (.n 13 2097168 (.l 35241997 2082488306) (.n 13 8388608 (.l 35241997 2088779762) (.n 13 4194304 (.l 35241997
 2092974066) (.n 13 16777216 (.l 35241997 2097168370) (.n 13 524288 (.l 66174989 2080915442) (.n 3 2097152 (.n
 24 32768 (.l 31555596 504905715) (.n 7 32768 (.l 133709838 134250737) (.n 24 16384 (.l 31539212 504938483)
 .r))) (.n 13 1048576 (.l 63029261 2083536882) .r)))))))

set_option maxRecDepth 100000 in
theorem c79 : chk [D4, D5] D79 t79 = true := by decide +kernel

theorem g79 : Good D79 := fun a ha => chk_sound a [D4, D5] (refs_cons g4 (refs_cons g5 refs_nil)) t79 D79 c79 (by decide) ha

def D78 : List ℕ := [33554437, F, F, 65126413, 2081439730, F, F, 2122383328, F, F, F, F, F, 536362803, F, F, F, F, 2113929186, F, F, F, F, F, 66633728, F, F, F, F, F, 2123382760]

set_option maxRecDepth 100000 in
def t78 : Nd :=
  (.n 4 1048576 .r .r)

set_option maxRecDepth 100000 in
theorem c78 : chk [D73, D79] D78 t78 = true := by decide +kernel

theorem g78 : Good D78 := fun a ha => chk_sound a [D73, D79] (refs_cons g73 (refs_cons g79 refs_nil)) t78 D78 c78 (by decide) ha

def D84 : List ℕ := [F, F, F, F, F, F, F, 2147021560, F, F, F, F, F, F, F, F, F, F, 507905, F, F, F, F, F, F, F, F, F, F, F, 2146972408]

set_option maxRecDepth 100000 in
def t84 : Nd :=
  (.n 7 49152 (.l 503316510 8372449) (.l 507911 2146972408))

set_option maxRecDepth 100000 in
theorem c84 : chk [] D84 t84 = true := by decide +kernel

theorem g84 : Good D84 := fun a ha => chk_sound a [] refs_nil t84 D84 c84 (by decide) ha

def D83 : List ℕ := [F, F, F, F, F, F, F, 264241392, F, F, F, F, F, F, F, F, F, F, 537378817, F, F, F, F, F, F, F, F, F, F, F, 2146972408]

set_option maxRecDepth 100000 in
def t83 : Nd :=
  (.n 18 536870912 (.l 1611134982 264241393) .r)

set_option maxRecDepth 100000 in
theorem c83 : chk [D84] D83 t83 = true := by decide +kernel

theorem g83 : Good D83 := fun a ha => chk_sound a [D84] (refs_cons g84 refs_nil) t83 D83 c83 (by decide) ha

def D82 : List ℕ := [F, F, F, F, F, F, F, 264241392, F, F, F, F, F, F, F, F, F, F, 1611120641, F, F, F, F, F, F, F, F, F, F, F, 2146972408]

set_option maxRecDepth 100000 in
def t82 : Nd :=
  (.n 18 1073741824 (.l 1074265606 1069547761) .r)

set_option maxRecDepth 100000 in
theorem c82 : chk [D83] D82 t82 = true := by decide +kernel

theorem g82 : Good D82 := fun a ha => chk_sound a [D83] (refs_cons g83 refs_nil) t82 D82 c82 (by decide) ha

def D81 : List ℕ := [F, F, F, F, F, F, F, 264257776, F, F, F, F, F, F, F, F, F, F, 1611120641, F, F, F, F, F, F, F, F, F, F, F, 2146972408]

set_option maxRecDepth 100000 in
def t81 : Nd :=
  (.n 7 16384 (.l 104348958 1615315169) .r)

set_option maxRecDepth 100000 in
theorem c81 : chk [D82] D81 t81 = true := by decide +kernel

theorem g81 : Good D81 := fun a ha => chk_sound a [D82] (refs_cons g82 refs_nil) t81 D81 c81 (by decide) ha

def D80 : List ℕ := [F, F, F, F, F, F, F, 264290544, F, F, F, F, F, F, F, F, F, F, 1611104257, F, F, F, F, F, F, F, F, F, F, F, 2146972408]

set_option maxRecDepth 100000 in
def t80 : Nd :=
  (.n 7 32768 (.l 103316766 1615298785) .r)

set_option maxRecDepth 100000 in
theorem c80 : chk [D81] D80 t80 = true := by decide +kernel

theorem g80 : Good D80 := fun a ha => chk_sound a [D81] (refs_cons g81 refs_nil) t80 D80 c80 (by decide) ha

def D85 : List ℕ := [F, F, F, F, F, F, F, 207864049, F, F, F, F, F, F, F, F, F, F, F, 101462030, F, F, F, F, 2147024616, F, F, F, F, F, 2146975464]

set_option maxRecDepth 100000 in
def t85 : Nd :=
  (.n 7 67108864 .r (.l 101462030 140755185))

set_option maxRecDepth 100000 in
theorem c85 : chk [D37] D85 t85 = true := by decide +kernel

theorem g85 : Good D85 := fun a ha => chk_sound a [D37] (refs_cons g37 refs_nil) t85 D85 c85 (by decide) ha

def D89 : List ℕ := [F, F, F, 26476559, F, F, F, 2116812528, F, F, F, F, F, 2637536, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2116812536]

set_option maxRecDepth 100000 in
def t89 : Nd :=
  (.n 30 8 (.l 2113978396 33046499) (.l 26476559 2116812528))

set_option maxRecDepth 100000 in
theorem c89 : chk [] D89 t89 = true := by decide +kernel

theorem g89 : Good D89 := fun a ha => chk_sound a [] refs_nil t89 D89 c89 (by decide) ha

def D90 : List ℕ := [F, F, F, F, F, F, F, 2122383344, F, F, F, F, F, 9961456, F, F, F, F, 74973155, F, F, F, F, F, 33144844, 2046820380, F, F, F, F, 2046820376]

set_option maxRecDepth 100000 in
def t90 : Nd :=
  (.n 13 1556480 (.l 2046820380 74973155) .r)

set_option maxRecDepth 100000 in
theorem c90 : chk [D74] D90 t90 = true := by decide +kernel

theorem g90 : Good D90 := fun a ha => chk_sound a [D74] (refs_cons g74 refs_nil) t90 D90 c90 (by decide) ha

def D88 : List ℕ := [F, F, F, 26476559, F, F, F, 2113994480, F, F, F, F, F, 28835824, F, F, F, F, 74973155, F, F, F, F, F, 33144844, 2046820380, F, F, F, F, 2046820376]

set_option maxRecDepth 100000 in
def t88 : Nd :=
  (.n 13 2097152 .r (.n 13 16777216 .r .r))

set_option maxRecDepth 100000 in
theorem c88 : chk [D89, D29, D90] D88 t88 = true := by decide +kernel

theorem g88 : Good D88 := fun a ha => chk_sound a [D89, D29, D90] (refs_cons g89 (refs_cons g29 (refs_cons g90 refs_nil))) t88 D88 c88 (by decide) ha

def D91 : List ℕ := [F, F, F, 32620556, F, F, F, 49376, F, F, F, F, F, 33554144, F, F, F, F, 67617506, 32096269, 2144387100, F, F, F, 29474828, 2050506526, F, F, F, F, 1108344848]

set_option maxRecDepth 100000 in
def t91 : Nd :=
  (.n 19 1 (.l 2117124116 4800491) .r)

set_option maxRecDepth 100000 in
theorem c91 : chk [D26] D91 t91 = true := by decide +kernel

theorem g91 : Good D91 := fun a ha => chk_sound a [D26] (refs_cons g26 refs_nil) t91 D91 c91 (by decide) ha

def D94 : List ℕ := [F, F, F, 32620556, F, F, F, 201375968, F, F, F, F, F, 2008023026, F, F, F, F, 67616994, F, 2144387100, F, F, F, 30523404, 2050506526, F, F, F, F, 1108344856]

set_option maxRecDepth 100000 in
def t94 : Nd :=
  (.n 13 1980104720 (.l 33144844 1980121074) (.n 13 524288 (.l 32620556 101203954) (.n 13 16777216 .r (.n 13
 8388608 .r .r))))

set_option maxRecDepth 100000 in
theorem c94 : chk [D28, D30, D31] D94 t94 = true := by decide +kernel

theorem g94 : Good D94 := fun a ha => chk_sound a [D28, D30, D31] (refs_cons g28 (refs_cons g30 (refs_cons g31 refs_nil))) t94 D94 c94 (by decide) ha

def D93 : List ℕ := [F, F, F, 32620556, F, F, F, 201375968, F, F, F, F, F, 2013265906, F, F, F, F, 508130, F, 2144387100, F, F, F, 30523404, 2050506526, F, F, F, F, 1107296280]

set_option maxRecDepth 100000 in
def t93 : Nd :=
  (.n 13 33539072 (.l 2113929244 33554403) .r)

set_option maxRecDepth 100000 in
theorem c93 : chk [D94] D93 t93 = true := by decide +kernel

theorem g93 : Good D93 := fun a ha => chk_sound a [D94] (refs_cons g94 refs_nil) t93 D93 c93 (by decide) ha

def D92 : List ℕ := [F, F, F, 32620556, F, F, F, 49376, F, F, F, F, F, 33554144, F, F, F, F, 67616994, 32096269, 2144387100, F, F, F, 29474828, 1915748382, F, F, F, F, 1108344856]

set_option maxRecDepth 100000 in
def t92 : Nd :=
  (.n 18 67108864 (.l 1915748382 206029025) (.n 30 8 .r .r))

set_option maxRecDepth 100000 in
theorem c92 : chk [D93, D91] D92 t92 = true := by decide +kernel

theorem g92 : Good D92 := fun a ha => chk_sound a [D93, D91] (refs_cons g93 (refs_cons g91 refs_nil)) t92 D92 c92 (by decide) ha

def D87 : List ℕ := [F, F, F, 26214412, F, F, F, 49376, F, F, F, F, F, 28835552, F, F, F, F, 67616994, 32096269, 2144387100, F, F, F, 29474828, 2049966110, F, F, F, F, 1108344856]

set_option maxRecDepth 100000 in
def t87 : Nd :=
  (.n 25 134217728 (.n 30 8 .r .r) .r)

set_option maxRecDepth 100000 in
theorem c87 : chk [D88, D91, D92] D87 t87 = true := by decide +kernel

theorem g87 : Good D87 := fun a ha => chk_sound a [D88, D91, D92] (refs_cons g88 (refs_cons g91 (refs_cons g92 refs_nil))) t87 D87 c87 (by decide) ha

def D95 : List ℕ := [F, 8175147, F, 32620556, F, F, F, 49376, F, F, F, F, F, 32767712, F, F, F, F, 491746, 32096269, 2144387100, F, F, F, 29474828, 2050506526, F, F, F, F, 1108345624]

set_option maxRecDepth 100000 in
def t95 : Nd :=
  (.n 30 8 .r (.n 1 32768 (.l 2117616412 491747) .r))

set_option maxRecDepth 100000 in
theorem c95 : chk [D93, D25] D95 t95 = true := by decide +kernel

theorem g95 : Good D95 := fun a ha => chk_sound a [D93, D25] (refs_cons g93 (refs_cons g25 refs_nil)) t95 D95 c95 (by decide) ha

def D96 : List ℕ := [F, 74957027, F, 32620556, F, F, F, 49376, F, F, F, F, F, 33554144, F, F, F, F, 67616994, 32096269, 2144387100, F, F, F, 29474828, 2046821148, F, F, F, F, 2047869724]

set_option maxRecDepth 100000 in
def t96 : Nd :=
  (.n 30 1048576 .r (.l 2046821148 74957027))

set_option maxRecDepth 100000 in
theorem c96 : chk [D91] D96 t96 = true := by decide +kernel

theorem g96 : Good D96 := fun a ha => chk_sound a [D91] (refs_cons g91 refs_nil) t96 D96 c96 (by decide) ha

def D97 : List ℕ := [F, 8325163, F, 26214412, F, F, F, 49376, F, F, F, F, F, 33029856, F, F, F, F, 67616994, 32096269, 2144387100, F, F, F, 29474828, 2049966110, F, F, F, F, 1108345368]

set_option maxRecDepth 100000 in
def t97 : Nd :=
  (.n 30 512 (.l 2113992596 8325163) (.n 13 4194304 .r .r))

set_option maxRecDepth 100000 in
theorem c97 : chk [D23, D87] D97 t97 = true := by decide +kernel

theorem g97 : Good D97 := fun a ha => chk_sound a [D23, D87] (refs_cons g23 (refs_cons g87 refs_nil)) t97 D97 c97 (by decide) ha

def D86 : List ℕ := [174112789, 7732779, F, 26214412, F, F, F, 33603824, F, F, F, F, F, 33292001, F, F, F, F, 67568610, 32096269, 2144387100, F, F, F, 29409280, 2047869726, F, F, F, F, 1108345608]

set_option maxRecDepth 100000 in
def t86 : Nd :=
  (.n 13 1 (.l 33144844 2047229747) (.n 13 524288 (.l 32620556 2047754035) (.n 13 8388608 .r (.n 13 16777216 .r
 (.n 13 4194304 .r (.n 7 33554432 .r (.n 7 16 (.l 33144844 235274481) (.n 18 512 (.l 503316510 1619001313) (.n
 18 256 (.l 503316510 1619001313) (.n 1 65536 (.l 174112789 67567842) (.n 1 48648 (.n 18 67108864 (.n 30 768
 (.l 34078751 2113404896) (.n 25 1879048962 (.l 1912603422 209699041) .r)) .r) (.n 25 512 .r (.n 25 256 .r (.n
 18 67108864 (.n 25 1048576 (.l 36700190 206029025) (.n 25 2 (.l 33554462 209699041) .r)) (.n 30 8 .r (.n 1
 16384 (.l 2146972444 508130) (.n 30 512 .r (.n 30 256 (.l 2122576276 8130091) .r))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c86 : chk [D30, D28, D23, D3, D87, D95, D96, D93, D97, D91] D86 t86 = true := by decide +kernel

theorem g86 : Good D86 := fun a ha => chk_sound a [D30, D28, D23, D3, D87, D95, D96, D93, D97, D91] (refs_cons g30 (refs_cons g28 (refs_cons g23 (refs_cons g3 (refs_cons g87 (refs_cons g95 (refs_cons g96 (refs_cons g93 (refs_cons g97 (refs_cons g91 refs_nil)))))))))) t86 D86 c86 (by decide) ha

def D77 : List ℕ := [33554437, 7732779, F, 26214413, 2081439730, F, F, 100712672, F, F, F, F, F, 66600497, F, F, F, F, 2080834530, 65650701, 2144387100, F, F, F, 62963712, 2047869758, F, F, F, F, 1108345352]

set_option maxRecDepth 100000 in
def t77 : Nd :=
  (.n 3 1 .r (.n 18 134217728 .r (.n 18 1073741824 .r (.n 7 67108864 .r (.n 25 32 (.l 7864335 58966256) (.n 7
 33554432 .r (.n 18 536870912 .r (.n 18 268435456 (.l 100663326 838844641) (.n 19 33554432 .r (.n 24 33554432
 .r (.n 13 34078736 (.l 32620556 34226163) .r)))))))))))

set_option maxRecDepth 100000 in
theorem c77 : chk [D78, D9, D80, D37, D38, D85, D35, D86] D77 t77 = true := by decide +kernel

theorem g77 : Good D77 := fun a ha => chk_sound a [D78, D9, D80, D37, D38, D85, D35, D86] (refs_cons g78 (refs_cons g9 (refs_cons g80 (refs_cons g37 (refs_cons g38 (refs_cons g85 (refs_cons g35 (refs_cons g86 refs_nil)))))))) t77 D77 c77 (by decide) ha

def D76 : List ℕ := [33554437, 7343659, F, 26214413, 2081439730, F, F, 100712672, F, F, F, F, F, 66600497, F, F, F, F, 2080834530, 65650701, 2144387100, F, F, F, 62963712, 2047869758, F, F, F, F, 1108345608]

set_option maxRecDepth 100000 in
def t76 : Nd :=
  (.n 30 256 (.l 2139353492 7867947) .r)

set_option maxRecDepth 100000 in
theorem c76 : chk [D77] D76 t76 = true := by decide +kernel

theorem g76 : Good D76 := fun a ha => chk_sound a [D77] (refs_cons g77 refs_nil) t76 D76 c76 (by decide) ha

def D98 : List ℕ := [33554437, 7352875, F, 26214413, 2081439730, F, F, 100712672, F, F, F, F, F, 66600497, F, F, F, F, 2080834530, 65650701, 2144387100, F, F, F, 62963712, 2047869758, F, F, F, F, 1108345608]

set_option maxRecDepth 100000 in
def t98 : Nd :=
  (.n 30 256 (.l 2139342228 7877163) .r)

set_option maxRecDepth 100000 in
theorem c98 : chk [D77] D98 t98 = true := by decide +kernel

theorem g98 : Good D98 := fun a ha => chk_sound a [D77] (refs_cons g77 refs_nil) t98 D98 c98 (by decide) ha

def D103 : List ℕ := [F, F, F, F, F, F, F, 1308672240, F, F, F, F, F, F, F, F, F, F, F, F, 2081963534, F, F, F, 2147024616, F, F, F, F, F, 2146975464]

set_option maxRecDepth 100000 in
def t103 : Nd :=
  (.n 7 33554432 .r (.n 7 32784 (.l 2082045454 65437937) (.n 7 16384 (.l 2081963534 65061105) .r)))

set_option maxRecDepth 100000 in
theorem c103 : chk [D38, D37] D103 t103 = true := by decide +kernel

theorem g103 : Good D103 := fun a ha => chk_sound a [D38, D37] (refs_cons g38 (refs_cons g37 refs_nil)) t103 D103 c103 (by decide) ha

def D102 : List ℕ := [F, 4194027, F, F, F, F, F, 1308672240, F, F, F, F, F, F, F, F, F, F, F, F, 2081963532, F, F, F, 2147024616, F, F, F, F, F, 2115518344]

set_option maxRecDepth 100000 in
def t102 : Nd :=
  (.n 30 1048576 .r (.n 1 2097152 (.l 2114584476 32505891) (.n 1 32768 (.l 2115534732 31686707) (.n 1 16384 (.l
 2115518348 31703091) (.n 30 256 (.l 2113978644 2047723) .r)))))

set_option maxRecDepth 100000 in
theorem c102 : chk [D103] D102 t102 = true := by decide +kernel

theorem g102 : Good D102 := fun a ha => chk_sound a [D103] (refs_cons g103 refs_nil) t102 D102 c102 (by decide) ha

def D105 : List ℕ := [F, F, F, 2097160, 5242896, F, F, 49376, F, F, F, F, F, 20463603, F, F, F, F, 2116550627, 11534307, 5242896, 10600448, 22069492, 10600673, F, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t105 : Nd :=
  (.n 18 2113929217 (.l 15728668 2131214561) (.n 21 8388608 (.n 22 49392 (.l 27262991 5816560) (.n 23 1 (.l
 22462484 10552299) (.n 13 2621440 (.l 22020124 11534307) (.n 23 224 (.l 22200340 10555371) (.l 14794764
 17842163))))) (.n 13 2097152 (.l 14155804 19398627) (.l 2211852 30949363))))

set_option maxRecDepth 100000 in
theorem c105 : chk [] D105 t105 = true := by decide +kernel

theorem g105 : Good D105 := fun a ha => chk_sound a [] refs_nil t105 D105 c105 (by decide) ha

def D104 : List ℕ := [F, F, F, 2097160, 1048592, F, F, 49392, F, F, F, F, F, 268435443, F, F, F, F, 2114207523, 11534083, 38797328, 262193377, 256950516, 245416161, F, F, F, F, F, F, 2123431928]

set_option maxRecDepth 100000 in
def t104 : Nd :=
  (.n 13 134217728 (.l 3915932 2013282082) (.n 13 67108864 (.l 3915932 2080390946) (.n 13 33554432 (.l 3915932
 2046836515) (.n 13 8388608 .r (.n 13 4194304 .r (.n 13 262144 (.l 3915932 2114207523) (.n 13 131072 (.l
 3784860 2114338595) (.n 13 65536 (.l 3719324 2114404131) (.n 13 32768 (.l 3686556 2114436899) (.n 13 16384 (.l
 3670172 2114453283) (.n 21 201326592 (.l 473497614 29409521) (.n 20 33554432 (.l 504954894 31506673) (.n 21
 33554432 (.l 507052046 29409521) (.n 21 1 (.l 13680660 19334123) (.n 21 16777216 (.l 13680660 19334123) (.n 22
 134217728 (.l 410583054 25215217) (.n 22 67108864 (.l 477691918 25215217) (.n 22 33554432 (.l 511246350
 25215217) (.n 23 134217728 (.l 418971662 16826609) (.n 23 67108864 (.l 486080526 16826609) (.n 23 33554432 (.l
 519634958 16826609) (.n 21 224 (.l 14413844 2015629290) (.n 7 32768 .r (.n 7 16384 .r (.n 21 49152 (.l 3799052
 29360369) (.n 22 240 (.l 2142240527 5243120) (.n 23 16384 (.l 16381964 16777457) (.n 23 32768 (.l 16381964
 16777457) (.l 22069268 10502123)))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c104 : chk [D30, D23, D105] D104 t104 = true := by decide +kernel

theorem g104 : Good D104 := fun a ha => chk_sound a [D30, D23, D105] (refs_cons g30 (refs_cons g23 (refs_cons g105 refs_nil))) t104 D104 c104 (by decide) ha

def D101 : List ℕ := [F, 4194027, F, 2097160, 1048592, F, F, 49392, F, F, F, F, F, 2147483635, F, F, F, F, 2114207523, 267386851, 240123952, 262193377, 256950516, 245416161, 2147024616, F, F, F, F, F, 2114994056]

set_option maxRecDepth 100000 in
def t101 : Nd :=
  (.n 19 4194305 (.l 3194900 29950955) (.n 19 16777216 (.l 3194900 2144288747) (.n 19 33554432 (.l 2114519822
 32555249) (.n 19 67108864 (.l 2080965390 32555249) (.n 19 134217728 (.l 2080965390 32555249) (.n 20 67108864
 .r (.n 19 224 (.l 3403796 2014056426) (.n 20 32 (.l 2145861391 1622256) (.n 20 134217728 .r (.n 13 268435456
 (.l 3915932 2013282082) (.n 13 1073741824 (.l 3915932 2013282082) (.n 13 536870912 (.l 3915932 2013282082)
 .r))))))))))))

set_option maxRecDepth 100000 in
theorem c101 : chk [D102, D104] D101 t101 = true := by decide +kernel

theorem g101 : Good D101 := fun a ha => chk_sound a [D102, D104] (refs_cons g102 (refs_cons g104 refs_nil)) t101 D101 c101 (by decide) ha

def D100 : List ℕ := [33554437, 37748459, F, 65060872, 2081423666, F, F, 100712672, F, F, F, F, F, 536870707, F, F, F, F, 2080637730, 267386851, 265338928, 262193377, 256950516, 245416161, 133742600, 2050506558, F, F, F, F, 1108869896]

set_option maxRecDepth 100000 in
def t100 : Nd :=
  (.n 13 507904 (.l 35127309 2080899042) (.n 3 16384 .r (.n 3 32768 .r (.n 4 2080375074 .r (.n 3 33554432 .r (.n
 30 524288 (.l 2114633876 32587563) (.n 1 33554432 (.l 28569748 306184227) (.n 3 29360128 (.l 3326100
 1908490027) (.n 7 67108864 .r (.n 7 33554432 .r (.n 20 25214992 (.l 26931220 6361067) .r)))))))))))

set_option maxRecDepth 100000 in
theorem c100 : chk [D13, D79, D69, D3, D101] D100 t100 = true := by decide +kernel

theorem g100 : Good D100 := fun a ha => chk_sound a [D13, D79, D69, D3, D101] (refs_cons g13 (refs_cons g79 (refs_cons g69 (refs_cons g3 (refs_cons g101 refs_nil))))) t100 D100 c100 (by decide) ha

def D99 : List ℕ := [33554437, 37748459, F, 65060872, 2081423666, F, F, 100712672, F, F, F, F, F, 536870707, F, F, F, F, 2084307746, 267386851, 265338928, 262193377, 256950516, 245416161, 133742600, 2050506558, F, F, F, F, 1108869896]

set_option maxRecDepth 100000 in
def t99 : Nd :=
  (.n 18 204996608 (.n 18 67108864 .r .r) .r)

set_option maxRecDepth 100000 in
theorem c99 : chk [D100, D9] D99 t99 = true := by decide +kernel

theorem g99 : Good D99 := fun a ha => chk_sound a [D100, D9] (refs_cons g100 (refs_cons g9 refs_nil)) t99 D99 c99 (by decide) ha

def D106 : List ℕ := [F, F, F, F, 49680, F, F, 8453872, 2121809379, F, F, F, F, 2147483635, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t106 : Nd :=
  (.n 13 10535632 (.l 2136932623 10551024) (.n 13 17235968 (.l 2121793807 25689840) (.l 115228 2121809379)))

set_option maxRecDepth 100000 in
theorem c106 : chk [] D106 t106 = true := by decide +kernel

theorem g106 : Good D106 := fun a ha => chk_sound a [] refs_nil t106 D106 c106 (by decide) ha

def D107 : List ℕ := [2113990677, F, F, F, F, F, F, F, 100794866, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 33473514, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t107 : Nd :=
  (.n 24 49152 (.l 33157132 100794866) (.l 2113990677 33424362))

set_option maxRecDepth 100000 in
theorem c107 : chk [] D107 t107 = true := by decide +kernel

theorem g107 : Good D107 := fun a ha => chk_sound a [] refs_nil t107 D107 c107 (by decide) ha

def D109 : List ℕ := [245765, F, F, F, F, F, F, 2114191344, F, F, F, F, F, 261921, F, F, F, F, 67617571, F, F, F, F, F, 536408296, 2055749626, F, F, F, F, 2050491144]

set_option maxRecDepth 100000 in
def t109 : Nd :=
  (.n 24 64 (.l 33030220 268697523) (.n 24 128 (.l 33030284 268697395) (.n 13 16384 .r (.n 24 16384 (.l 33046540
 2114436915) (.n 24 32 (.l 245781 536362986) (.n 7 16 (.l 536866830 1610612977) (.n 13 1 .r .r)))))))

set_option maxRecDepth 100000 in
theorem c109 : chk [D40, D6] D109 t109 = true := by decide +kernel

theorem g109 : Good D109 := fun a ha => chk_sound a [D40, D6] (refs_cons g40 (refs_cons g6 refs_nil)) t109 D109 c109 (by decide) ha

def D114 : List ℕ := [F, F, F, 10960875, F, F, F, 2114978032, F, F, F, F, F, F, F, F, F, F, F, 2690826, 2119172144, 10960683, 2136522804, 10960875, F, F, F, F, F, F, 2114977808]

set_option maxRecDepth 100000 in
def t114 : Nd :=
  (.n 20 32 (.l 32505615 2114978032) (.n 21 32 (.l 2127609876 2691050) (.n 22 48 (.l 28311311 2119172336) (.l
 2136522772 10960875))))

set_option maxRecDepth 100000 in
theorem c114 : chk [] D114 t114 = true := by decide +kernel

theorem g114 : Good D114 := fun a ha => chk_sound a [] refs_nil t114 D114 c114 (by decide) ha

def D113 : List ℕ := [F, F, F, 31526891, F, F, F, 2114978032, F, F, F, F, F, F, F, F, F, F, F, 32051179, 2144337968, 27737899, 2136522804, 10960875, F, F, F, F, F, F, 2114977808]

set_option maxRecDepth 100000 in
def t113 : Nd :=
  (.n 3 4194304 (.l 2117136532 29429547) (.n 3 16777216 (.l 2117136532 29429547) (.n 3 8388608 (.l 2117136532
 29429547) (.n 19 4194305 (.l 2117124116 29954027) (.n 19 16777216 (.l 2117124116 29954027) (.n 19 8388608 (.l
 2117124116 29954027) (.n 20 8388608 (.l 2123427860 23138283) (.n 20 16777216 (.l 2131816468 6361067) (.n 3 224
 (.l 2117136404 29429739) (.n 21 16777216 (.l 19398415 2128085232) (.n 19 224 (.l 2117124116 593898)
 .r)))))))))))

set_option maxRecDepth 100000 in
theorem c113 : chk [D114] D113 t113 = true := by decide +kernel

theorem g113 : Good D113 := fun a ha => chk_sound a [D114] (refs_cons g114 refs_nil) t113 D113 c113 (by decide) ha

def D112 : List ℕ := [F, 31407659, F, 31526891, F, F, F, 2113929456, F, F, F, F, F, F, F, F, F, F, 33553671, 32051179, 2144337968, 27737899, 2136522804, 10960875, F, F, F, F, F, F, 2114978584]

set_option maxRecDepth 100000 in
def t112 : Nd :=
  (.n 30 256 (.l 2116075924 31407659) (.n 30 520 (.l 33553671 2113929976) .r))

set_option maxRecDepth 100000 in
theorem c112 : chk [D113] D112 t112 = true := by decide +kernel

theorem g112 : Good D112 := fun a ha => chk_sound a [D113] (refs_cons g113 refs_nil) t112 D112 c112 (by decide) ha

def D115 : List ℕ := [2014969485, 31407675, F, 31526891, F, F, F, 2113929456, F, F, F, F, F, F, F, F, F, F, 33553671, 32051179, 2144337968, 27737899, 2136522804, 10960875, F, F, F, F, F, F, 2114978584]

set_option maxRecDepth 100000 in
def t115 : Nd :=
  (.n 1 16 (.l 2014969485 132120626) .r)

set_option maxRecDepth 100000 in
theorem c115 : chk [D112] D115 t115 = true := by decide +kernel

theorem g115 : Good D115 := fun a ha => chk_sound a [D112] (refs_cons g112 refs_nil) t115 D115 c115 (by decide) ha

def D111 : List ℕ := [68173709, 268435002, F, 266457067, F, F, F, 100712688, F, F, F, F, F, F, F, F, F, F, 1540096, 266981355, 2144387312, 262668267, 2136522996, 245891051, 1341703144, F, F, F, F, F, 2115502856]

set_option maxRecDepth 100000 in
def t111 : Nd :=
  (.n 20 49152 (.l 2093188 1616908091) (.n 20 64 (.l 2093252 2015366971) (.n 20 128 (.l 2093188 2015366971) (.n
 21 49152 (.l 4190340 1614810939) (.n 21 64 (.l 4190404 2013269819) (.n 21 128 (.l 4190340 2013269819) (.n 22
 64 (.l 8384708 2013269819) (.n 22 128 (.l 8384644 2013269819) (.n 23 49152 (.l 16773252 1610616635) (.n 24
 49152 (.l 33550468 1610616635) (.n 7 100663296 (.l 523287 2146960360) (.n 3 67108864 (.l 469762318 1677705457)
 (.n 3 33554432 (.l 503390222 29802737) (.n 3 134217728 (.l 2013266702 67092721) (.n 19 134217728 (.l
 2013790990 66568433) (.n 19 67108864 (.l 470286606 1677181169) (.n 19 33554432 (.l 503914510 29802737) (.n 7
 32768 (.l 505446174 1637318881) (.n 7 16384 (.l 505954078 1637335265) (.n 3 16384 (.l 507918 264765681) (.n 3
 32768 (.l 507918 264765681) (.n 19 49152 (.l 1032206 264241393) (.n 30 524288 (.l 2114502676 32980971) (.n 21
 134217728 (.l 2017443854 62914801) (.n 21 67108864 (.l 2084552718 62914801) (.n 21 33554432 (.l 1983382286
 164086001) (.n 23 134217728 (.l 2030026766 50331889) (.n 23 67108864 (.l 2097135630 50331889) (.n 23 33554432
 (.l 1996079886 151388401) (.n 24 134217728 .r (.n 24 67108864 (.l 2113912846 33554673) (.n 24 33554432 (.l
 2012857102 134611185) (.n 0 67108864 (.l 1040236565 1107247082) (.n 1 67108864 (.l 2016542621 67108898) (.n 1
 134217728 (.l 1647443869 402653218) (.n 1 2097152 (.l 135921549 1189216306) (.n 1 33554432 (.l 2016542621
 100663330) (.n 1 1048576 .r (.n 1 262144 .r (.n 1 131072 .r (.n 1 65536 .r (.n 1 32768 (.l 2014871437
 100892722) (.n 1 16384 (.l 941113229 1205911602) (.n 0 256 (.l 941080965 1206402618)
 .r))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c111 : chk [D1, D112, D115] D111 t111 = true := by decide +kernel

theorem g111 : Good D111 := fun a ha => chk_sound a [D1, D112, D115] (refs_cons g1 (refs_cons g112 (refs_cons g115 refs_nil))) t111 D111 c111 (by decide) ha

def D110 : List ℕ := [68239245, 268435002, F, 266457067, F, F, F, 100712688, F, F, F, F, F, F, F, F, F, F, 1540096, 266981355, 2144387312, 262668267, 2136522996, 245891051, 1341703144, F, F, F, F, F, 2115502856]

set_option maxRecDepth 100000 in
def t110 : Nd :=
  (.n 0 65536 (.l 941092869 1174409018) .r)

set_option maxRecDepth 100000 in
theorem c110 : chk [D111] D110 t110 = true := by decide +kernel

theorem g110 : Good D110 := fun a ha => chk_sound a [D111] (refs_cons g111 refs_nil) t110 D110 c110 (by decide) ha

def D117 : List ℕ := [67125005, 268435002, F, 266391531, F, F, F, 100712688, F, F, F, F, F, F, F, F, F, F, 1015808, 266981355, 2144387312, 262668267, 2136522996, 245891051, 267436256, F, F, F, F, F, 2115502856]

set_option maxRecDepth 100000 in
def t117 : Nd :=
  (.n 19 49152 (.l 1044612 1617956667) (.n 20 49152 (.l 2093188 1616908091) (.n 20 64 (.l 2093252 2015366971)
 (.n 20 128 (.l 2093188 2015366971) (.n 21 49152 (.l 4190340 1614810939) (.n 21 64 (.l 4190404 2013269819) (.n
 21 128 (.l 4190340 2013269819) (.n 22 64 (.l 8384708 2013269819) (.n 22 128 (.l 8384644 2013269819) (.n 23
 49152 (.l 16773252 1610616635) (.n 24 49152 (.l 33550468 1610616635) (.n 7 32768 (.l 505446174 1642037473) (.n
 7 16384 (.l 505429790 1642053857) (.n 3 49152 (.l 507918 264241393) (.n 7 100663296 (.l 523287 2146960360) (.n
 3 134217728 (.l 2080375566 65519857) (.n 3 67108864 (.l 469762830 63422705) (.n 3 33554432 (.l 2113929998
 31965425) (.n 30 524288 (.l 2114514964 32509931) (.n 21 67108864 (.l 2084159502 62914801) (.n 21 33554432 (.l
 2117600014 29868273) (.n 21 134217728 (.l 2016936718 63422705) (.n 23 134217728 (.l 2029519630 50839793) (.n
 23 67108864 (.l 2096742414 50331889) (.n 23 33554432 (.l 2130182926 17285361) (.n 24 201326592 (.l 2113405710
 34062577) (.n 24 33554432 (.l 2146960142 508145) (.n 0 67108864 (.l 1040236565 1107247082) (.n 19 67108864 (.l
 2081013774 62914801) (.n 19 33554432 (.l 2114454286 31965425) (.n 19 134217728 (.l 2013790990 66568433) (.n 1
 3145728 (.l 135003933 133169378) (.n 1 67108864 (.l 2013527965 67108898) (.n 1 33554432 (.l 2013527965
 100663330) (.n 1 134217728 (.l 1644429213 402653218) (.n 1 524288 .r (.n 1 262144 .r (.n 1 131072 .r (.n 1
 65536 .r (.n 1 32768 (.l 2014871437 130252850) (.n 1 16384 (.l 941113229 1205911602) (.n 0 256 (.l 941605253
 1205878330) .r))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c117 : chk [D112, D115] D117 t117 = true := by decide +kernel

theorem g117 : Good D117 := fun a ha => chk_sound a [D112, D115] (refs_cons g112 (refs_cons g115 refs_nil)) t117 D117 c117 (by decide) ha

def D116 : List ℕ := [67190541, 268435002, F, 266391531, F, F, F, 100712688, F, F, F, F, F, F, F, F, F, F, 1015808, 266981355, 2144387312, 262668267, 2136522996, 245891051, 267436256, F, F, F, F, F, 2115502856]

set_option maxRecDepth 100000 in
def t116 : Nd :=
  (.n 0 65536 (.l 941617157 1174409018) .r)

set_option maxRecDepth 100000 in
theorem c116 : chk [D117] D116 t116 = true := by decide +kernel

theorem g116 : Good D116 := fun a ha => chk_sound a [D117] (refs_cons g117 refs_nil) t116 D116 c116 (by decide) ha

def D120 : List ℕ := [F, 33308203, F, 31932395, F, F, F, 2113929464, F, F, F, F, F, F, F, F, F, F, 2605063, 32444395, 2144338160, 27725802, 2136473848, 10960875, F, F, F, F, F, F, 2114978584]

set_option maxRecDepth 100000 in
def t120 : Nd :=
  (.n 20 8388848 (.l 23591943 2123891704) (.n 20 16777216 (.l 6814727 2140668920) (.n 21 16777216 (.l 19397639
 2128086008) (.n 30 256 (.l 2114175380 33308203) (.n 30 8 (.l 33554183 2113929464) (.n 30 512 (.l 6799367
 2139635448) (.n 3 4194304 (.l 2117136532 29429547) (.n 3 25165824 (.l 2117136532 29429547) (.n 19 4194305 (.l
 2117124116 30359531) (.n 19 16777216 (.l 2117124116 30359531) (.n 19 8388608 (.l 2117124116 30359531) (.n 22
 16777216 (.l 2136522772 10960875) (.n 21 8388608 (.l 27787015 2119696632) (.l 2127609876 3084266))))))))))))))

set_option maxRecDepth 100000 in
theorem c120 : chk [] D120 t120 = true := by decide +kernel

theorem g120 : Good D120 := fun a ha => chk_sound a [] refs_nil t120 D120 c120 (by decide) ha

def D119 : List ℕ := [603996045, 264240698, F, 266862571, F, F, F, 100712688, F, F, F, F, F, F, F, F, F, F, 2588672, 267374571, 2144387312, 262655979, 2136523000, 245891051, 2147024872, F, F, F, F, F, 2115502856]

set_option maxRecDepth 100000 in
def t119 : Nd :=
  (.n 21 49152 (.l 4190340 1639976763) (.n 22 49152 (.l 8384644 1635782459) (.n 23 49152 (.l 16773252
 1627393851) (.n 24 49152 (.l 33550468 1610616635) (.n 7 32768 (.l 101219358 31949025) (.n 7 16384 (.l
 101202974 31965409) (.n 3 16384 (.l 507916 1334313201) (.n 3 32768 (.l 507916 1334313201) (.n 19 49152 (.l
 1032204 1333788913) (.n 20 49152 (.l 2080780 1333788913) (.n 21 1 (.l 2620423 2144863224) (.n 7 100663296 (.l
 49175 2147434472) (.n 3 234881024 (.l 503431182 1644036337) (.n 19 134217728 (.l 403292174 1677066481) (.n 19
 67108864 (.l 67633166 2079834353) (.n 19 33554432 (.l 101187598 2046279921) (.n 21 134217728 (.l 2017443854
 58720497) (.n 21 67108864 (.l 2084552718 58720497) (.n 21 33554432 (.l 2117600014 29868273) (.n 23 134217728
 (.l 2030026766 50331889) (.n 23 67108864 (.l 2097135630 50331889) (.n 23 33554432 (.l 2130182926 17285361) (.n
 24 134217728 .r (.n 24 67108864 (.l 2113912846 33554673) (.n 24 33554432 (.l 2146960142 508145) (.n 0 67108864
 (.l 235388949 1912094698) (.n 30 524288 (.l 2114502676 32980971) (.n 1 67108864 (.l 2013527965 67108898) (.n 1
 33554432 (.l 2013527965 100663330) (.n 1 134217728 (.l 1644429213 402653218) (.n 1 2097152 .r (.n 1 262144 .r
 (.n 1 131072 (.l 941129613 1189478450) (.n 1 65536 (.l 2014871437 113442866) (.n 1 32768 (.l 2014871437
 100892722) (.n 1 16384 (.l 941113229 1205911602) (.n 1 1048576 .r (.n 0 256 (.l 946323845 1200111162) (.n 1 16
 (.l 2014969485 132120626) .r)))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c119 : chk [D1, D120] D119 t119 = true := by decide +kernel

theorem g119 : Good D119 := fun a ha => chk_sound a [D1, D120] (refs_cons g1 (refs_cons g120 refs_nil)) t119 D119 c119 (by decide) ha

def D118 : List ℕ := [604061581, 264240698, F, 266862571, F, F, F, 100712688, F, F, F, F, F, F, F, F, F, F, 2588672, 267374571, 2144387312, 262655979, 2136523000, 245891051, 2147024872, F, F, F, F, F, 2115502856]

set_option maxRecDepth 100000 in
def t118 : Nd :=
  (.n 0 65536 (.l 947384453 1174409018) .r)

set_option maxRecDepth 100000 in
theorem c118 : chk [D119] D118 t118 = true := by decide +kernel

theorem g118 : Good D118 := fun a ha => chk_sound a [D119] (refs_cons g119 refs_nil) t118 D118 c118 (by decide) ha

def D121 : List ℕ := [941178381, F, F, F, F, F, F, F, 132563443, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2114534940]

set_option maxRecDepth 100000 in
def t121 : Nd :=
  (.n 8 1 (.l 2114534940 32506339) (.l 941178381 132563442))

set_option maxRecDepth 100000 in
theorem c121 : chk [] D121 t121 = true := by decide +kernel

theorem g121 : Good D121 := fun a ha => chk_sound a [] refs_nil t121 D121 c121 (by decide) ha

def D123 : List ℕ := [F, 33504811, F, 31526891, F, F, F, 2113929456, F, F, F, F, F, F, F, 23133447, F, F, F, 32051179, 2144338160, 27737899, 2136522804, 10960875, F, F, F, F, F, F, 2114978584]

set_option maxRecDepth 100000 in
def t123 : Nd :=
  (.n 30 256 (.l 2113978772 33504811) (.n 20 8388848 (.l 23133447 2124350200) (.n 30 520 (.l 33094919
 2114388728) .r)))

set_option maxRecDepth 100000 in
theorem c123 : chk [D113] D123 t123 = true := by decide +kernel

theorem g123 : Good D123 := fun a ha => chk_sound a [D113] (refs_cons g113 refs_nil) t123 D123 c123 (by decide) ha

def D122 : List ℕ := [604061581, 264240698, F, 266457067, F, F, F, 100712688, F, F, F, F, F, F, F, 2129920, F, F, F, 266981355, 2144387312, 262668267, 2136522996, 245891051, 536658920, F, F, F, F, F, 2115502856]

set_option maxRecDepth 100000 in
def t122 : Nd :=
  (.n 21 49152 (.l 3731588 1640369979) (.n 21 64 (.l 3731652 1640435515) (.n 21 128 (.l 3731588 1640435515) (.n
 7 32768 (.l 101219358 31490273) (.n 7 16384 (.l 101202974 31506657) (.n 3 49152 (.l 114700 2147352817) (.n 19
 49152 (.l 638988 2146828529) (.n 20 49152 (.l 1687564 2145779953) (.n 22 64 (.l 7925956 1636241211) (.n 22 128
 (.l 7925892 1636241211) (.n 23 49152 (.l 16314500 1627787067) (.n 24 49152 (.l 33091716 1611009851) (.n 0
 65536 (.l 245781 536609770) (.n 7 100663296 (.l 49175 2147434472) (.n 3 234881024 (.l 503431182 1644036337)
 (.n 19 134217728 (.l 403292174 1677066481) (.n 19 67108864 (.l 2080915470 59179249) (.n 19 33554432 (.l
 2114454286 33014001) (.n 21 134217728 (.l 2016952334 59179249) (.n 21 67108864 (.l 2084061198 59179249) (.n 21
 33554432 (.l 2117600014 29868273) (.n 23 134217728 (.l 2029535246 50790641) (.n 23 67108864 (.l 2096644110
 50790641) (.n 23 33554432 (.l 2130182926 17285361) (.n 24 134217728 .r (.n 24 67108864 (.l 2113421326
 34013425) (.n 24 33554432 (.l 2146960142 508145) (.n 0 67108864 (.l 234930197 1912553450) (.n 30 524288 (.l
 2114502676 32980971) (.n 1 2097152 .r (.n 1 32768 (.l 2014871437 100892722) (.n 1 16384 (.l 941113229
 1205911602) (.n 1 67108864 (.l 2013331357 67108898) (.n 1 33554432 (.l 2013331357 100663330) (.n 1 134217728
 (.l 1644232605 402653218) (.n 1 1048576 .r (.n 0 256 (.l 945865093 1200569914) (.n 1 16 (.l 941129357
 1206321202) .r))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c122 : chk [D1, D123] D122 t122 = true := by decide +kernel

theorem g122 : Good D122 := fun a ha => chk_sound a [D1, D123] (refs_cons g1 (refs_cons g123 refs_nil)) t122 D122 c122 (by decide) ha

def D124 : List ℕ := [F, F, F, F, F, F, F, 121684209, F, F, F, F, F, F, F, 21020673, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2118059000]

set_option maxRecDepth 100000 in
def t124 : Nd :=
  (.n 7 100663312 (.l 29424647 2118059000) (.l 112737310 21020897))

set_option maxRecDepth 100000 in
theorem c124 : chk [] D124 t124 = true := by decide +kernel

theorem g124 : Good D124 := fun a ha => chk_sound a [] refs_nil t124 D124 c124 (by decide) ha

def D125 : List ℕ := [F, F, F, F, F, F, F, 125878513, F, F, F, F, F, F, F, 25214977, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2118059000]

set_option maxRecDepth 100000 in
def t125 : Nd :=
  (.n 7 100663312 (.l 29424647 2118059000) (.l 104348702 25215201))

set_option maxRecDepth 100000 in
theorem c125 : chk [] D125 t125 = true := by decide +kernel

theorem g125 : Good D125 := fun a ha => chk_sound a [] refs_nil t125 D125 c125 (by decide) ha

def D126 : List ℕ := [F, F, F, F, F, F, F, 67551473, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 536346632, F, F, F, F, F, 2147434472]

set_option maxRecDepth 100000 in
def t126 : Nd :=
  (.n 7 67108864 .r (.l 536412174 442609))

set_option maxRecDepth 100000 in
theorem c126 : chk [D4] D126 t126 = true := by decide +kernel

theorem g126 : Good D126 := fun a ha => chk_sound a [D4] (refs_cons g4 refs_nil) t126 D126 c126 (by decide) ha

def D128 : List ℕ := [49429, 2147434218, F, F, F, F, F, F, F, F, F, F, F, 2114338803, F, F, F, F, F, F, F, F, F, F, 2147483370, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t128 : Nd :=
  (.n 24 32768 (.l 33128460 2114338803) (.n 24 16384 (.l 33046540 2114437107) (.l 49429 2147434218)))

set_option maxRecDepth 100000 in
theorem c128 : chk [] D128 t128 = true := by decide +kernel

theorem g128 : Good D128 := fun a ha => chk_sound a [] refs_nil t128 D128 c128 (by decide) ha

def D130 : List ℕ := [939532037, 1206116402, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 33497322, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t130 : Nd :=
  (.n 1 8192 (.l 2113986325 33497322) (.l 941113229 1206108210))

set_option maxRecDepth 100000 in
theorem c130 : chk [] D130 t130 = true := by decide +kernel

theorem g130 : Good D130 := fun a ha => chk_sound a [] refs_nil t130 D130 c130 (by decide) ha

def D131 : List ℕ := [15877, F, F, F, F, F, F, F, 519569890, F, F, F, F, F, F, F, F, F, 2147468259, F, F, F, F, F, 2147467746, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t131 : Nd :=
  (.n 18 513 (.l 523781 519569906) (.l 15901 2147467746))

set_option maxRecDepth 100000 in
theorem c131 : chk [] D131 t131 = true := by decide +kernel

theorem g131 : Good D131 := fun a ha => chk_sound a [] refs_nil t131 D131 c131 (by decide) ha

def D132 : List ℕ := [15877, F, F, F, F, F, F, F, 520061426, F, F, F, F, F, F, F, F, F, 2147468259, F, F, F, F, F, 2147467746, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t132 : Nd :=
  (.n 8 491536 (.l 538459661 535282162) .r)

set_option maxRecDepth 100000 in
theorem c132 : chk [D131] D132 t132 = true := by decide +kernel

theorem g132 : Good D132 := fun a ha => chk_sound a [D131] (refs_cons g131 refs_nil) t132 D132 c132 (by decide) ha

def D133 : List ℕ := [134218245, F, F, F, F, F, F, F, 130088442, F, F, F, F, 130088434, F, F, F, F, F, F, F, F, F, F, 33032682, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t133 : Nd :=
  (.n 8 8 (.l 234944021 33032682) (.l 2014904845 130088434))

set_option maxRecDepth 100000 in
theorem c133 : chk [] D133 t133 = true := by decide +kernel

theorem g133 : Good D133 := fun a ha => chk_sound a [] refs_nil t133 D133 c133 (by decide) ha

def D134 : List ℕ := [569967117, F, F, F, F, F, F, 2126970864, 503774706, F, F, F, F, 138428384, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2126970872]

set_option maxRecDepth 100000 in
def t134 : Nd :=
  (.n 13 134217728 (.l 569967117 503774706) .r)

set_option maxRecDepth 100000 in
theorem c134 : chk [D24] D134 t134 = true := by decide +kernel

theorem g134 : Good D134 := fun a ha => chk_sound a [D24] (refs_cons g24 refs_nil) t134 D134 c134 (by decide) ha

def D129 : List ℕ := [67109637, 33553962, F, F, F, F, F, 101105904, 2147483131, F, F, F, F, 469778402, F, F, F, F, 2147468259, F, F, F, F, F, 267960544, F, F, F, F, F, 2113945352]

set_option maxRecDepth 100000 in
def t129 : Nd :=
  (.n 24 32768 (.l 33128460 2114338803) (.n 24 16384 (.l 33046540 2114437107) (.n 7 100663296 (.l 49175
 2147434472) (.n 24 134217728 .r (.n 24 67108864 (.l 2113471246 33997041) (.n 24 33554432 (.l 536412430
 1611055345) (.n 0 67108864 (.l 201572373 301469674) (.n 1 32768 .r (.n 1 16384 .r (.n 0 256 (.l 33603861
 503267050) (.n 30 256 (.l 2113978772 33504811) (.n 8 16777216 (.l 941178381 132563442) (.n 8 8388608 .r (.n 8
 4194304 .r (.n 8 2097152 .r (.n 8 1048576 .r (.n 8 524288 .r (.n 8 1 (.l 2114010652 33030627) (.n 8 402718728
 (.l 570490389 503251434) (.n 8 100843536 (.l 1638925 2114372082) (.n 8 262144 .r (.n 8 1610612736 (.l
 135872013 1743176178) (.n 13 7650 .r (.n 13 268435456 (.l 704184845 369556978) (.n 13 67108864 .r
 .r)))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c129 : chk [D1, D130, D131, D132, D133, D134] D129 t129 = true := by decide +kernel

theorem g129 : Good D129 := fun a ha => chk_sound a [D1, D130, D131, D132, D133, D134] (refs_cons g1 (refs_cons g130 (refs_cons g131 (refs_cons g132 (refs_cons g133 (refs_cons g134 refs_nil)))))) t129 D129 c129 (by decide) ha

def D135 : List ℕ := [277, 2147434210, F, F, F, F, F, F, F, F, F, F, F, 2147483635, F, F, F, F, 2147483362, F, F, F, F, F, 2147483362, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t135 : Nd :=
  (.n 13 2147475170 (.l 285 2147483362) .r)

set_option maxRecDepth 100000 in
theorem c135 : chk [D128] D135 t135 = true := by decide +kernel

theorem g135 : Good D135 := fun a ha => chk_sound a [D128] (refs_cons g128 refs_nil) t135 D135 c135 (by decide) ha

def D136 : List ℕ := [1007141125, 37227770, F, F, F, F, F, F, F, F, F, F, F, 524258, F, F, F, F, 67617059, F, F, F, F, F, F, 2050493690, F, F, F, F, 2047344668]

set_option maxRecDepth 100000 in
def t136 : Nd :=
  (.n 18 34 (.l 2114453532 524258) (.n 25 2013265928 (.l 2047344668 67633123) (.l 1007141125 37227770)))

set_option maxRecDepth 100000 in
theorem c136 : chk [] D136 t136 = true := by decide +kernel

theorem g136 : Good D136 := fun a ha => chk_sound a [] refs_nil t136 D136 c136 (by decide) ha

def D141 : List ℕ := [F, F, F, F, F, F, F, 208126177, F, F, F, F, F, 29884387, F, F, F, F, 96993251, F, F, F, F, F, F, 168296478, F, F, F, F, 2050490396]

set_option maxRecDepth 100000 in
def t141 : Nd :=
  (.n 25 134217728 (.l 2050490396 96993251) (.n 18 67108864 (.l 34078750 208126177) (.l 2117599260 29884387)))

set_option maxRecDepth 100000 in
theorem c141 : chk [] D141 t141 = true := by decide +kernel

theorem g141 : Good D141 := fun a ha => chk_sound a [] refs_nil t141 D141 c141 (by decide) ha

def D140 : List ℕ := [F, F, F, F, F, F, F, 208126177, F, F, F, F, F, 29884387, F, F, F, F, 96993251, F, F, F, F, F, F, 2047344670, F, F, F, F, 1110966300]

set_option maxRecDepth 100000 in
def t140 : Nd :=
  (.n 25 1073741824 (.l 1110966300 231210979) (.n 25 536870912 (.l 1916272668 231210979) (.n 25 268435456 (.l
 1916272668 231210979) .r)))

set_option maxRecDepth 100000 in
theorem c140 : chk [D141] D140 t140 = true := by decide +kernel

theorem g140 : Good D140 := fun a ha => chk_sound a [D141] (refs_cons g141 refs_nil) t140 D140 c140 (by decide) ha

def D146 : List ℕ := [13, F, F, F, F, F, F, F, 1850859, F, F, F, F, 32521699, F, F, F, F, F, F, F, F, F, F, 32522210, F, F, F, F, F, 2115224084]

set_option maxRecDepth 100000 in
def t146 : Nd :=
  (.n 13 1048576 (.l 235077661 32522210) (.n 30 1048576 .r .r))

set_option maxRecDepth 100000 in
theorem c146 : chk [D66, D57] D146 t146 = true := by decide +kernel

theorem g146 : Good D146 := fun a ha => chk_sound a [D66, D57] (refs_cons g66 (refs_cons g57 refs_nil)) t146 D146 c146 (by decide) ha

def D145 : List ℕ := [65549, F, F, F, F, F, F, 201572576, 1654251, F, F, F, F, 1129955, F, 32030732, F, F, 67616994, 32030732, F, F, F, F, 32571362, 2050506526, F, F, F, F, 1108345372]

set_option maxRecDepth 100000 in
def t145 : Nd :=
  (.n 24 49152 (.l 32030732 1261555) (.n 0 65536 (.l 245781 33046506) (.n 8 65536 (.l 2014853133 132366834) (.n
 13 65536 .r (.n 30 8 .r .r)))))

set_option maxRecDepth 100000 in
theorem c145 : chk [D19, D63, D146] D145 t145 = true := by decide +kernel

theorem g145 : Good D145 := fun a ha => chk_sound a [D19, D63, D146] (refs_cons g19 (refs_cons g63 (refs_cons g146 refs_nil))) t145 D145 c145 (by decide) ha

def D148 : List ℕ := [F, F, F, F, F, F, F, 208126177, F, F, F, F, F, 29884195, F, F, F, F, 96993059, F, F, F, F, F, F, 2048393246, F, F, F, F, 1110966300]

set_option maxRecDepth 100000 in
def t148 : Nd :=
  (.n 25 1048576 (.l 36700188 1976041251) .r)

set_option maxRecDepth 100000 in
theorem c148 : chk [D140] D148 t148 = true := by decide +kernel

theorem g148 : Good D148 := fun a ha => chk_sound a [D140] (refs_cons g140 refs_nil) t148 D148 c148 (by decide) ha

def D147 : List ℕ := [F, F, F, F, F, F, F, 208126177, 33096171, F, F, F, F, 29884195, F, F, F, F, 96993059, F, F, F, F, F, F, 2048393246, F, F, F, F, 1110966812]

set_option maxRecDepth 100000 in
def t147 : Nd :=
  (.n 30 512 (.l 2113994260 33096171) .r)

set_option maxRecDepth 100000 in
theorem c147 : chk [D148] D147 t147 = true := by decide +kernel

theorem g147 : Good D147 := fun a ha => chk_sound a [D148] (refs_cons g148 refs_nil) t147 D147 c147 (by decide) ha

def D144 : List ℕ := [65549, F, F, F, F, F, F, 201572576, 1654251, F, F, F, F, 1128739, F, 100597738, F, F, 67502114, 32489451, F, F, F, F, 32571362, 2047869470, F, F, F, F, 1108345372]

set_option maxRecDepth 100000 in
def t144 : Nd :=
  (.n 15 8 (.n 19 32768 .r (.n 19 2097152 .r (.n 30 1048576 (.l 2117124116 30359531) (.n 13 65536 .r .r)))) (.n
 13 1048576 (.l 167837725 100597730) (.n 25 134217728 (.n 8 8192 (.l 2049983004 96943587) (.n 8 7168 (.l
 2049983004 96943587) .r)) (.n 18 67108864 (.l 1915748894 227000545) (.n 8 73728 (.l 2117091868 29834723) (.n 8
 4096 (.l 2117091868 29834723) (.n 8 2048 (.l 2117124636 29833699) (.n 8 1024 (.l 2117124636 29834723) (.n 25
 512 (.l 33881620 75039211) .r)))))))))

set_option maxRecDepth 100000 in
theorem c144 : chk [D145, D19, D63, D147] D144 t144 = true := by decide +kernel

theorem g144 : Good D144 := fun a ha => chk_sound a [D145, D19, D63, D147] (refs_cons g145 (refs_cons g19 (refs_cons g63 (refs_cons g147 refs_nil)))) t144 D144 c144 (by decide) ha

def D143 : List ℕ := [65549, F, F, F, F, F, F, 245984, 1654251, F, F, F, F, 1128737, F, 100597738, F, F, 67502626, 32489451, F, F, F, F, 32571362, 2047869470, F, F, F, F, 1108345372]

set_option maxRecDepth 100000 in
def t143 : Nd :=
  (.n 18 512 (.l 505413662 31457249) .r)

set_option maxRecDepth 100000 in
theorem c143 : chk [D144] D143 t143 = true := by decide +kernel

theorem g143 : Good D143 := fun a ha => chk_sound a [D144] (refs_cons g144 refs_nil) t143 D143 c143 (by decide) ha

def D142 : List ℕ := [65549, F, F, 139837453, F, F, F, 49376, 1654251, F, F, F, F, 2147481905, F, 100597738, F, F, 67502626, 32505835, F, F, F, F, 32571362, 2047869470, F, F, F, F, 1108345368]

set_option maxRecDepth 100000 in
def t142 : Nd :=
  (.n 13 268435456 (.l 40222749 268451810) (.n 13 1073741824 (.l 40222749 1073758178) (.n 13 536870912 (.l
 40222749 1610629090) (.n 13 134217728 (.l 6668317 402669538) (.n 13 67108864 (.l 140886045 67125218) (.n 13
 33554432 (.l 140886045 100679650) (.n 13 262144 (.l 142196749 126238706) (.n 13 131072 .r (.n 13 16 (.l
 142458893 125976562) (.n 13 8388608 .r (.n 13 4194304 .r (.n 13 2097152 (.l 136167437 115359730) (.n 13
 16777216 .r (.n 13 524288 (.l 139837453 103301106) (.n 13 49152 .r (.n 19 16384 (.l 802828 30621683)
 .r))))))))))))))))

set_option maxRecDepth 100000 in
theorem c142 : chk [D17, D30, D23, D28, D143] D142 t142 = true := by decide +kernel

theorem g142 : Good D142 := fun a ha => chk_sound a [D17, D30, D23, D28, D143] (refs_cons g17 (refs_cons g30 (refs_cons g23 (refs_cons g28 (refs_cons g143 refs_nil))))) t142 D142 c142 (by decide) ha

def D151 : List ℕ := [517, F, F, F, F, F, F, F, 519570914, F, F, F, F, 101072370, F, F, F, F, 2147468259, F, F, F, F, F, 2147467746, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t151 : Nd :=
  (.n 8 1024 (.l 941212173 101072370) .r)

set_option maxRecDepth 100000 in
theorem c151 : chk [D131] D151 t151 = true := by decide +kernel

theorem g151 : Good D151 := fun a ha => chk_sound a [D131] (refs_cons g131 refs_nil) t151 D151 c151 (by decide) ha

def D155 : List ℕ := [201327109, F, F, F, F, F, F, 134660337, 130088442, F, F, F, F, 130088434, F, F, F, F, F, F, F, F, F, F, 66587114, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t155 : Nd :=
  (.n 24 33554432 (.l 133759246 134660337) (.n 0 67108864 (.l 235126805 33046506) .r))

set_option maxRecDepth 100000 in
theorem c155 : chk [D133] D155 t155 = true := by decide +kernel

theorem g155 : Good D155 := fun a ha => chk_sound a [D133] (refs_cons g133 refs_nil) t155 D155 c155 (by decide) ha

def D154 : List ℕ := [201327109, F, F, F, F, F, F, 235323633, 130088442, F, F, F, F, 100678962, F, F, F, F, F, F, F, F, F, F, 133745128, F, F, F, F, F, 2147041256]

set_option maxRecDepth 100000 in
def t154 : Nd :=
  (.n 24 32768 (.l 33128460 2114338611) (.n 24 16384 (.l 33112076 2114371379) (.n 7 100663296 (.l 49175
 2147041256) (.n 24 67108864 (.l 100204814 168214769) .r))))

set_option maxRecDepth 100000 in
theorem c154 : chk [D155] D154 t154 = true := by decide +kernel

theorem g154 : Good D154 := fun a ha => chk_sound a [D155] (refs_cons g155 refs_nil) t154 D154 c154 (by decide) ha

def D156 : List ℕ := [525, F, F, F, F, F, F, F, 96976354, F, F, F, F, 1073741298, F, F, F, F, 100662754, F, F, F, F, F, 100662754, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t156 : Nd :=
  (.n 13 1040678928 (.l 1589773 2143796722) (.l 167772701 100662754))

set_option maxRecDepth 100000 in
theorem c156 : chk [] D156 t156 = true := by decide +kernel

theorem g156 : Good D156 := fun a ha => chk_sound a [] refs_nil t156 D156 c156 (by decide) ha

def D153 : List ℕ := [517, F, F, 26476559, F, F, F, 49376, 4210146, F, F, F, F, 2046296048, F, F, F, F, 67617506, F, F, F, F, F, 100190688, 2050506526, F, F, F, F, 1107296776]

set_option maxRecDepth 100000 in
def t153 : Nd :=
  (.n 13 2013265920 (.l 1982989 2145435122) (.n 13 4194304 .r (.n 13 2097152 .r (.n 13 1048576 (.l 2113946140
 7880163) (.n 13 16777216 .r (.n 13 8388608 .r (.n 13 16 .r (.n 18 512 (.l 941096975 524256) (.n 13 262144 .r
 .r)))))))))

set_option maxRecDepth 100000 in
theorem c153 : chk [D24, D89, D29, D30, D154, D156, D19] D153 t153 = true := by decide +kernel

theorem g153 : Good D153 := fun a ha => chk_sound a [D24, D89, D29, D30, D154, D156, D19] (refs_cons g24 (refs_cons g89 (refs_cons g29 (refs_cons g30 (refs_cons g154 (refs_cons g156 (refs_cons g19 refs_nil))))))) t153 D153 c153 (by decide) ha

def D152 : List ℕ := [517, F, F, 26476559, F, F, F, 49376, 4210146, F, F, F, F, 2046820337, F, F, F, F, 67617506, F, F, F, F, F, 100190688, 2050506526, F, F, F, F, 1107296776]

set_option maxRecDepth 100000 in
def t152 : Nd :=
  (.n 13 524288 .r (.n 13 1 (.l 2114503196 32521699) .r))

set_option maxRecDepth 100000 in
theorem c152 : chk [D89, D153] D152 t152 = true := by decide +kernel

theorem g152 : Good D152 := fun a ha => chk_sound a [D89, D153] (refs_cons g89 (refs_cons g153 refs_nil)) t152 D152 c152 (by decide) ha

def D150 : List ℕ := [517, F, F, 26476559, F, F, F, 49376, 4195810, F, F, F, F, 2147483635, F, F, F, F, 67617506, F, F, F, F, F, 100188640, 2050506526, F, F, F, F, 1107296776]

set_option maxRecDepth 100000 in
def t150 : Nd :=
  (.n 13 100670946 .r .r)

set_option maxRecDepth 100000 in
theorem c150 : chk [D151, D152] D150 t150 = true := by decide +kernel

theorem g150 : Good D150 := fun a ha => chk_sound a [D151, D152] (refs_cons g151 (refs_cons g152 refs_nil)) t150 D150 c150 (by decide) ha

def D149 : List ℕ := [517, F, F, 26476559, F, F, F, 49376, 4210154, F, F, F, F, 2147483635, F, F, F, F, 67617506, F, F, F, F, F, 33030624, 2050506526, F, F, F, F, 1107296776]

set_option maxRecDepth 100000 in
def t149 : Nd :=
  (.n 8 8200 (.l 234937877 33104362) (.n 8 2048 (.l 234931733 33098218) (.n 8 4096 (.l 234931733 33042922) .r)))

set_option maxRecDepth 100000 in
theorem c149 : chk [D150] D149 t149 = true := by decide +kernel

theorem g149 : Good D149 := fun a ha => chk_sound a [D150] (refs_cons g150 refs_nil) t149 D149 c149 (by decide) ha

def D158 : List ℕ := [201836037, F, F, F, F, F, F, F, 48249338, F, F, F, F, 524067, F, F, F, F, 67632931, F, F, F, F, F, F, 2061515258, F, F, F, F, 2050490396]

set_option maxRecDepth 100000 in
def t158 : Nd :=
  (.n 25 1073741824 (.l 2050490524 67632931) (.n 25 536870912 (.l 2050490524 67632931) (.n 25 268435456 (.l
 2050490524 67632931) (.n 25 134217728 (.l 2050490524 67632931) (.n 18 67108864 (.l 201836037 48249338) (.l
 2134376476 524067))))))

set_option maxRecDepth 100000 in
theorem c158 : chk [] D158 t158 = true := by decide +kernel

theorem g158 : Good D158 := fun a ha => chk_sound a [] refs_nil t158 D158 c158 (by decide) ha

def D157 : List ℕ := [201836037, F, F, F, F, F, F, F, 48249338, F, F, F, F, 524083, F, F, F, F, 67632931, F, F, F, F, F, 33144844, 2062563834, F, F, F, F, 2050490396]

set_option maxRecDepth 100000 in
def t157 : Nd :=
  (.n 13 16 (.l 33144844 2114338611) (.n 25 1048584 (.l 54001692 2080898851) .r))

set_option maxRecDepth 100000 in
theorem c157 : chk [D158] D157 t157 = true := by decide +kernel

theorem g157 : Good D157 := fun a ha => chk_sound a [D158] (refs_cons g158 refs_nil) t157 D157 c157 (by decide) ha

def D159 : List ℕ := [201327109, F, F, F, F, F, F, 235323633, 130088442, F, F, F, F, 33570098, F, F, F, F, F, F, F, F, F, F, 133744872, F, F, F, F, F, 2113470472]

set_option maxRecDepth 100000 in
def t159 : Nd :=
  (.n 24 32768 (.l 33128460 2114338611) (.n 24 16384 (.l 33112076 2114371379) (.n 24 67108864 (.l 2113470476
 34013171) (.n 7 100663296 (.l 49175 2147028712) .r))))

set_option maxRecDepth 100000 in
theorem c159 : chk [D155] D159 t159 = true := by decide +kernel

theorem g159 : Good D159 := fun a ha => chk_sound a [D155] (refs_cons g155 refs_nil) t159 D159 c159 (by decide) ha

def D160 : List ℕ := [65549, F, F, 139837453, F, F, F, 49376, 1654251, F, F, F, F, 2147483635, F, 100597738, F, F, 67502626, 32505835, F, F, F, F, 32571362, 2047869470, F, F, F, F, 1108345368]

set_option maxRecDepth 100000 in
def t160 : Nd :=
  (.n 13 8162 (.l 241549341 16354) .r)

set_option maxRecDepth 100000 in
theorem c160 : chk [D142] D160 t160 = true := by decide +kernel

theorem g160 : Good D160 := fun a ha => chk_sound a [D142] (refs_cons g142 refs_nil) t160 D160 c160 (by decide) ha

def D139 : List ℕ := [525, 33553962, F, 1310733, 2096628254, F, F, 49376, 15850, F, F, F, F, 2147483635, F, 100597738, F, F, 101057058, 32505835, F, F, F, F, 32555232, 2046820922, F, F, F, F, 1073742344]

set_option maxRecDepth 100000 in
def t139 : Nd :=
  (.n 18 33554432 (.l 2096628254 34062561) (.n 25 32 (.l 2014839311 65061104) (.n 8 14344 (.n 18 512 (.l 509444
 65026555) (.n 25 512 (.l 35702292 31013355) (.n 30 512 (.l 2116077076 31013355) (.n 13 8162 .r (.n 13 1 .r (.n
 0 8 .r (.n 13 7340032 (.l 2113978396 7880675) (.n 24 224 .r (.n 13 25165824 .r (.n 13 524288 .r (.n 13 393232
 .r (.n 13 33554432 .r (.n 13 134217728 .r (.n 13 1946157056 (.l 33144844 1979727842) .r)))))))))))))) (.n 0 8
 .r .r))))

set_option maxRecDepth 100000 in
theorem c139 : chk [D20, D140, D142, D149, D29, D89, D157, D159, D129, D160, D150] D139 t139 = true := by decide +kernel

theorem g139 : Good D139 := fun a ha => chk_sound a [D20, D140, D142, D149, D29, D89, D157, D159, D129, D160, D150] (refs_cons g20 (refs_cons g140 (refs_cons g142 (refs_cons g149 (refs_cons g29 (refs_cons g89 (refs_cons g157 (refs_cons g159 (refs_cons g129 (refs_cons g160 (refs_cons g150 refs_nil))))))))))) t139 D139 c139 (by decide) ha

def D138 : List ℕ := [525, 33553962, F, 1310733, 2096628254, F, F, 32992, 15850, F, F, F, F, 2147483635, F, 100597738, F, F, 2114322979, 32505835, F, F, F, F, 32555232, 2046820922, F, F, F, F, 1073742344]

set_option maxRecDepth 100000 in
def t138 : Nd :=
  (.n 18 33 (.l 507003422 29851873) (.n 18 134217728 (.l 1983398430 164069601) (.n 18 536870912 .r (.n 18
 268435456 (.l 1178092062 835158241) (.n 18 1073741824 .r .r)))))

set_option maxRecDepth 100000 in
theorem c138 : chk [D80, D139] D138 t138 = true := by decide +kernel

theorem g138 : Good D138 := fun a ha => chk_sound a [D80, D139] (refs_cons g80 (refs_cons g139 refs_nil)) t138 D138 c138 (by decide) ha

def D161 : List ℕ := [525, 33553962, F, 1310733, 2096628254, F, F, 16608, 15850, F, F, F, F, 2147483635, F, 2113863658, F, F, 2114322979, 32505835, F, F, F, F, 32555232, 2046820922, F, F, F, F, 1073742344]

set_option maxRecDepth 100000 in
def t161 : Nd :=
  (.n 15 536870912 (.l 1580728862 566280417) (.n 15 1073741824 (.l 104333854 1103151329) (.n 15 268435456 (.l
 1178075678 834715873) (.n 15 134217728 (.l 1983382046 163627233) (.n 18 1 .r (.n 18 134217728 (.l 1983382046
 164085985) (.n 18 536870912 .r (.n 18 268435456 (.l 1178075678 835174625) (.n 18 1073741824 .r .r)))))))))

set_option maxRecDepth 100000 in
theorem c161 : chk [D84, D81, D139] D161 t161 = true := by decide +kernel

theorem g161 : Good D161 := fun a ha => chk_sound a [D84, D81, D139] (refs_cons g84 (refs_cons g81 (refs_cons g139 refs_nil))) t161 D161 c161 (by decide) ha

def D164 : List ℕ := [525, F, F, F, F, F, F, 2126970864, 15850, F, F, F, F, 2147483635, F, F, F, F, 33553890, F, F, F, F, F, 33032674, F, F, F, F, F, 2115158552]

set_option maxRecDepth 100000 in
def t164 : Nd :=
  (.n 0 512 (.n 8 8 (.l 234944021 33491434) (.n 8 2048 (.l 234944021 33491434) (.n 8 8192 (.l 234935829
 33499626) (.n 8 4096 (.l 234931733 33503722) (.n 13 32513506 .r (.n 13 100663312 .r (.n 13 402653184 .r (.n 13
 524288 .r (.n 13 262144 .r (.n 13 131072 .r (.n 13 65536 .r (.n 13 32768 .r (.n 13 16384 .r (.n 13 1073741824
 (.l 941212173 1206271474) (.n 13 536870912 .r (.n 30 1048576 (.l 2117124116 29376483) (.n 30 8 (.l 2114043932
 33046499) (.n 13 1 .r .r)))))))))))))))))) (.n 13 1644158946 (.l 33554461 1644167138) (.n 13 268435456 (.l
 41009181 268451810) (.n 13 67108864 (.l 141672477 67125218) (.n 13 33554432 (.l 141672477 100679650) .r)))))

set_option maxRecDepth 100000 in
theorem c164 : chk [D156, D133, D58, D24, D64] D164 t164 = true := by decide +kernel

theorem g164 : Good D164 := fun a ha => chk_sound a [D156, D133, D58, D24, D64] (refs_cons g156 (refs_cons g133 (refs_cons g58 (refs_cons g24 (refs_cons g64 refs_nil))))) t164 D164 c164 (by decide) ha

def D163 : List ℕ := [67175181, 264240698, F, 940703245, F, F, F, 67109104, 2147483131, F, F, F, F, 2147483635, F, F, F, F, 268434914, F, F, F, F, F, 234406112, F, F, F, F, F, 2081424136]

set_option maxRecDepth 100000 in
def t163 : Nd :=
  (.n 24 16384 (.l 33046540 1309081841) (.n 24 32768 (.l 33144844 1309016305) (.n 0 65536 (.l 33800213
 503055338) (.n 7 67108864 (.l 34077719 2113405928) (.n 18 134217728 (.l 2013773830 62406649) (.n 18 67108864
 (.l 1946664966 66600953) (.n 18 33554432 (.l 369606662 33046521) (.n 24 134217728 .r (.n 24 67108864 (.l
 502792462 1644675313) (.n 0 67108864 (.l 234930197 1912553450) (.n 1 67108864 (.l 2013396893 67108898) (.n 1
 33554432 (.l 2013396893 100663330) (.n 1 134217728 (.l 1644298141 402653218) (.n 1 2097152 (.l 135921549
 1189478450) (.n 1 16 (.l 2014969741 132120626) (.n 1 32768 (.l 2014871437 130252850) (.n 1 16384 (.l 941113229
 1205911602) (.n 0 256 (.l 134267157 134168298) (.n 30 256 (.l 2113978772 27213355) (.n 8 100663538 (.l
 941227533 132514290) (.n 8 8388608 (.l 941227533 132514290) (.n 8 16777216 (.l 941227533 132514290) (.n 8
 32768 (.l 941194765 132547058) (.n 8 131072 (.l 941227533 132514290) (.n 8 65536 (.l 941129229 132579826) (.n
 8 262144 (.l 941227533 132514290) (.n 8 16384 (.l 941178381 132563442) (.n 8 6815744 (.l 940703245 133038578)
 (.n 8 268435456 (.l 672792077 400949746) (.n 8 1073741824 (.l 941227533 1206256114) (.n 8 536870912 (.l
 135921165 1743127026) (.n 8 134217728 (.l 538574349 535167474) (.n 8 1048576 (.l 235011613 33030626) (.n 8 1
 (.l 2117205532 29360611) .r))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c163 : chk [D1, D164] D163 t163 = true := by decide +kernel

theorem g163 : Good D163 := fun a ha => chk_sound a [D1, D164] (refs_cons g1 (refs_cons g164 refs_nil)) t163 D163 c163 (by decide) ha

def D162 : List ℕ := [67175181, 264240698, F, 940703245, F, F, F, 67109104, 2147483131, F, F, F, F, 2147483635, F, F, F, F, 2147483619, F, F, F, F, F, 234406112, F, F, F, F, F, 2081424136]

set_option maxRecDepth 100000 in
def t162 : Nd :=
  (.n 18 4194307 (.l 29883399 2117600248) (.n 18 1073741824 (.l 1342685190 804798457) (.n 18 512 (.l 509446
 267913465) (.n 18 536870912 (.l 1611120646 263733241) (.n 18 268435456 (.l 1879556102 267927545) .r)))))

set_option maxRecDepth 100000 in
theorem c162 : chk [D163] D162 t162 = true := by decide +kernel

theorem g162 : Good D162 := fun a ha => chk_sound a [D163] (refs_cons g163 refs_nil) t162 D162 c162 (by decide) ha

def D137 : List ℕ := [525, 29359658, F, 1048589, 1882718750, F, F, 100712688, 15850, F, F, F, F, 2147483635, F, 2147418091, F, F, 2114322979, 133169131, F, F, F, F, 133218528, 2046820922, F, F, F, F, 1073742344]

set_option maxRecDepth 100000 in
def t137 : Nd :=
  (.n 7 33554432 .r (.n 24 67108864 .r (.n 24 33554432 .r (.n 19 67108864 .r (.n 19 33554432 .r (.n 7 32768 (.n
 15 1 .r (.n 15 134217728 (.l 104350238 134250721) (.n 15 33554432 (.l 1882735134 264274145) (.n 15 1073741824
 (.l 104350238 1073774817) (.n 15 536870912 (.l 104350238 536903905) (.n 15 268435456 (.l 104350238 805339361)
 .r)))))) (.n 7 16384 (.n 15 1 .r (.n 15 33554432 (.l 1882718750 264290529) .r)) .r)))))))

set_option maxRecDepth 100000 in
theorem c137 : chk [D38, D35, D85, D124, D138, D161, D162] D137 t137 = true := by decide +kernel

theorem g137 : Good D137 := fun a ha => chk_sound a [D38, D35, D85, D124, D138, D161, D162] (refs_cons g38 (refs_cons g35 (refs_cons g85 (refs_cons g124 (refs_cons g138 (refs_cons g161 (refs_cons g162 refs_nil))))))) t137 D137 c137 (by decide) ha

def D165 : List ℕ := [F, F, F, F, F, F, F, 1341653240, F, F, F, F, F, F, F, F, F, F, 521733, F, F, F, F, F, F, F, F, F, F, F, 2146972408]

set_option maxRecDepth 100000 in
def t165 : Nd :=
  (.n 18 1 .r (.l 521732 1341655289))

set_option maxRecDepth 100000 in
theorem c165 : chk [D84] D165 t165 = true := by decide +kernel

theorem g165 : Good D165 := fun a ha => chk_sound a [D84] (refs_cons g84 refs_nil) t165 D165 c165 (by decide) ha

def D127 : List ℕ := [781, 2096698, F, 13, 2080375610, F, F, 100712688, 2147483131, F, F, F, F, 2147483635, F, 2147418091, F, F, 2114323235, 133169131, F, F, F, F, 133218528, 2046821178, F, F, F, F, 1073742600]

set_option maxRecDepth 100000 in
def t127 : Nd :=
  (.n 1 16 (.l 135921549 1982201906) (.n 1 131072 (.l 135921549 1713504306) (.n 1 65536 (.l 135823245
 1713569842) (.n 1 32768 (.l 135823245 1713602610) (.n 1 262144 (.l 135921549 1982201906) (.n 1 16384 (.l
 135806861 1713618994) (.n 4 256 (.l 2343316 2015116843) (.n 25 256 (.l 35897748 2015116843) (.n 30 256 (.l
 2113978644 33505003) (.n 18 256 (.l 508292 1643658795) (.n 8 1 (.l 2116288156 1573155) (.n 8 1048576 (.l
 2116288156 1573155) (.n 8 524288 (.l 2116288156 1573155) (.n 8 4194304 (.l 2114191004 7864611) (.n 8 2097152
 (.l 2114191004 7864611) (.n 8 16777216 (.l 2116288156 18350371) (.n 8 8388608 (.l 2116288156 26738979) (.n 0
 256 (.n 18 1 .r (.n 18 536870912 .r (.n 18 268435456 (.l 805814661 104349242) (.n 18 134217728 (.l 940032389
 104349242) (.n 18 1073741824 .r (.n 18 33554432 (.l 34062725 2084060730) (.n 13 139251 .r (.n 13 268435456 .r
 (.n 13 1073741824 .r (.n 13 536870912 .r (.n 30 512 (.l 271 2147483376) (.n 13 29360128 (.l 2114650140
 31473443) (.n 13 1048576 (.l 2116747292 1064739) (.n 13 2097152 .r (.n 13 524288 .r (.n 13 33554432 .r (.n 13
 134217728 .r (.n 1 8192 .r (.n 1 4096 .r (.n 1 1024 .r (.n 1 512 .r (.n 18 512 (.l 522116 1081608235) (.n 25
 512 (.l 58783636 1082066987) (.n 13 67108864 .r .r)))))))))))))))))))))))) (.n 8 1073741824 (.l 242482845
 1879048482) (.n 8 268435456 (.l 41156253 2013266210) (.n 8 536870912 (.l 242482845 1879048482) (.n 8 134217728
 (.l 41156253 2013266210) (.n 8 67108864 .r (.n 8 33554432 .r (.n 8 16 .r (.n 8 131072 .r (.n 8 65536 (.l
 135822989 1713570098) (.n 8 262144 .r (.n 8 32768 .r (.n 8 16384 .r (.n 4 2 .r (.n 4 1073741824 .r (.n 4
 536870912 .r (.n 7 33554432 .r (.n 7 32768 (.n 19 67108864 .r (.n 19 33554432 .r (.n 24 67108864 .r (.n 24
 33554432 .r (.n 4 32 (.l 2115534351 31686896) (.n 15 1 .r (.n 15 134217728 (.l 104350238 134250721) (.n 15
 536870912 (.l 104350238 536903905) (.n 15 268435456 (.l 104350238 805339361) (.n 15 1073741824 (.l 104350238
 1073774817) (.n 15 33554432 (.l 473448990 62947553) .r))))))))))) (.n 7 16384 (.n 19 67108864 .r (.n 19
 33554432 .r (.n 24 67108864 .r (.n 24 33554432 .r (.n 4 32 (.l 1041776143 31506672) (.n 15 33 (.l 503317022
 33079521) (.n 15 33554432 (.l 473432606 62963937) .r))))))) (.n 18 3 (.l 33553671 2113929976) (.n 18 33554432
 (.l 67108103 2080375544) (.n 18 1073741824 .r (.n 18 512 .r (.n 18 536870912 .r (.n 18 268435456 (.l
 1879557638 234371321) (.n 24 49152 .r (.n 7 67108864 .r (.n 18 67108864 (.l 2080896518 66586873) (.n 18
 134217728 (.l 2013787654 66586873) (.n 24 100663296 .r .r)))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c127 : chk [D84, D80, D128, D129, D89, D135, D136, D121, D137, D38, D85, D35, D124, D138, D161, D82, D165, D83, D163, D36, D164] D127 t127 = true := by decide +kernel

theorem g127 : Good D127 := fun a ha => chk_sound a [D84, D80, D128, D129, D89, D135, D136, D121, D137, D38, D85, D35, D124, D138, D161, D82, D165, D83, D163, D36, D164] (refs_cons g84 (refs_cons g80 (refs_cons g128 (refs_cons g129 (refs_cons g89 (refs_cons g135 (refs_cons g136 (refs_cons g121 (refs_cons g137 (refs_cons g38 (refs_cons g85 (refs_cons g35 (refs_cons g124 (refs_cons g138 (refs_cons g161 (refs_cons g82 (refs_cons g165 (refs_cons g83 (refs_cons g163 (refs_cons g36 (refs_cons g164 refs_nil))))))))))))))))))))) t127 D127 c127 (by decide) ha

def D167 : List ℕ := [F, 402653218, F, F, F, F, F, 2147483624, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 536392456, F, F, F, F, F, 2147434472]

set_option maxRecDepth 100000 in
def t167 : Nd :=
  (.n 24 32768 (.l 33159308 402653218) .r)

set_option maxRecDepth 100000 in
theorem c167 : chk [D7] D167 t167 = true := by decide +kernel

theorem g167 : Good D167 := fun a ha => chk_sound a [D7] (refs_cons g7 refs_nil) t167 D167 c167 (by decide) ha

def D169 : List ℕ := [203407365, 96927971, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 67567617, F, F, F, F, F, F, 467681274, F, F, F, F, 2050540316]

set_option maxRecDepth 100000 in
def t169 : Nd :=
  (.n 25 134217728 (.l 2050540316 96927971) (.l 203407365 333463546))

set_option maxRecDepth 100000 in
theorem c169 : chk [] D169 t169 = true := by decide +kernel

theorem g169 : Good D169 := fun a ha => chk_sound a [] refs_nil t169 D169 c169 (by decide) ha

def D168 : List ℕ := [202883077, 130482403, F, F, 2101328668, F, F, F, F, F, F, F, F, F, F, F, F, F, 67567617, F, F, F, F, F, F, 2079342586, F, F, F, F, 2016969500]

set_option maxRecDepth 100000 in
def t168 : Nd :=
  (.n 1 33554432 (.l 2101328668 33554467) (.n 25 1048576 (.l 36749332 2110193891) (.n 25 1073741824 (.l
 202883077 1944060922) (.n 25 536870912 (.l 202883077 1944060922) .r))))

set_option maxRecDepth 100000 in
theorem c168 : chk [D169] D168 t168 = true := by decide +kernel

theorem g168 : Good D168 := fun a ha => chk_sound a [D169] (refs_cons g169 refs_nil) t168 D168 c168 (by decide) ha

def D171 : List ℕ := [F, F, F, F, 2080387870, F, F, 67354848, F, F, F, F, F, 261856, F, F, F, F, 2114438115, F, F, F, F, F, 33147918, 2050506526, F, F, F, F, 1110967068]

set_option maxRecDepth 100000 in
def t171 : Nd :=
  (.n 7 67108864 (.l 33147918 201457905) .r)

set_option maxRecDepth 100000 in
theorem c171 : chk [D16] D171 t171 = true := by decide +kernel

theorem g171 : Good D171 := fun a ha => chk_sound a [D16] (refs_cons g16 refs_nil) t171 D171 c171 (by decide) ha

def D170 : List ℕ := [F, F, F, F, 2080387870, F, F, 67354848, F, F, F, F, F, 524000, F, F, F, F, 2114438115, F, F, F, F, F, 33144844, 2050506526, F, F, F, F, 1110967068]

set_option maxRecDepth 100000 in
def t170 : Nd :=
  (.n 13 262144 (.l 33144844 278515) .r)

set_option maxRecDepth 100000 in
theorem c170 : chk [D171] D170 t170 = true := by decide +kernel

theorem g170 : Good D170 := fun a ha => chk_sound a [D171] (refs_cons g171 refs_nil) t170 D170 c170 (by decide) ha

def D172 : List ℕ := [202899469, F, F, F, F, F, F, 33554145, 508386, F, F, F, F, 33554145, F, F, F, F, 67617762, F, F, F, F, F, F, 2046820894, F, F, F, F, 2046820892]

set_option maxRecDepth 100000 in
def t172 : Nd :=
  (.n 18 512 (.l 503316510 33554145) (.n 25 2 (.l 202899469 65520114) (.l 2046820892 67617250)))

set_option maxRecDepth 100000 in
theorem c172 : chk [] D172 t172 = true := by decide +kernel

theorem g172 : Good D172 := fun a ha => chk_sound a [] refs_nil t172 D172 c172 (by decide) ha

def D178 : List ℕ := [939525893, 1206120498, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 33497322, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t178 : Nd :=
  (.n 1 4096 (.l 2113980181 33501418) .r)

set_option maxRecDepth 100000 in
theorem c178 : chk [D130] D178 t178 = true := by decide +kernel

theorem g178 : Good D178 := fun a ha => chk_sound a [D130] (refs_cons g130 refs_nil) t178 D178 c178 (by decide) ha

def D177 : List ℕ := [1006634757, 1206120498, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 33095914, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t177 : Nd :=
  (.n 0 67108864 (.l 201375765 1912147946) .r)

set_option maxRecDepth 100000 in
theorem c177 : chk [D178] D177 t177 = true := by decide +kernel

theorem g177 : Good D177 := fun a ha => chk_sound a [D178] (refs_cons g178 refs_nil) t177 D177 c177 (by decide) ha

def D176 : List ℕ := [1006634757, 1206120498, F, F, F, F, F, 101105905, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 133693672, F, F, F, F, F, 2146963432]

set_option maxRecDepth 100000 in
def t176 : Nd :=
  (.n 7 100663296 (.l 49175 2146963432) (.n 24 67108864 (.l 2113408782 33997041) (.n 24 33554432 (.l 2146963214
 442609) .r)))

set_option maxRecDepth 100000 in
theorem c176 : chk [D177] D176 t176 = true := by decide +kernel

theorem g176 : Good D176 := fun a ha => chk_sound a [D177] (refs_cons g177 refs_nil) t176 D176 c176 (by decide) ha

def D175 : List ℕ := [1006634757, 1206120498, F, F, F, F, F, 67109089, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 133726440, F, F, F, F, F, 2146963432]

set_option maxRecDepth 100000 in
def t175 : Nd :=
  (.n 24 32768 (.l 33150990 201326817) .r)

set_option maxRecDepth 100000 in
theorem c175 : chk [D176] D175 t175 = true := by decide +kernel

theorem g175 : Good D175 := fun a ha => chk_sound a [D176] (refs_cons g176 refs_nil) t175 D175 c175 (by decide) ha

def D174 : List ℕ := [1006634757, 1206120498, F, F, F, F, F, 67158241, F, F, F, F, F, F, F, F, F, F, 141017313, F, F, F, F, F, 133726440, F, F, F, F, F, 2146963432]

set_option maxRecDepth 100000 in
def t174 : Nd :=
  (.n 7 49152 (.l 101187614 141017313) .r)

set_option maxRecDepth 100000 in
theorem c174 : chk [D175] D174 t174 = true := by decide +kernel

theorem g174 : Good D174 := fun a ha => chk_sound a [D175] (refs_cons g175 refs_nil) t174 D174 c174 (by decide) ha

def D173 : List ℕ := [1006634757, 1206120498, F, F, 478664726, F, F, 100712673, F, F, F, F, F, F, F, F, F, F, 141017313, F, F, F, F, F, 133726440, F, F, F, F, F, 2146963432]

set_option maxRecDepth 100000 in
def t173 : Nd :=
  (.n 7 33554432 (.l 478664726 1113063649) .r)

set_option maxRecDepth 100000 in
theorem c173 : chk [D174] D173 t173 = true := by decide +kernel

theorem g173 : Good D173 := fun a ha => chk_sound a [D174] (refs_cons g174 refs_nil) t173 D173 c173 (by decide) ha

def D179 : List ℕ := [1006634757, 1206120498, F, F, F, F, F, 101105905, F, F, F, F, F, 2113945379, F, F, F, F, F, F, F, F, F, F, 133726440, F, F, F, F, F, 2146963432]

set_option maxRecDepth 100000 in
def t179 : Nd :=
  (.n 24 32768 (.l 33128460 2113945379) .r)

set_option maxRecDepth 100000 in
theorem c179 : chk [D176] D179 t179 = true := by decide +kernel

theorem g179 : Good D179 := fun a ha => chk_sound a [D176] (refs_cons g176 refs_nil) t179 D179 c179 (by decide) ha

def D166 : List ℕ := [67108869, 235011626, F, 13, 2080375602, F, F, 100712672, 268434747, F, F, F, F, 268434481, F, 2114387946, F, F, 2114192163, F, F, F, F, F, 133742592, 2046821178, 1981858589, F, F, F, 1073742600]

set_option maxRecDepth 100000 in
def t166 : Nd :=
  (.n 18 67108865 (.n 4 2 (.l 264749189 1881685818) (.n 4 256 (.l 264749189 1881685818) (.n 26 1 (.l 67616773
 2079866874) (.n 1 134217728 (.n 24 32768 .r (.n 24 16384 (.l 33127436 2113929251) .r)) (.n 4 32 (.l 231194757
 1613250362) (.n 1 33554432 .r (.n 7 33554432 .r (.n 25 256 (.l 58720540 1820311777) (.n 25 512 (.l 58720796
 1820311777) (.n 25 1073741824 (.l 1132462110 746569953) (.n 25 536870912 (.l 1669333022 209699041) (.n 25 2
 (.l 58720286 1820311777) (.n 25 32 (.l 201834501 335036410) (.n 1 67108864 .r (.n 1 114688 (.l 2061516700
 69189667) (.n 26 256 (.l 126337428 1618492971) (.n 30 256 (.l 2139603348 7880235) (.n 8 491521 (.l 2050490908
 96977379) (.n 8 1048576 (.l 2114925084 7340515) (.n 8 524288 (.l 2116497948 5767651) (.n 8 2097152 (.l
 2114925084 6291939) (.n 8 16 (.l 2147480076 499) (.n 8 134217728 (.l 1994915484 135790883) (.n 8 33554432 (.l
 2084516380 37749219) (.n 13 134217728 .r (.n 13 33554432 .r (.n 13 16 .r .r))))))))))))))))))))))))))) (.n 1
 15880 (.n 4 256 (.l 25411988 1081622059) (.n 25 256 (.l 58966420 1081622059) (.n 30 256 (.l 2139341204
 7880235) (.n 8 1 (.l 2117808668 4194787) (.n 8 1048576 (.l 2114666012 1048867) (.n 8 4194304 (.l 2114666012
 4194595) (.n 8 2097152 (.l 2114666012 6291747) (.n 8 16777216 (.l 2117811740 16777507) (.n 8 8388608 (.l
 2114666012 25166115) (.n 8 524288 (.l 2114141724 1573155) (.n 8 16 (.l 2147089932 393523) (.n 4 546 (.n 18
 134217728 (.l 206041221 1613238074) (.n 18 536870912 .r (.n 18 268435456 (.l 1070067845 1076367162) (.n 18
 1073741824 .r (.n 18 33554432 (.l 239595653 1613238074) (.n 13 262144 (.l 2081947661 524066) (.n 13 131072 .r
 (.n 13 65536 .r (.n 13 16 (.l 2082013197 458546) (.n 13 32768 .r (.n 13 16384 .r (.n 13 524288 .r (.n 13
 25165824 .r (.n 13 2097152 .r (.n 13 4194304 .r (.n 13 1048576 (.l 2080440333 3604466) .r)))))))))))))))) (.n
 7 33554432 .r (.n 8 33554432 (.l 2081160860 33554723) (.n 24 33554432 .r (.n 4 1879048192 (.n 18 167772192 (.l
 1879064350 236962017) (.n 13 262144 (.l 201457693 1879326690) (.n 13 131072 (.l 201326621 1879457762) (.n 13
 65536 (.l 201326621 1879523298) (.n 13 16 (.l 203292685 1879064562) (.n 13 524288 .r (.n 13 2097152 .r (.n 13
 1048576 (.l 201719821 1882210290) (.n 13 8388608 .r (.n 13 4194304 .r (.n 13 16777216 .r (.n 13 16384 (.l
 201326621 1879572450) (.n 13 32768 (.l 201326621 1879556066) .r))))))))))))) (.n 7 67108864 .r (.n 24 67108864
 .r (.n 8 134217728 (.l 33157132 503448050) (.n 8 67108864 .r (.n 13 67108864 .r (.n 18 33554464 (.l 469762078
 67092705) (.n 18 134217728 (.l 104333342 164085985) (.n 18 536870912 .r (.n 18 268435456 (.l 104333342
 969392353) (.n 18 1073741824 .r (.n 25 32 (.l 68681743 65519856) (.n 13 167903248 (.l 33406988 167919603) (.n
 13 262144 .r (.n 13 65536 .r (.n 30 8 (.l 2113929244 33554403) (.n 8 65544 (.l 2116482580 5833195) (.n 8 8192
 (.l 2116474388 5841387) (.n 8 2048 (.l 2116482580 5835243) (.n 8 4096 (.l 2116470292 5845483) (.n 13 32768 .r
 (.n 13 16384 .r (.n 8 1024 (.l 2114241052 33045987) .r)))))))))))))))))))))))))))))))))))))) (.n 1 134217728
 (.n 24 32768 .r (.n 24 16384 (.l 33127436 2113929251) .r)) (.n 1 65536 (.n 4 256 (.l 2158996 1880690219) (.n 4
 512 (.l 2160276 1880688683) (.n 15 2046821128 (.l 2147024652 196659) (.n 15 262144 (.l 2147286796 196659) (.n
 25 256 (.l 35713428 1880690219) (.n 25 512 (.l 35714708 1880688683) (.n 30 256 (.l 2128671124 1642027) (.n 30
 512 (.l 2128672404 1640491) (.n 26 256 (.l 115405204 1880690219) (.n 26 512 (.l 115406484 1880688683) (.n 18
 1879048226 (.l 249626517 1879506978) (.n 13 16 (.l 2147336204 16371) (.n 4 1073741824 (.l 202928269
 1881342002) (.n 4 536870912 (.l 202928269 1881342002) (.n 4 2 (.l 202928269 270729266) (.n 25 1879048226 (.l
 202915853 1912832242) (.n 4 32 (.l 202928269 270729266) (.n 13 1048576 (.l 2116550684 1064931) (.n 13 524288
 .r (.n 13 4194304 .r (.n 13 2097152 .r (.n 13 16777216 .r (.n 13 8388608 .r (.n 13 33554432 (.l 2113781788
 33570787) (.n 18 33554432 (.l 2080914460 34062371) (.n 24 16384 (.l 33061004 1879244851) (.n 25 8 (.l 37224476
 470286307) (.n 26 9 (.l 1679310861 467861746) (.n 18 134217728 .r (.n 15 131072 (.l 456580 1618544683) (.n 13
 67158016 (.l 2050883612 67174370) (.l 1983430684 134692835)))))))))))))))))))))))))))))))) (.n 1 33554432 (.n
 4 1073741824 (.l 1074528156 838860835) (.n 4 536870912 (.l 1611399068 33554467) (.n 4 268435456 (.l 1879834524
 33554467) (.n 4 134217728 (.l 2081161116 33554467) (.n 4 67108864 (.l 2081161116 33554467) (.n 18 134217728
 (.l 201846917 1613238074) (.n 18 536870912 (.l 772272261 271060794) (.n 18 268435456 (.l 1040707717 2625338)
 (.n 18 1073741824 (.l 1309143173 271060794) (.n 18 33554432 (.l 236974213 1612710714) (.n 13 262144 (.l
 1276641293 268959522) (.n 13 131072 .r (.n 13 65536 .r (.n 13 32768 .r (.n 13 16 (.l 1276706829 268894002) (.n
 13 2097152 (.l 1276706829 270991154) (.n 13 8388608 .r (.n 13 4194304 .r (.n 13 16777216 .r (.n 13 524288 (.l
 1276182541 269418290) (.n 13 1048576 (.l 1275133965 272039730) (.n 13 16384 .r (.n 24 32768 .r (.n 24 16384
 (.l 33127436 2113929251) .r)))))))))))))))))))))))) (.n 24 33554432 .r (.n 7 33554432 .r (.n 1 67108864 (.n 24
 49152 (.l 33159308 1946157091) .r) (.n 24 67108864 .r (.n 4 34 (.l 236466317 270581810) (.n 25 268435490 (.l
 202899469 1915207922) (.n 7 67108864 .r (.n 13 67108864 .r (.n 13 17 (.l 33144844 234897395) (.n 13 33554432
 (.l 33144844 167788515) (.n 13 134217728 .r (.n 13 262144 .r (.n 18 2 (.l 202899469 1879556322) (.n 4 768 (.l
 201326605 33292274) (.n 30 512 (.l 15 2147483632) (.n 30 256 (.l 15 2147483632) (.n 18 33555200 (.l 2080374812
 67108835) (.l 100663326 2046804193)))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c166 : chk [D167, D7, D168, D3, D169, D129, D154, D10, D80, D40, D89, D29, D24, D5, D38, D35, D30, D41, D37, D107, D170, D17, D172, D173, D179, D176] D166 t166 = true := by decide +kernel

theorem g166 : Good D166 := fun a ha => chk_sound a [D167, D7, D168, D3, D169, D129, D154, D10, D80, D40, D89, D29, D24, D5, D38, D35, D30, D41, D37, D107, D170, D17, D172, D173, D179, D176] (refs_cons g167 (refs_cons g7 (refs_cons g168 (refs_cons g3 (refs_cons g169 (refs_cons g129 (refs_cons g154 (refs_cons g10 (refs_cons g80 (refs_cons g40 (refs_cons g89 (refs_cons g29 (refs_cons g24 (refs_cons g5 (refs_cons g38 (refs_cons g35 (refs_cons g30 (refs_cons g41 (refs_cons g37 (refs_cons g107 (refs_cons g170 (refs_cons g17 (refs_cons g172 (refs_cons g173 (refs_cons g179 (refs_cons g176 refs_nil)))))))))))))))))))))))))) t166 D166 c166 (by decide) ha

def D184 : List ℕ := [65549, F, F, 139837453, F, F, F, 49376, 4193787, F, F, F, F, 2147483635, F, 100597738, F, F, 67502626, 32505835, F, F, F, F, 32571362, 2047869470, F, F, F, F, 1108345368]

set_option maxRecDepth 100000 in
def t184 : Nd :=
  (.n 8 16 (.l 947730445 126009842) (.n 8 2277376 (.l 945633293 128106994) (.n 8 262144 (.l 947468301 126271986)
 .r)))

set_option maxRecDepth 100000 in
theorem c184 : chk [D160] D184 t184 = true := by decide +kernel

theorem g184 : Good D184 := fun a ha => chk_sound a [D160] (refs_cons g160 refs_nil) t184 D184 c184 (by decide) ha

def D183 : List ℕ := [65549, F, F, 139837453, F, F, F, 49376, 167771643, F, F, F, F, 2147483635, F, 100597738, F, F, 67502626, 32505835, F, F, F, F, 32571362, 2047869470, F, F, F, F, 1108345368]

set_option maxRecDepth 100000 in
def t183 : Nd :=
  (.n 8 134217728 (.l 545077261 528663026) (.n 8 4194304 (.l 941438989 130204146) (.n 8 16777216 (.l 947730445
 126009842) (.n 8 8388608 (.l 947730445 126009842) .r))))

set_option maxRecDepth 100000 in
theorem c183 : chk [D184] D183 t183 = true := by decide +kernel

theorem g183 : Good D183 := fun a ha => chk_sound a [D184] (refs_cons g184 refs_nil) t183 D183 c183 (by decide) ha

def D182 : List ℕ := [65549, F, F, 139837453, F, F, F, 49376, 268434939, F, F, F, F, 2147483635, F, 100597738, F, F, 67502626, 32505835, F, F, F, F, 32571362, 2047869470, F, F, F, F, 1108345368]

set_option maxRecDepth 100000 in
def t182 : Nd :=
  (.n 8 100663296 (.l 947730445 126009842) .r)

set_option maxRecDepth 100000 in
theorem c182 : chk [D183] D182 t182 = true := by decide +kernel

theorem g182 : Good D182 := fun a ha => chk_sound a [D183] (refs_cons g183 refs_nil) t182 D182 c182 (by decide) ha

def D181 : List ℕ := [65549, 30948907, F, 139837453, F, F, F, 49376, 268434939, F, F, F, F, 2147483635, F, 100597738, F, F, 67502882, 32505835, F, F, F, F, 32571362, 2047869726, F, F, F, F, 1108345624]

set_option maxRecDepth 100000 in
def t181 : Nd :=
  (.n 18 256 (.l 508292 1106787883) (.n 25 256 (.l 34062740 1106787883) (.n 30 256 (.l 2116534676 30948907)
 .r)))

set_option maxRecDepth 100000 in
theorem c181 : chk [D182] D181 t181 = true := by decide +kernel

theorem g181 : Good D181 := fun a ha => chk_sound a [D182] (refs_cons g182 refs_nil) t181 D181 c181 (by decide) ha

def D185 : List ℕ := [1146885, F, F, F, F, F, F, 2114191344, F, F, F, F, F, 2359072, F, F, F, F, 67617571, F, F, F, F, F, F, 2056798202, F, F, F, F, 2050491164]

set_option maxRecDepth 100000 in
def t185 : Nd :=
  (.n 13 2097152 (.l 1671181 2116173618) .r)

set_option maxRecDepth 100000 in
theorem c185 : chk [D39] D185 t185 = true := by decide +kernel

theorem g185 : Good D185 := fun a ha => chk_sound a [D39] (refs_cons g39 refs_nil) t185 D185 c185 (by decide) ha

def D188 : List ℕ := [F, F, F, F, 2080387870, F, F, 100909296, F, F, F, F, F, 261856, F, F, F, F, 2080883458, F, F, F, F, F, 33147916, 2050506526, F, F, F, F, 1110967068]

set_option maxRecDepth 100000 in
def t188 : Nd :=
  (.n 7 33554432 (.l 33147916 234881249) (.n 7 16 (.l 2080884486 35127537) .r))

set_option maxRecDepth 100000 in
theorem c188 : chk [D171] D188 t188 = true := by decide +kernel

theorem g188 : Good D188 := fun a ha => chk_sound a [D171] (refs_cons g171 refs_nil) t188 D188 c188 (by decide) ha

def D187 : List ℕ := [F, F, F, F, 2080387870, F, F, 100909296, F, F, F, F, F, 33816288, F, F, F, F, 2080883458, F, F, F, F, F, 33144844, 2050506526, F, F, F, F, 1110967068]

set_option maxRecDepth 100000 in
def t187 : Nd :=
  (.n 13 33554432 (.l 33144844 33570787) .r)

set_option maxRecDepth 100000 in
theorem c187 : chk [D188] D187 t187 = true := by decide +kernel

theorem g187 : Good D187 := fun a ha => chk_sound a [D188] (refs_cons g188 refs_nil) t187 D187 c187 (by decide) ha

def D186 : List ℕ := [202899469, 508130, F, 32620556, 2080387870, F, F, 49376, F, F, F, F, F, 201326577, F, F, F, F, 67617538, F, F, F, F, F, 32620556, 2047346462, F, F, F, F, 1107297048]

set_option maxRecDepth 100000 in
def t186 : Nd :=
  (.n 25 2 (.l 202899469 34062578) (.n 13 524288 (.l 32620556 101203954) (.n 13 33554432 .r (.n 13 16 .r (.n 18
 768 (.l 101187614 167247841) (.l 2047346460 67616994))))))

set_option maxRecDepth 100000 in
theorem c186 : chk [D187, D74] D186 t186 = true := by decide +kernel

theorem g186 : Good D186 := fun a ha => chk_sound a [D187, D74] (refs_cons g187 (refs_cons g74 refs_nil)) t186 D186 c186 (by decide) ha

def D189 : List ℕ := [261, 1714961954, F, F, F, F, F, F, F, F, F, F, F, 2147483635, F, F, F, F, 2147483619, F, F, F, F, F, 2147483362, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t189 : Nd :=
  (.n 18 257 (.l 4702597 1714961978) .r)

set_option maxRecDepth 100000 in
theorem c189 : chk [D135] D189 t189 = true := by decide +kernel

theorem g189 : Good D189 := fun a ha => chk_sound a [D135] (refs_cons g135 refs_nil) t189 D189 c189 (by decide) ha

def D190 : List ℕ := [65549, 30965291, F, 139837453, F, F, F, 49376, 268434939, F, F, F, F, 2147483635, F, 100597738, F, F, 67502882, 32505835, F, F, F, F, 32571362, 2047869726, F, F, F, F, 1108345624]

set_option maxRecDepth 100000 in
def t190 : Nd :=
  (.n 1 16384 (.l 947730573 1199751218) .r)

set_option maxRecDepth 100000 in
theorem c190 : chk [D181] D190 t190 = true := by decide +kernel

theorem g190 : Good D190 := fun a ha => chk_sound a [D181] (refs_cons g181 refs_nil) t190 D190 c190 (by decide) ha

def D192 : List ℕ := [201375765, F, F, 32604172, F, F, F, F, F, F, F, F, F, 2114863091, F, F, F, F, F, F, F, F, F, F, 1912586218, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t192 : Nd :=
  (.n 24 32768 (.l 32604172 2114863091) (.l 201375765 1912553450))

set_option maxRecDepth 100000 in
theorem c192 : chk [] D192 t192 = true := by decide +kernel

theorem g192 : Good D192 := fun a ha => chk_sound a [] refs_nil t192 D192 c192 (by decide) ha

def D191 : List ℕ := [201326613, F, F, 32604172, F, F, F, F, F, F, F, F, F, 2115911667, F, F, F, F, 1912078306, F, F, F, F, F, 1912061922, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t191 : Nd :=
  (.n 13 1048576 (.l 201326621 1912078306) .r)

set_option maxRecDepth 100000 in
theorem c191 : chk [D192] D191 t191 = true := by decide +kernel

theorem g191 : Good D191 := fun a ha => chk_sound a [D192] (refs_cons g192 refs_nil) t191 D191 c191 (by decide) ha

def D194 : List ℕ := [29, F, F, F, F, F, F, 264290544, F, F, F, F, F, 536870882, F, F, F, F, 2114421283, F, F, F, F, F, 536870882, F, F, F, F, F, 2146972408]

set_option maxRecDepth 100000 in
def t194 : Nd :=
  (.n 18 503317026 (.l 29 536870882) .r)

set_option maxRecDepth 100000 in
theorem c194 : chk [D80] D194 t194 = true := by decide +kernel

theorem g194 : Good D194 := fun a ha => chk_sound a [D80] (refs_cons g80 refs_nil) t194 D194 c194 (by decide) ha

def D195 : List ℕ := [237027861, F, F, F, F, F, F, F, 1588714, 2097665, F, F, F, F, F, F, F, F, F, F, 30948842, F, F, F, 18465004, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t195 : Nd :=
  (.n 24 224 (.l 237224469 30948842) (.n 20 16777216 (.l 18464780 6292451) (.n 20 8388608 (.l 26853388 6292451)
 (.n 20 4194304 (.l 31047692 2229235) (.l 237027861 1881095658)))))

set_option maxRecDepth 100000 in
theorem c195 : chk [] D195 t195 = true := by decide +kernel

theorem g195 : Good D195 := fun a ha => chk_sound a [] refs_nil t195 D195 c195 (by decide) ha

def D197 : List ℕ := [235848213, F, F, 32572424, F, F, F, F, 32587242, 101319184, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 32636394, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t197 : Nd :=
  (.n 24 49152 (.l 32621580 101319666) (.l 235848213 32587242))

set_option maxRecDepth 100000 in
theorem c197 : chk [] D197 t197 = true := by decide +kernel

theorem g197 : Good D197 := fun a ha => chk_sound a [] refs_nil t197 D197 c197 (by decide) ha

def D198 : List ℕ := [517, F, F, F, F, F, F, 201572576, 33110506, F, F, F, F, 165150691, F, F, F, F, 67616802, 32096268, F, F, F, F, 32096480, 2048393758, F, F, F, F, 1110966812]

set_option maxRecDepth 100000 in
def t198 : Nd :=
  (.n 25 512 (.l 33605140 100219371) (.n 24 224 (.l 234931733 33110506) (.n 13 8160 .r (.n 13 134217728 (.l
 33144844 402669538) (.n 13 1 (.l 33144844 16355) (.n 8 8192 .r (.n 8 6144 .r (.n 13 1048576 (.l 32096268
 1064931) .r))))))))

set_option maxRecDepth 100000 in
theorem c198 : chk [D19, D156, D147] D198 t198 = true := by decide +kernel

theorem g198 : Good D198 := fun a ha => chk_sound a [D19, D156, D147] (refs_cons g19 (refs_cons g156 (refs_cons g147 refs_nil))) t198 D198 c198 (by decide) ha

def D199 : List ℕ := [517, F, F, F, F, F, F, F, 519570914, F, 2145437170, F, F, F, F, F, F, F, 2147468259, F, F, F, F, F, 2147467746, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t199 : Nd :=
  (.n 8 1024 (.l 1638925 2145437170) .r)

set_option maxRecDepth 100000 in
theorem c199 : chk [D131] D199 t199 = true := by decide +kernel

theorem g199 : Good D199 := fun a ha => chk_sound a [D131] (refs_cons g131 refs_nil) t199 D199 c199 (by decide) ha

def D201 : List ℕ := [12829, F, F, F, F, F, F, 264290544, 536858082, F, F, 7835104, F, F, F, F, F, F, 2114422307, F, F, F, F, F, 536858082, F, F, F, F, F, 2146972408]

set_option maxRecDepth 100000 in
def t201 : Nd :=
  (.n 18 503316514 (.l 12829 536858082) (.n 18 1073741824 .r (.n 18 536870912 .r (.n 7 32768 (.l 100679710
 947884001) (.n 7 16384 (.l 503853086 7852001) .r)))))

set_option maxRecDepth 100000 in
theorem c201 : chk [D80, D165] D201 t201 = true := by decide +kernel

theorem g201 : Good D201 := fun a ha => chk_sound a [D80, D165] (refs_cons g80 (refs_cons g165 refs_nil)) t201 D201 c201 (by decide) ha

def D202 : List ℕ := [258709, F, F, F, F, F, F, F, 2147224874, 258709, F, F, F, 16163, F, F, F, F, F, F, F, F, F, F, 2147257642, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t202 : Nd :=
  (.n 24 32768 (.l 33144972 16163) (.l 258709 2147224874))

set_option maxRecDepth 100000 in
theorem c202 : chk [] D202 t202 = true := by decide +kernel

theorem g202 : Good D202 := fun a ha => chk_sound a [] refs_nil t202 D202 c202 (by decide) ha

def D203 : List ℕ := [201378325, F, F, F, F, F, F, F, 33031658, 201378325, 33043946, 201386517, 8170, F, F, F, F, F, F, F, F, F, F, F, 33031658, F, F, F, F, F, 2117124116]

set_option maxRecDepth 100000 in
def t203 : Nd :=
  (.n 10 8192 (.l 201382421 33039850) (.n 12 8 (.l 201386517 33035754) (.l 2117124116 8162)))

set_option maxRecDepth 100000 in
theorem c203 : chk [] D203 t203 = true := by decide +kernel

theorem g203 : Good D203 := fun a ha => chk_sound a [] refs_nil t203 D203 c203 (by decide) ha

def D205 : List ℕ := [201378325, F, F, F, F, F, F, F, 33031650, 230738743, 33044458, 201386517, 8170, 33045987, F, F, F, F, F, F, F, F, F, F, 33031658, F, F, F, F, F, 2117124636]

set_option maxRecDepth 100000 in
def t205 : Nd :=
  (.n 30 520 (.l 2113995292 33045987) (.n 9 4194304 (.l 2117857300 4195299) (.n 9 25166114 (.l 2117136404
 29361123) (.n 10 512 (.l 2117136404 2018) .r))))

set_option maxRecDepth 100000 in
theorem c205 : chk [D203] D205 t205 = true := by decide +kernel

theorem g205 : Good D205 := fun a ha => chk_sound a [D203] (refs_cons g203 refs_nil) t205 D205 c205 (by decide) ha

def D204 : List ℕ := [201378325, F, F, F, F, F, F, 2114453232, 33031650, 230738743, 33044458, 201386517, 8170, 2114453233, F, F, F, F, F, F, F, F, F, F, 33031658, F, F, F, F, F, 2113978896]

set_option maxRecDepth 100000 in
def t204 : Nd :=
  (.n 13 1 .r (.l 33030415 2114453232))

set_option maxRecDepth 100000 in
theorem c204 : chk [D205] D204 t204 = true := by decide +kernel

theorem g204 : Good D204 := fun a ha => chk_sound a [D205] (refs_cons g205 refs_nil) t204 D204 c204 (by decide) ha

def D200 : List ℕ := [517, F, F, 940573197, F, F, F, 234930400, 25167138, 201390613, 33043946, 2147479543, 2147475451, 139493345, F, F, F, F, 67601442, F, F, F, F, F, 33080802, F, F, F, F, F, 2114978312]

set_option maxRecDepth 100000 in
def t200 : Nd :=
  (.n 11 4195811 (.l 2117091868 29363683) (.n 11 16777216 (.l 941097485 132173298) (.n 11 8388608 (.l 941097485
 132173298) (.n 11 67584000 (.l 941097485 132632050) (.n 11 268435456 (.l 672662029 400608754) (.n 11
 1073741824 (.l 941097485 1205915122) (.n 11 33554432 (.l 941097485 132173298) (.n 11 536870912 (.l 135791117
 1742786034) (.n 11 2097152 .r (.n 11 524288 (.l 940573197 126406130) (.n 11 1048576 .r (.n 12 503320050 (.l
 538444301 534830578) (.n 12 131072 (.l 941097485 132374002) (.n 12 262144 (.l 941097485 132439538) (.n 12
 1073741824 (.l 941097485 1205919218) (.n 12 536870912 (.l 135791117 1742790130) (.n 12 8388608 (.l 941097485
 132177394) (.n 12 16777216 (.l 941097485 132177394) (.n 12 65536 (.l 941097485 132374002) (.n 12 32768 (.l
 941097485 132177394) (.n 12 4194304 (.l 941097485 132177394) (.n 12 2097152 (.l 941097485 132177394) (.n 12
 524288 (.l 940573197 126410226) (.n 12 1064960 (.l 973079069 100654562) (.n 12 1 (.l 2117091868 29367779) (.n
 13 134225376 .r (.n 13 5259264 .r (.n 24 64 (.l 33046604 16291) (.n 24 128 (.l 33046668 16163) (.n 24 32768 .r
 (.n 30 8 (.l 2113978396 33046499) (.n 24 16384 (.l 33046540 16355) (.n 9 12288 .r (.n 30 1048576 .r
 .r))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c200 : chk [D201, D156, D6, D202, D203, D204] D200 t200 = true := by decide +kernel

theorem g200 : Good D200 := fun a ha => chk_sound a [D201, D156, D6, D202, D203, D204] (refs_cons g201 (refs_cons g156 (refs_cons g6 (refs_cons g202 (refs_cons g203 (refs_cons g204 refs_nil)))))) t200 D200 c200 (by decide) ha

def D206 : List ℕ := [16901, F, F, 1064972, F, F, F, 201375968, 1588714, F, F, F, F, 2007998770, F, F, F, F, 67617506, F, 2144387132, F, F, F, 30523628, 2050506526, F, F, F, F, 1108345368]

set_option maxRecDepth 100000 in
def t206 : Nd :=
  (.n 8 8192 (.l 135290381 2007998962) (.n 8 4096 (.l 135284237 2008003058) (.n 8 2048 (.l 135284237 2012199410)
 (.n 8 1024 (.l 1065485 2142223666) (.n 18 512 (.l 523780 133693946) (.n 20 32 (.l 234946069 1638890) (.n 30
 512 (.l 2113994260 33096171) (.n 24 224 (.l 234931733 1912551914) .r))))))))

set_option maxRecDepth 100000 in
theorem c206 : chk [D94] D206 t206 = true := by decide +kernel

theorem g206 : Good D206 := fun a ha => chk_sound a [D94] (refs_cons g94 refs_nil) t206 D206 c206 (by decide) ha

def D196 : List ℕ := [517, F, F, 1048584, F, F, F, 134267104, 1064234, 201914901, 2147481082, 2147479543, 2147475451, 2147483635, F, F, F, F, 67600930, 32096268, 2144387324, F, F, F, 29409504, 2048393758, F, F, F, F, 1108345352]

set_option maxRecDepth 100000 in
def t196 : Nd :=
  (.n 13 139485153 (.n 18 512 (.l 1981808670 165674977) (.n 8 1048576 .r (.n 9 524288 .r (.n 8 14344 .r (.n 10
 268435456 .r (.n 10 1073741824 .r (.n 10 536870912 .r (.n 10 134217728 .r (.n 10 67108864 .r (.n 10 33554432
 .r (.n 10 262144 (.l 941109773 132433394) (.n 10 131072 (.l 941109773 132367858) (.n 10 65536 (.l 941109773
 132367858) (.n 10 32768 .r (.n 10 524304 (.l 940585485 126404082) (.n 10 16384 .r .r)))))))))))))))) (.n 20 64
 (.l 1065036 2146418610) (.n 20 128 (.l 1065100 2146418482) .r)))

set_option maxRecDepth 100000 in
theorem c196 : chk [D131, D197, D198, D199, D200, D206] D196 t196 = true := by decide +kernel

theorem g196 : Good D196 := fun a ha => chk_sound a [D131, D197, D198, D199, D200, D206] (refs_cons g131 (refs_cons g197 (refs_cons g198 (refs_cons g199 (refs_cons g200 (refs_cons g206 refs_nil)))))) t196 D196 c196 (by decide) ha

def D193 : List ℕ := [67109389, F, F, 1048584, F, F, F, 134267104, 4177210, 205060629, 2147481082, 2147479543, 2147475451, 4177906, F, F, F, F, 492066, 2736140, 30408936, 2719744, F, F, 16826592, 2048393758, F, F, F, F, 1108345352]

set_option maxRecDepth 100000 in
def t193 : Nd :=
  (.n 9 1048592 (.l 2736140 114689011) (.n 13 16 (.l 3784716 130433011) (.n 0 8 .r (.n 0 67108864 (.l 201343005
 4177890) (.n 8 491536 .r (.n 8 524288 .r (.n 8 2097152 .r (.n 9 2097152 .r .r))))))))

set_option maxRecDepth 100000 in
theorem c193 : chk [D194, D132, D131, D195, D196] D193 t193 = true := by decide +kernel

theorem g193 : Good D193 := fun a ha => chk_sound a [D194, D132, D131, D195, D196] (refs_cons g194 (refs_cons g132 (refs_cons g131 (refs_cons g195 (refs_cons g196 refs_nil))))) t193 D193 c193 (by decide) ha

def D207 : List ℕ := [65549, 98074155, F, 139837453, F, F, F, 49376, 268434939, F, F, F, F, 2147483635, F, 100597738, F, F, 67502882, 32505835, F, F, F, F, 32571362, 2047869726, F, F, F, F, 1108345624]

set_option maxRecDepth 100000 in
def t207 : Nd :=
  (.n 1 67108864 (.l 979892381 1140850722) .r)

set_option maxRecDepth 100000 in
theorem c207 : chk [D190] D207 t207 = true := by decide +kernel

theorem g207 : Good D207 := fun a ha => chk_sound a [D190] (refs_cons g190 refs_nil) t207 D207 c207 (by decide) ha

def D210 : List ℕ := [517, F, F, 26476559, F, F, F, 49376, 4210154, F, F, F, F, 2147483635, F, F, F, F, 67617506, F, F, F, F, F, 100188640, 2050506526, F, F, F, F, 1107296768]

set_option maxRecDepth 100000 in
def t210 : Nd :=
  (.n 8 8 (.l 2113994260 33096171) (.n 8 2048 (.l 2113992212 7932395) (.n 8 8192 (.l 2113986068 33104363) (.n 8
 4096 (.l 2113979924 33108459) .r))))

set_option maxRecDepth 100000 in
theorem c210 : chk [D150] D210 t210 = true := by decide +kernel

theorem g210 : Good D210 := fun a ha => chk_sound a [D150] (refs_cons g150 refs_nil) t210 D210 c210 (by decide) ha

def D211 : List ℕ := [517, F, F, 26476559, F, F, F, 49376, 4210146, F, F, F, F, 2147483635, F, F, F, F, 67617506, F, F, F, F, F, 100190688, 2050506526, F, F, F, F, 1107296776]

set_option maxRecDepth 100000 in
def t211 : Nd :=
  (.n 13 369335794 (.l 1746420237 400801266) .r)

set_option maxRecDepth 100000 in
theorem c211 : chk [D152] D211 t211 = true := by decide +kernel

theorem g211 : Good D211 := fun a ha => chk_sound a [D152] (refs_cons g152 refs_nil) t211 D211 c211 (by decide) ha

def D209 : List ℕ := [525, F, F, 1048588, F, F, F, 49376, 134233578, F, F, F, F, 2147483635, F, 100597738, F, F, 67502626, 32505835, 2144387324, F, F, F, 30458080, 2046820890, F, F, F, F, 1107296776]

set_option maxRecDepth 100000 in
def t209 : Nd :=
  (.n 8 134217728 (.l 538459661 534823410) (.n 0 8 .r (.n 8 8 (.n 18 512 (.l 523780 133693946) (.n 25 512 (.l
 33619476 100139499) (.n 30 512 .r (.n 13 1 .r (.n 13 4194304 .r (.n 13 1048576 .r (.n 20 224 (.l 2046885397
 68682218) (.n 24 224 .r (.n 13 2013265920 (.l 33144844 2013282274) .r))))))))) .r)))

set_option maxRecDepth 100000 in
theorem c209 : chk [D160, D210, D158, D24, D63, D149, D94, D211] D209 t209 = true := by decide +kernel

theorem g209 : Good D209 := fun a ha => chk_sound a [D160, D210, D158, D24, D63, D149, D94, D211] (refs_cons g160 (refs_cons g210 (refs_cons g158 (refs_cons g24 (refs_cons g63 (refs_cons g149 (refs_cons g94 (refs_cons g211 refs_nil)))))))) t209 D209 c209 (by decide) ha

def D208 : List ℕ := [67109389, 33553962, F, 1048588, 2080387870, F, F, 49376, 201850362, F, F, F, F, 2147483635, F, 100597738, F, F, 67502594, 524297, 2144387324, F, F, F, 30458080, 2046820890, F, F, F, F, 1107296776]

set_option maxRecDepth 100000 in
def t208 : Nd :=
  (.n 0 520 (.n 8 67551248 .r (.n 8 65536 (.l 941112845 132366834) .r)) (.n 13 8162 .r (.n 13 268435456 .r (.n
 13 1073741824 (.l 202915853 1073758178) (.n 13 536870912 (.l 202915853 1610629090) (.n 24 224 (.l 234930197
 33505258) (.n 13 134217728 .r (.n 13 67108864 .r (.n 13 33554432 .r (.n 13 524289 (.l 32620556 101203955) (.n
 30 512 (.l 524303 2146959088) (.n 25 512 (.l 201850893 66584562) (.n 25 2 (.l 201850893 66584562) (.n 13
 4194304 .r .r))))))))))))))

set_option maxRecDepth 100000 in
theorem c208 : chk [D121, D209, D129, D187, D24, D88] D208 t208 = true := by decide +kernel

theorem g208 : Good D208 := fun a ha => chk_sound a [D121, D209, D129, D187, D24, D88] (refs_cons g121 (refs_cons g209 (refs_cons g129 (refs_cons g187 (refs_cons g24 (refs_cons g88 refs_nil)))))) t208 D208 c208 (by decide) ha

def D212 : List ℕ := [67109645, 33553962, F, F, F, F, F, 101105904, 2147483131, F, F, F, F, 469778402, F, F, F, F, 2147468259, F, F, F, F, F, 267960544, F, F, F, F, F, 2113945352]

set_option maxRecDepth 100000 in
def t212 : Nd :=
  (.n 0 8 (.l 41664541 2080391138) .r)

set_option maxRecDepth 100000 in
theorem c212 : chk [D129] D212 t212 = true := by decide +kernel

theorem g212 : Good D212 := fun a ha => chk_sound a [D129] (refs_cons g129 refs_nil) t212 D212 c212 (by decide) ha

def D216 : List ℕ := [F, F, F, 32620556, 2080387870, F, F, 49376, F, F, F, F, F, 2147483635, F, F, F, F, 67617282, 32096268, 2144387100, F, F, F, 29474828, 2050506526, F, F, F, F, 1108345368]

set_option maxRecDepth 100000 in
def t216 : Nd :=
  (.n 13 1677729762 (.l 33144844 1711292402) (.n 13 1 (.l 33144844 100679667) (.n 13 33554432 .r (.n 13
 268435456 (.l 33144844 369115122) (.n 13 134217728 (.l 33144844 503332850) (.n 13 16 (.l 33144844 100679666)
 .r))))))

set_option maxRecDepth 100000 in
theorem c216 : chk [D187, D26] D216 t216 = true := by decide +kernel

theorem g216 : Good D216 := fun a ha => chk_sound a [D187, D26] (refs_cons g187 (refs_cons g26 refs_nil)) t216 D216 c216 (by decide) ha

def D215 : List ℕ := [517, F, F, 26214412, 2080387870, F, F, 49376, 14826, F, F, F, F, 2147483635, F, F, F, F, 67617282, 32096268, 2144387324, F, F, F, 29475052, 2050506526, F, F, F, F, 1107296776]

set_option maxRecDepth 100000 in
def t215 : Nd :=
  (.n 20 224 (.l 33605141 1653226) (.n 24 224 .r .r))

set_option maxRecDepth 100000 in
theorem c215 : chk [D149, D216] D215 t215 = true := by decide +kernel

theorem g215 : Good D215 := fun a ha => chk_sound a [D149, D216] (refs_cons g149 (refs_cons g216 refs_nil)) t215 D215 c215 (by decide) ha

def D217 : List ℕ := [234930197, F, F, 32620556, 2080387870, F, F, 49376, F, F, F, F, F, 2147483635, F, F, F, F, 67617282, 32096268, 2144387324, F, F, F, 29475052, 2050506526, F, F, F, F, 1108345368]

set_option maxRecDepth 100000 in
def t217 : Nd :=
  (.n 20 224 (.l 234930197 1881096170) (.n 24 224 (.l 234930197 1912553450) .r))

set_option maxRecDepth 100000 in
theorem c217 : chk [D216] D217 t217 = true := by decide +kernel

theorem g217 : Good D217 := fun a ha => chk_sound a [D216] (refs_cons g216 refs_nil) t217 D217 c217 (by decide) ha

def D214 : List ℕ := [234930717, F, F, 1048588, 2080387870, F, F, 49376, 201850362, F, F, F, F, 2147483635, F, 100597738, F, F, 67502594, 32096264, 2144387324, F, F, F, 29409504, 2047869470, F, F, F, F, 1107296776]

set_option maxRecDepth 100000 in
def t214 : Nd :=
  (.n 0 520 (.n 8 67616784 (.l 941112845 132628978) (.n 8 134217728 (.l 538459661 534823410) (.n 0 8 .r (.n 8
 14344 .r .r)))) .r)

set_option maxRecDepth 100000 in
theorem c214 : chk [D160, D215, D150, D217] D214 t214 = true := by decide +kernel

theorem g214 : Good D214 := fun a ha => chk_sound a [D160, D215, D150, D217] (refs_cons g160 (refs_cons g215 (refs_cons g150 (refs_cons g217 refs_nil)))) t214 D214 c214 (by decide) ha

def D220 : List ℕ := [517, F, F, 26476559, F, F, F, 49376, 239582714, F, F, F, F, 2147483635, F, F, F, F, 67617506, F, F, F, F, F, 33030624, 2050506526, F, F, F, F, 1107296776]

set_option maxRecDepth 100000 in
def t220 : Nd :=
  (.n 8 235044880 .r (.n 8 327680 .r .r))

set_option maxRecDepth 100000 in
theorem c220 : chk [D132, D149] D220 t220 = true := by decide +kernel

theorem g220 : Good D220 := fun a ha => chk_sound a [D132, D149] (refs_cons g132 (refs_cons g149 refs_nil)) t220 D220 c220 (by decide) ha

def D219 : List ℕ := [67109381, F, F, 26214412, 2080387870, F, F, 49376, 239582714, F, F, F, F, 503726067, F, F, F, F, 67617282, 32096268, 2144387324, F, F, F, 29393120, 2050506526, F, F, F, F, 1107296776]

set_option maxRecDepth 100000 in
def t219 : Nd :=
  (.n 24 32768 .r (.n 0 67108864 .r .r))

set_option maxRecDepth 100000 in
theorem c219 : chk [D6, D217, D220] D219 t219 = true := by decide +kernel

theorem g219 : Good D219 := fun a ha => chk_sound a [D6, D217, D220] (refs_cons g6 (refs_cons g217 (refs_cons g220 refs_nil))) t219 D219 c219 (by decide) ha

def D223 : List ℕ := [15877, F, F, F, F, F, F, F, 132628979, F, F, F, F, F, F, F, F, F, 2147468259, F, F, F, F, F, 2147467746, F, F, F, F, F, 2114534940]

set_option maxRecDepth 100000 in
def t223 : Nd :=
  (.n 8 65536 .r .r)

set_option maxRecDepth 100000 in
theorem c223 : chk [D132, D121] D223 t223 = true := by decide +kernel

theorem g223 : Good D223 := fun a ha => chk_sound a [D132, D121] (refs_cons g132 (refs_cons g121 refs_nil)) t223 D223 c223 (by decide) ha

def D222 : List ℕ := [15877, F, F, F, F, F, F, F, 1877459443, F, F, F, F, F, F, F, F, F, 2147468259, F, F, F, F, F, 2147467746, F, F, F, F, F, 2114534940]

set_option maxRecDepth 100000 in
def t222 : Nd :=
  (.n 8 134217728 .r (.n 8 1073741824 (.l 941178381 1206305266) (.n 8 536870912 (.l 135872013 1743176178) .r)))

set_option maxRecDepth 100000 in
theorem c222 : chk [D131, D223] D222 t222 = true := by decide +kernel

theorem g222 : Good D222 := fun a ha => chk_sound a [D131, D223] (refs_cons g131 (refs_cons g223 refs_nil)) t222 D222 c222 (by decide) ha

def D226 : List ℕ := [517, F, F, 26476559, F, F, F, 49376, 243269114, F, F, F, F, 2147483635, F, F, F, F, 67617506, 539114, F, F, F, F, 100188640, 2050506526, F, F, F, F, 1108345352]

set_option maxRecDepth 100000 in
def t226 : Nd :=
  (.n 30 1048576 (.l 2117124116 30359531) (.n 8 103268368 .r (.n 8 524288 .r (.n 8 134217728 .r (.n 8 1048576 .r
 (.n 8 14344 (.l 235128341 539114) .r))))))

set_option maxRecDepth 100000 in
theorem c226 : chk [D223, D131, D150] D226 t226 = true := by decide +kernel

theorem g226 : Good D226 := fun a ha => chk_sound a [D223, D131, D150] (refs_cons g223 (refs_cons g131 (refs_cons g150 refs_nil))) t226 D226 c226 (by decide) ha

def D225 : List ℕ := [67109381, F, F, 26476559, F, F, F, 49376, 243269114, F, F, F, F, 2147483635, F, F, F, F, 67617506, 539114, F, F, F, F, 100188640, 2050506526, F, F, F, F, 1108345352]

set_option maxRecDepth 100000 in
def t225 : Nd :=
  (.n 0 67108864 (.l 234930197 1880047594) .r)

set_option maxRecDepth 100000 in
theorem c225 : chk [D226] D225 t225 = true := by decide +kernel

theorem g225 : Good D225 := fun a ha => chk_sound a [D226] (refs_cons g226 refs_nil) t225 D225 c225 (by decide) ha

def D224 : List ℕ := [67108869, F, F, 26214412, 2080387870, F, F, 49376, 243269114, F, F, F, F, 2147483635, F, F, F, F, 67617282, 32096300, 2144387324, F, F, F, 29409504, 2050506526, F, F, F, F, 1108345352]

set_option maxRecDepth 100000 in
def t224 : Nd :=
  (.n 19 32 .r .r)

set_option maxRecDepth 100000 in
theorem c224 : chk [D225, D217] D224 t224 = true := by decide +kernel

theorem g224 : Good D224 := fun a ha => chk_sound a [D225, D217] (refs_cons g225 (refs_cons g217 refs_nil)) t224 D224 c224 (by decide) ha

def D221 : List ℕ := [67109381, F, F, 26214412, 2080387870, F, F, 49376, 241680882, F, F, F, F, 2147483635, F, F, F, F, 67617282, 32096300, 2144387324, F, F, F, 29409504, 2050506526, F, F, F, F, 1107296776]

set_option maxRecDepth 100000 in
def t221 : Nd :=
  (.n 0 512 .r .r)

set_option maxRecDepth 100000 in
theorem c221 : chk [D222, D224] D221 t221 = true := by decide +kernel

theorem g221 : Good D221 := fun a ha => chk_sound a [D222, D224] (refs_cons g222 (refs_cons g224 refs_nil)) t221 D221 c221 (by decide) ha

def D227 : List ℕ := [2113991189, F, F, F, F, F, F, F, 100794866, F, F, F, F, F, F, F, F, F, 2147468259, F, F, F, F, F, 33472994, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t227 : Nd :=
  (.n 0 512 .r .r)

set_option maxRecDepth 100000 in
theorem c227 : chk [D132, D107] D227 t227 = true := by decide +kernel

theorem g227 : Good D227 := fun a ha => chk_sound a [D132, D107] (refs_cons g132 (refs_cons g107 refs_nil)) t227 D227 c227 (by decide) ha

def D229 : List ℕ := [67108869, F, F, 26214412, 2080387870, F, F, 49376, 243269114, F, F, F, F, 2147483635, F, F, F, F, 67617282, 32096492, 2144387324, F, F, F, 29409504, 2050506526, F, F, F, F, 1108345352]

set_option maxRecDepth 100000 in
def t229 : Nd :=
  (.n 19 128 .r (.n 19 64 .r .r))

set_option maxRecDepth 100000 in
theorem c229 : chk [D225, D224] D229 t229 = true := by decide +kernel

theorem g229 : Good D229 := fun a ha => chk_sound a [D225, D224] (refs_cons g225 (refs_cons g224 refs_nil)) t229 D229 c229 (by decide) ha

def D228 : List ℕ := [67109381, F, F, 26214412, 2080387870, F, F, 49376, 242745826, F, F, F, F, 2147483635, F, F, F, F, 67617282, 32096492, 2144387324, F, F, F, 29409504, 2050506526, F, F, F, F, 1108345352]

set_option maxRecDepth 100000 in
def t228 : Nd :=
  (.n 0 512 .r .r)

set_option maxRecDepth 100000 in
theorem c228 : chk [D131, D229] D228 t228 = true := by decide +kernel

theorem g228 : Good D228 := fun a ha => chk_sound a [D131, D229] (refs_cons g131 (refs_cons g229 refs_nil)) t228 D228 c228 (by decide) ha

def D230 : List ℕ := [2113994261, F, F, 32620556, 2080387870, F, F, 49376, 33096170, F, F, F, F, 2147483635, F, F, F, F, 67617282, 32096268, 2144387100, F, F, F, 29475052, 2050506526, F, F, F, F, 1108345368]

set_option maxRecDepth 100000 in
def t230 : Nd :=
  (.n 24 224 (.l 2113994261 33096170) .r)

set_option maxRecDepth 100000 in
theorem c230 : chk [D216] D230 t230 = true := by decide +kernel

theorem g230 : Good D230 := fun a ha => chk_sound a [D216] (refs_cons g216 refs_nil) t230 D230 c230 (by decide) ha

def D218 : List ℕ := [67174925, F, F, 1048588, 2080387870, F, F, 49376, 235388410, F, F, F, F, 2147483635, F, 100597738, F, F, 67502594, 32096264, 2144387324, F, F, F, 29393120, 2047869470, F, F, F, F, 1107296776]

set_option maxRecDepth 100000 in
def t218 : Nd :=
  (.n 0 8 .r (.n 0 65536 .r (.n 13 33791728 (.n 13 65536 .r (.n 13 32768 .r .r)) (.n 13 67109123 .r (.n 8 491520
 .r (.n 8 33554432 .r (.n 8 134217728 .r (.n 0 512 (.n 8 67108864 .r (.n 8 16 .r (.n 8 8192 .r (.n 8 4096 .r
 (.n 8 2048 .r (.n 8 1024 .r (.n 20 224 (.l 201391637 1638890) .r))))))) .r))))))))

set_option maxRecDepth 100000 in
theorem c218 : chk [D182, D17, D219, D221, D227, D228, D131, D132, D152, D230, D217] D218 t218 = true := by decide +kernel

theorem g218 : Good D218 := fun a ha => chk_sound a [D182, D17, D219, D221, D227, D228, D131, D132, D152, D230, D217] (refs_cons g182 (refs_cons g17 (refs_cons g219 (refs_cons g221 (refs_cons g227 (refs_cons g228 (refs_cons g131 (refs_cons g132 (refs_cons g152 (refs_cons g230 (refs_cons g217 refs_nil))))))))))) t218 D218 c218 (by decide) ha

def D232 : List ℕ := [13, F, F, F, F, F, F, 264290544, F, F, F, F, F, 536870898, F, F, F, F, 2114421283, F, F, F, F, F, 536870882, F, F, F, F, F, 2146972408]

set_option maxRecDepth 100000 in
def t232 : Nd :=
  (.n 13 16 (.l 7979149 100679474) .r)

set_option maxRecDepth 100000 in
theorem c232 : chk [D194] D232 t232 = true := by decide +kernel

theorem g232 : Good D232 := fun a ha => chk_sound a [D194] (refs_cons g194 refs_nil) t232 D232 c232 (by decide) ha

def D231 : List ℕ := [201327117, 12322, F, 26214412, 2080387870, F, F, 49376, F, F, F, F, F, 2147483635, F, F, F, F, 67601154, 25690124, 2144387324, F, F, F, 29475040, 2047345438, F, F, F, F, 1107297048]

set_option maxRecDepth 100000 in
def t231 : Nd :=
  (.n 18 256 (.l 509316 1106784811) (.n 18 512 (.l 509572 1106784299) (.n 25 256 (.l 33605012 1107243563) (.n 25
 512 (.l 33605268 1107243051) (.n 30 256 (.l 2113979796 33501739) (.n 30 512 (.l 2113980052 33501227) (.n 13
 1073741824 (.l 202899981 1879063778) (.n 13 536870912 (.l 202899981 1879063778) (.n 13 1 .r (.n 13 4194304 .r
 (.n 13 16777216 .r (.n 13 8388608 .r (.n 13 512 .r (.n 13 256 .r (.n 13 524288 .r (.n 0 8 .r (.n 0 512 (.l
 25690637 2117598450) .r)))))))))))))))))

set_option maxRecDepth 100000 in
theorem c231 : chk [D140, D24, D29, D30, D20, D89, D232, D217] D231 t231 = true := by decide +kernel

theorem g231 : Good D231 := fun a ha => chk_sound a [D140, D24, D29, D30, D20, D89, D232, D217] (refs_cons g140 (refs_cons g24 (refs_cons g29 (refs_cons g30 (refs_cons g20 (refs_cons g89 (refs_cons g232 (refs_cons g217 refs_nil)))))))) t231 D231 c231 (by decide) ha

def D234 : List ℕ := [201327109, 67158050, F, 33013772, 2080387870, F, F, 67354848, F, F, F, F, F, 2147483635, F, F, F, F, 67617538, 32096492, F, F, F, F, 31572192, 2049966878, F, F, F, F, 1110442780]

set_option maxRecDepth 100000 in
def t234 : Nd :=
  (.n 0 512 (.l 2014854797 109101106) (.n 19 64 (.l 997580 1953546291) (.n 19 128 (.l 997516 1953546291) (.n 24
 64 .r (.n 24 128 .r (.n 24 32 .r (.n 13 67117026 (.l 33144844 2114338803) (.n 13 33554432 .r (.n 13 268435456
 (.l 33144844 2047229747) (.n 13 1073741824 (.l 33144844 2047229747) (.n 13 536870912 (.l 33144844 2047229747)
 (.n 13 134217728 (.l 33144844 2114338611) (.n 13 1 (.l 33144844 2114338611) (.n 13 262144 .r (.n 13 16 (.l
 33144844 2114338611) (.n 13 524288 (.l 33013772 540467) (.n 19 32 (.l 201375765 1880032042) (.n 13 1048576 (.l
 32096268 2115387187) (.n 25 1073742594 (.l 202899469 1139015666) (.n 18 770 (.l 234881053 31981346) (.l
 2049966876 67616994)))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c234 : chk [D177, D187, D170] D234 t234 = true := by decide +kernel

theorem g234 : Good D234 := fun a ha => chk_sound a [D177, D187, D170] (refs_cons g177 (refs_cons g187 (refs_cons g170 refs_nil))) t234 D234 c234 (by decide) ha

def D233 : List ℕ := [201392653, 67125282, F, 5619724, 2080387870, F, F, 49376, 268434939, F, F, F, F, 2147483635, F, 100597738, F, F, 67502850, 32096488, F, F, F, F, 31506656, 2047869726, F, F, F, F, 1108345624]

set_option maxRecDepth 100000 in
def t233 : Nd :=
  (.n 0 65544 .r .r)

set_option maxRecDepth 100000 in
theorem c233 : chk [D207, D234] D233 t233 = true := by decide +kernel

theorem g233 : Good D233 := fun a ha => chk_sound a [D207, D234] (refs_cons g207 (refs_cons g234 refs_nil)) t233 D233 c233 (by decide) ha

def D213 : List ℕ := [67174925, 67141162, F, 1048588, 2080387870, F, F, 49376, 268434939, F, F, F, F, 2147483635, F, 100597738, F, F, 67502850, 25690120, 2144387324, F, F, F, 29409504, 2047869726, F, F, F, F, 1074791176]

set_option maxRecDepth 100000 in
def t213 : Nd :=
  (.n 25 1048576 (.l 36749332 2110734315) (.n 30 1048576 (.l 2117124116 30359531) (.n 0 65536 .r (.n 1 3592 (.n
 4 256 (.l 508308 1106787883) (.n 18 256 (.l 520580 33033771) (.n 25 256 (.l 34062740 1106787883) (.n 30 256
 (.l 2113991060 33492523) (.n 8 1 (.l 2113945116 33030627) (.n 8 4194304 (.l 2114387484 33030627) (.n 8 2097152
 (.l 2114387484 33030627) (.n 8 16777216 (.l 2113945116 33030627) (.n 8 8912896 (.l 2113945116 33030627) (.n 8
 1048576 (.l 2114387484 33030627) (.n 4 2 (.n 8 234895368 (.n 18 512 (.l 509444 536361466) (.n 8 134217728 .r
 (.n 8 67108864 .r (.n 0 512 (.n 8 33554432 .r .r) (.n 13 262144 (.l 236568589 29638642) (.n 13 131072 .r (.n
 13 65536 .r (.n 13 1073741824 (.l 1040236573 1073758178) (.n 13 32768 .r (.n 13 16384 .r (.n 13 268435456 .r
 (.n 13 536870912 (.l 234930205 1610629090) (.n 13 16777216 .r (.n 13 8388608 .r (.n 13 4194304 .r (.n 13
 2097152 .r (.n 13 524288 .r (.n 13 1048576 (.l 260685837 3162098) (.n 13 16 (.l 236470285 31670258) (.n 24
 16384 (.l 33144844 234897379) .r)))))))))))))))))))) .r) (.n 8 33554432 (.l 2080833052 66585059)
 .r)))))))))))) (.n 1 8192 .r (.n 1 4096 .r .r))))))

set_option maxRecDepth 100000 in
theorem c213 : chk [D207, D214, D131, D215, D19, D212, D29, D30, D24, D89, D218, D231, D233] D213 t213 = true := by decide +kernel

theorem g213 : Good D213 := fun a ha => chk_sound a [D207, D214, D131, D215, D19, D212, D29, D30, D24, D89, D218, D231, D233] (refs_cons g207 (refs_cons g214 (refs_cons g131 (refs_cons g215 (refs_cons g19 (refs_cons g212 (refs_cons g29 (refs_cons g30 (refs_cons g24 (refs_cons g89 (refs_cons g218 (refs_cons g231 (refs_cons g233 refs_nil))))))))))))) t213 D213 c213 (by decide) ha

def D236 : List ℕ := [1685598733, F, F, F, F, F, F, F, 134218210, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 1983051285, F, F, F, 1983051284]

set_option maxRecDepth 100000 in
def t236 : Nd :=
  (.n 26 1611661825 (.l 1685598733 402653666) (.l 1983051284 138412515))

set_option maxRecDepth 100000 in
theorem c236 : chk [] D236 t236 = true := by decide +kernel

theorem g236 : Good D236 := fun a ha => chk_sound a [] refs_nil t236 D236 c236 (by decide) ha

def D235 : List ℕ := [67109381, F, F, 26214412, 2080387870, F, F, 49376, 239074810, 32506851, F, F, F, 2147483635, F, F, F, F, 67617282, 31981800, 30458104, F, F, F, 16826592, 2050506526, 1983051293, F, F, F, 1108345352]

set_option maxRecDepth 100000 in
def t235 : Nd :=
  (.n 30 8 (.l 2113943580 33031139) (.n 26 8 (.l 101070876 167248867) (.n 20 49168 (.n 30 1048576 (.l 2115026964
 32456683) (.n 8 2621440 .r (.n 8 1048576 .r (.n 8 8 (.l 2113994260 33096171) (.n 8 8192 (.l 2113986068
 33104363) (.n 8 4096 (.l 2113979924 33108459) (.n 8 2048 (.l 2113992212 33098219) (.n 19 64 .r (.n 19 128 .r
 (.n 13 2116083440 (.l 1572879 2145451760) (.n 13 131072 .r (.n 13 65536 .r (.n 13 262144 (.l 1572879
 2145713904) (.n 8 1024 (.l 2113929756 33045987) .r)))))))))))))) (.n 8 33554432 .r (.n 8 134217728 .r (.n 8
 67108864 .r (.n 8 1572864 .r (.n 8 16384 (.n 0 512 (.l 941112845 132170226) .r) (.n 19 64 .r (.n 19 128 .r (.n
 0 67108864 .r (.n 8 2129936 .r (.n 8 131072 .r (.n 8 262144 .r (.n 8 65536 .r (.n 9 2097152 .r (.n 9 1048576
 (.n 19 32 .r (.n 24 16384 (.l 31998988 1049571) (.n 24 32768 (.l 32097292 1049571) (.l 941015573 132726250))))
 (.n 30 1048576 (.l 2117648404 29361123) .r))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c235 : chk [D228, D225, D17, D221, D227, D236, D229, D224, D132, D195, D226, D210] D235 t235 = true := by decide +kernel

theorem g235 : Good D235 := fun a ha => chk_sound a [D228, D225, D17, D221, D227, D236, D229, D224, D132, D195, D226, D210] (refs_cons g228 (refs_cons g225 (refs_cons g17 (refs_cons g221 (refs_cons g227 (refs_cons g236 (refs_cons g229 (refs_cons g224 (refs_cons g132 (refs_cons g195 (refs_cons g226 (refs_cons g210 refs_nil)))))))))))) t235 D235 c235 (by decide) ha

def D237 : List ℕ := [F, F, F, F, F, F, F, 2141700848, F, 25166560, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2142749432]

set_option maxRecDepth 100000 in
def t237 : Nd :=
  (.n 30 1048576 (.l 2117124116 29361123) (.n 30 8 (.l 2114043932 26739683) (.l 5767183 2141700848)))

set_option maxRecDepth 100000 in
theorem c237 : chk [] D237 t237 = true := by decide +kernel

theorem g237 : Good D237 := fun a ha => chk_sound a [] refs_nil t237 D237 c237 (by decide) ha

def D238 : List ℕ := [F, F, F, F, F, F, F, 2147012328, F, 33555235, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2146995720, F, F, F, F, F, 2146963176]

set_option maxRecDepth 100000 in
def t238 : Nd :=
  (.n 24 32768 (.l 33157260 33555235) .r)

set_option maxRecDepth 100000 in
theorem c238 : chk [D34] D238 t238 = true := by decide +kernel

theorem g238 : Good D238 := fun a ha => chk_sound a [D34] (refs_cons g34 refs_nil) t238 D238 c238 (by decide) ha

def D239 : List ℕ := [F, F, F, F, F, F, F, 2147012344, F, 33555235, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2147011080, F, F, F, F, F, 2146963176]

set_option maxRecDepth 100000 in
def t239 : Nd :=
  (.n 24 16384 (.l 33157260 33555235) (.n 7 16 (.l 2147088910 393457) .r))

set_option maxRecDepth 100000 in
theorem c239 : chk [D238] D239 t239 = true := by decide +kernel

theorem g239 : Good D239 := fun a ha => chk_sound a [D238] (refs_cons g238 refs_nil) t239 D239 c239 (by decide) ha

def D241 : List ℕ := [939524613, F, F, F, F, F, F, F, 134217194, 939573781, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 134168042, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t241 : Nd :=
  (.n 8 49152 (.l 941178381 132563442) (.l 939573781 134168042))

set_option maxRecDepth 100000 in
theorem c241 : chk [] D241 t241 = true := by decide +kernel

theorem g241 : Good D241 := fun a ha => chk_sound a [] refs_nil t241 D241 c241 (by decide) ha

def D240 : List ℕ := [517, F, F, F, F, F, F, F, 2147483130, 939573781, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 134168042, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t240 : Nd :=
  (.n 8 2114125840 (.l 1588749 2145894898) .r)

set_option maxRecDepth 100000 in
theorem c240 : chk [D241] D240 t240 = true := by decide +kernel

theorem g240 : Good D240 := fun a ha => chk_sound a [D241] (refs_cons g241 refs_nil) t240 D240 c240 (by decide) ha

def D242 : List ℕ := [508565, F, F, F, F, F, F, F, 2146975018, 393873, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2146991402, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t242 : Nd :=
  (.n 24 16384 (.l 33144844 394227) (.l 508565 2146975018))

set_option maxRecDepth 100000 in
theorem c242 : chk [] D242 t242 = true := by decide +kernel

theorem g242 : Good D242 := fun a ha => chk_sound a [] refs_nil t242 D242 c242 (by decide) ha

def D245 : List ℕ := [508421, F, F, F, 473447930, F, F, 264290544, 3685882, 492032, F, F, F, F, F, F, F, F, 2114421283, F, F, F, F, F, F, 2079866362, F, F, F, F, 1647837208]

set_option maxRecDepth 100000 in
def t245 : Nd :=
  (.n 18 34 (.l 2117631132 492322) (.n 18 1 .r (.n 18 536870912 .r (.n 18 1073741824 .r (.n 18 134217728 (.l
 134726149 372784634) (.n 18 33554432 (.l 1644675589 473447930) (.n 18 268435456 (.l 1879556613 116932090) (.n
 25 1073741824 (.l 1647853596 470254562) (.n 25 536870912 (.l 1647853596 336036834) (.n 25 268435456 (.l
 2050506780 67601378) (.n 25 134217728 (.l 2050506780 67601378) (.l 1007141381 66600442))))))))))))

set_option maxRecDepth 100000 in
theorem c245 : chk [D84, D80] D245 t245 = true := by decide +kernel

theorem g245 : Good D245 := fun a ha => chk_sound a [D84, D80] (refs_cons g84 (refs_cons g80 refs_nil)) t245 D245 c245 (by decide) ha

def D244 : List ℕ := [508421, F, F, F, 473447930, F, F, 234930416, 3685674, 229888, F, F, F, F, F, F, F, F, 2114421283, F, F, F, F, F, F, 2079866874, F, F, F, F, 1647837720]

set_option maxRecDepth 100000 in
def t244 : Nd :=
  (.n 25 512 (.l 33800852 1618754859) (.n 30 512 (.l 33307919 2114175728) .r))

set_option maxRecDepth 100000 in
theorem c244 : chk [D245] D244 t244 = true := by decide +kernel

theorem g244 : Good D244 := fun a ha => chk_sound a [D245] (refs_cons g245 refs_nil) t244 D244 c244 (by decide) ha

def D243 : List ℕ := [67109381, F, F, F, 2084061178, F, F, 49392, 239074618, 197120, F, F, F, F, F, F, F, F, 67568162, F, F, F, F, F, 2147467746, 2049967098, F, F, F, F, 1076888088]

set_option maxRecDepth 100000 in
def t243 : Nd :=
  (.n 25 1048576 (.l 36749332 2080834530) (.n 25 8 (.l 33618972 1946616802) (.n 30 512 (.l 5767183 2141700848)
 (.n 4 2013265920 (.l 2016461852 67568610) (.n 25 1073741824 (.l 1110506524 67568610) (.n 25 536870912 (.l
 1647377436 67568610) (.n 25 268435456 (.l 1915812892 67568610) (.n 25 134217728 (.l 2050030620 67568610) (.n 0
 67108864 (.l 202915853 36111346) (.n 8 134217728 .r (.n 8 67108864 .r (.n 8 33554432 .r (.n 8 524304 .r (.n 8
 262144 .r (.n 8 32768 .r (.n 8 16384 (.l 2014853645 130073074) (.n 4 512 (.l 242746383 25674480) (.n 8 131072
 .r (.n 8 65536 .r .r)))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c243 : chk [D131, D132, D244] D243 t243 = true := by decide +kernel

theorem g243 : Good D243 := fun a ha => chk_sound a [D131, D132, D244] (refs_cons g131 (refs_cons g132 (refs_cons g244 refs_nil))) t243 D243 c243 (by decide) ha

def D247 : List ℕ := [F, F, F, F, F, F, F, F, 8142315, F, 32507363, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2114175508]

set_option maxRecDepth 100000 in
def t247 : Nd :=
  (.n 8 1024 (.l 2114699804 32507363) (.l 2114176532 8141291))

set_option maxRecDepth 100000 in
theorem c247 : chk [] D247 t247 = true := by decide +kernel

theorem g247 : Good D247 := fun a ha => chk_sound a [] refs_nil t247 D247 c247 (by decide) ha

def D246 : List ℕ := [201339421, F, F, F, F, F, F, 2113390560, 8126946, F, 7342051, F, F, F, F, F, F, F, 2113390562, F, F, F, F, F, 33014240, F, F, F, F, F, 2081669632]

set_option maxRecDepth 100000 in
def t246 : Nd :=
  (.n 18 2 (.l 201339421 33538530) (.n 10 7341024 (.l 34093087 2113390560) (.n 30 1048576 (.l 2117582868 2019)
 .r)))

set_option maxRecDepth 100000 in
theorem c246 : chk [D247] D246 t246 = true := by decide +kernel

theorem g246 : Good D246 := fun a ha => chk_sound a [D247] (refs_cons g247 refs_nil) t246 D246 c246 (by decide) ha

def D248 : List ℕ := [517, F, F, 1048584, F, F, F, 134267104, 1703210, 201914901, 2147481082, 2147479543, 2147475451, 2147483635, F, F, F, F, 67600930, 32096268, 2144387324, F, F, F, 29409504, 2048393758, F, F, F, F, 1108345352]

set_option maxRecDepth 100000 in
def t248 : Nd :=
  (.n 8 524288 .r (.n 8 65536 .r (.n 8 32768 .r (.n 8 16384 (.l 941112845 132170226) .r))))

set_option maxRecDepth 100000 in
theorem c248 : chk [D131, D132, D196] D248 t248 = true := by decide +kernel

theorem g248 : Good D248 := fun a ha => chk_sound a [D131, D132, D196] (refs_cons g131 (refs_cons g132 (refs_cons g196 refs_nil))) t248 D248 c248 (by decide) ha

def D249 : List ℕ := [234946069, F, F, 32620556, 2080387870, F, F, 49376, 1638890, F, F, F, F, 2147483635, F, F, F, F, 67617282, 32096268, 2144387132, F, F, F, 29475052, 2050506526, F, F, F, F, 1108345368]

set_option maxRecDepth 100000 in
def t249 : Nd :=
  (.n 20 32 (.l 235339285 1638890) .r)

set_option maxRecDepth 100000 in
theorem c249 : chk [D230] D249 t249 = true := by decide +kernel

theorem g249 : Good D249 := fun a ha => chk_sound a [D230] (refs_cons g230 refs_nil) t249 D249 c249 (by decide) ha

def D250 : List ℕ := [F, F, F, F, F, F, F, 2113980144, 8142315, F, 32507875, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2113978896]

set_option maxRecDepth 100000 in
def t250 : Nd :=
  (.n 10 512 (.l 33503503 2113980144) .r)

set_option maxRecDepth 100000 in
theorem c250 : chk [D247] D250 t250 = true := by decide +kernel

theorem g250 : Good D250 := fun a ha => chk_sound a [D247] (refs_cons g247 refs_nil) t250 D250 c250 (by decide) ha

def D180 : List ℕ := [67175181, 239074874, F, 1048584, 2081436442, F, 130271091, 49376, 2147483131, 2147482615, 2147481595, 2147479543, 2147475451, 2147483635, F, 100597738, F, F, 67371778, 32030945, 30458096, 27836643, 22069488, 11128803, 16826592, 2047869722, 1983051549, F, F, F, 1074791176]

set_option maxRecDepth 100000 in
def t180 : Nd :=
  (.n 1 171933712 (.n 0 256 (.n 1 134217728 (.l 1644297629 402653218) (.n 1 2097168 (.l 2014969229 132513842)
 (.n 18 2 (.l 15645 134201570) (.n 18 67108864 (.l 15645 536854754) (.n 1 32768 (.l 2014871437 130252850) (.n
 13 516064 (.l 2146959391 524256) (.n 13 31457280 (.l 100663326 166199265) (.n 13 1048576 (.l 100663326
 142606305) (.n 13 524288 (.l 100663326 142606305) .r))))))))) (.n 8 268435682 (.l 746143245 268435938) (.n 8
 1073741824 (.l 1014578701 1073742306) (.n 8 536870912 (.l 209272333 1610613218) (.n 0 512 (.n 1 134217728 (.l
 1644297885 402653218) (.n 1 16 (.l 2014969485 132513842) (.n 18 2 (.l 797 134201570) (.n 18 67108864 (.l
 939524893 134201570) (.n 1 524288 (.l 509828 1081620523) (.n 1 1048576 (.l 509828 1182283819) (.l 941128333
 1206353970))))))) (.n 13 268443618 (.l 739835917 268451810) (.n 13 1073741824 (.l 202965005 1073758178) (.n 13
 536870912 (.l 202965005 1610629090) (.n 0 65536 (.n 1 134217728 (.l 260245 402653218) (.n 1 33554432 (.l
 163836053 369098786) (.n 1 16 (.l 5861517 505413682) (.n 24 224 (.l 245781 133971946) (.n 1 131072 (.l 7958669
 1711669298) (.n 1 262144 (.l 7960717 1711538226) (.n 1 524288 .r (.n 19 16384 (.l 555148 2129887282) (.n 13
 234881024 (.l 245781 503332834) (.n 13 262144 (.l 1687565 103170034) (.n 13 131072 .r (.n 13 16 .r (.n 8
 100843536 (.l 7944205 109232626) (.n 1 32768 (.l 7961485 100827186) (.n 25 256 (.l 42135956 2021461547) (.n 30
 256 (.l 2122510740 8195627) (.n 8 4194304 (.l 1650701 113426930) (.n 8 16777216 (.l 7942157 126009842) (.n 8
 8388608 (.l 7942157 109232626) (.n 8 134217728 (.l 7942157 511885810) (.n 8 262144 (.l 7942157 109494770) (.n
 8 2097152 (.l 5845005 111329778) (.n 13 4194304 .r (.n 13 16777216 .r (.n 13 8388608 .r (.n 13 2097152 .r (.n
 13 49152 .r (.n 13 524288 (.l 7454733 101203954) (.n 18 512 .r (.n 18 256 (.l 102760478 6291425)
 .r)))))))))))))))))))))))))))))) (.n 1 170852368 (.n 0 8 (.l 537950349 1609498674) (.n 20 224 (.l 234930197
 2047978) (.n 19 224 (.l 234930197 999402) (.n 24 224 (.l 234930197 33505258) (.n 13 168165393 (.l 33144844
 235290611) (.n 1 34471952 (.l 32632972 1712193586) (.n 13 67108864 (.l 33144844 235290611) (.n 25 256 (.l
 58913172 142151211) (.n 25 512 (.l 58914452 142149675) (.n 1 134217728 (.l 33157260 134217763) (.n 18 2 (.l
 2114992925 31965410) (.n 25 2 (.l 232259597 36110578) (.n 30 512 (.l 2114123412 7931947) (.n 30 256 (.l
 2114122132 7933483) (.n 30 1048576 (.l 33554463 2113929184) (.n 18 512 (.l 2113929244 33554403) (.n 18 256 (.l
 2113929244 33554403) (.n 25 1048576 .r (.l 2055258140 73859299))))))))))))))))))) (.n 19 64 (.l 817356
 26443827) (.n 19 128 (.l 817292 26443827) (.n 18 2 (.l 234881053 33538274) (.n 0 8 (.n 1 32768 (.l 2021161101
 126058546) .r) (.n 20 224 (.l 234930197 2047978) (.n 19 32 (.l 234930197 999402) (.n 24 224 (.l 234930197
 33505258) (.n 13 1 (.l 33144844 235290611) (.n 13 33554432 (.l 33144844 100679650) (.n 13 134217728 (.l
 33144844 235290611) (.n 13 67108864 (.l 33144844 235290611) (.n 13 16 .r (.n 13 524288 (.l 32620556 134889459)
 (.n 18 768 (.l 503840798 33030113) (.n 4 1048576 (.l 201848965 1882719034) (.n 30 1048576 .r (.n 1 1048576 (.l
 2123365276 7340067) (.n 25 2 .r (.l 2049966876 67616994))))))))))))))))))))))))))))) (.n 0 256 (.n 1 67108864
 .r (.n 1 16384 (.l 941112717 1205911602) (.n 18 256 (.l 508292 1081622059) (.n 25 256 (.l 33603988 1107246635)
 (.n 19 224 (.l 49429 2114928362) (.n 20 224 (.l 35701013 2015313642) (.n 24 224 (.l 49429 2147434218) (.n 13
 101064690 .r (.n 30 256 (.l 2113978772 33504811) (.n 18 512 (.l 100663582 2046820065) (.n 13 268435456 .r (.n
 13 1073741824 .r (.n 13 536870912 .r (.n 13 134217728 .r (.n 13 1 .r (.n 13 524288 .r (.n 1 8192 .r (.n 1 4096
 .r (.n 1 1536 .r (.n 25 512 (.l 33617812 1082066987) .r)))))))))))))))))))) (.n 8 226 (.l 1008271885 482) (.n
 8 268435456 (.l 739836429 268435938) (.n 8 1073741824 (.l 1008271885 1073742306) (.n 8 536870912 (.l 202965517
 1610613218) (.n 4 1048576 (.n 19 1 (.l 3194900 2144288747) (.n 19 4194304 (.l 3194900 2144288747) (.n 19
 16777216 (.l 3194900 2144288747) (.n 19 8388608 (.l 3194900 2144288747) (.n 1 67108864 (.l 3209364 1707081763)
 (.n 8 134217728 (.l 3670044 260047331) (.n 8 67108864 (.l 3195028 1170211107) (.n 8 33554432 (.l 3195028
 1136656675) (.n 8 1 (.l 3195028 1103102243) (.n 8 16777216 (.l 3195028 1103102243) (.n 8 8388608 (.l 3195028
 1103102243) (.n 8 4194304 (.l 3195028 1103102243) (.n 9 482 (.l 4177948 29361123) (.n 9 268435456 (.l 3145756
 528483299) (.n 9 1073741824 (.l 3145756 1333789667) (.n 9 536870912 (.l 3145756 796918755) (.n 9 33554432 (.l
 4128796 503317474) (.n 9 16777216 (.l 4177948 29361123) (.n 9 8388608 (.l 4177948 29361123) (.n 9 4194304 (.l
 4177948 29361123) (.n 9 262144 (.l 3915796 96732131) (.n 9 131072 (.l 3194900 260506595) (.n 9 65536 (.l
 3194900 101123042) (.n 10 96977890 (.l 3145756 2110244835) (.n 10 1 (.l 4177948 29362147) (.n 19 224 (.l
 3194900 2144288747) (.n 13 71819235 (.l 3145756 2143813603) (.n 13 268435456 (.l 4128796 805322723) (.n 13
 16777216 .r (.n 13 134217728 (.l 4128796 939540451) (.n 13 1073741824 (.l 4177948 1073758178) (.n 13 536870912
 (.l 4177948 1610629090) (.n 13 8388608 .r (.n 13 33554432 (.l 4128796 503332835) (.n 18 67108864 (.l 3145758
 235389153) (.n 19 2097152 (.n 20 49168 (.l 1097748 242171883) (.n 21 1 (.l 2621455 30916848) (.n 20 16777216
 (.l 17874964 242171883) (.n 21 16777216 (.l 19398671 14139632) (.n 20 8388608 (.l 9486356 258949099) (.n 20 64
 (.l 1097812 242171819) (.n 20 128 (.l 1097876 242171691) (.n 20 32 (.l 107479055 26722544) (.n 21 224 (.l
 13680660 3096554) (.n 13 2621440 (.n 22 16777216 (.l 22020124 11534307) (.n 21 8388608 (.l 61341711 5751024)
 (.l 13631516 3145698))) (.n 22 64 (.l 6930508 261504947) (.n 22 128 (.l 6930572 261504819) (.n 24 16384 (.l
 32096268 1064947) (.n 0 65536 .r (.n 0 67108864 .r (.n 8 507920 (.l 135791245 1206370610) (.n 23 49152 .r (.n
 1 16384 (.l 2014853773 130072626) (.n 25 256 (.l 35701140 1104756267) (.n 30 256 (.l 2114175380 30948907) (.n
 18 256 (.l 508292 1104690731) (.n 21 16384 (.l 2637836 261111795) (.n 21 32768 .r (.n 22 48 (.l 27787279
 5292272) (.l 22069268 11079659))))))))))))))))))))))))) (.n 13 524288 (.l 3145756 101711842) (.l 638988
 32522227)))))))))))))))))))))))))))))))))))))) (.n 19 1 (.n 25 1048576 (.l 36749332 2110734315) (.n 30 1048576
 (.l 2117124116 30359531) (.n 0 65536 .r (.n 1 67125248 (.n 0 8 .r (.n 0 512 (.l 2014854797 115392562) (.n 13
 8162 (.l 201375765 16354) (.n 13 268435456 (.l 201375765 268451810) (.n 13 1073741824 (.l 201375765
 1073758178) (.n 13 536870912 (.l 201375765 1610629090) (.n 24 64 .r (.n 24 128 .r (.n 24 32 .r (.n 1 67108864
 (.l 33159308 1946157091) (.n 13 67108864 .r .r))))))))))) (.n 4 256 (.l 508308 1106787883) (.n 18 256 (.l
 508292 33046059) (.n 25 256 (.l 34062740 33046059) (.n 30 256 (.l 2113978772 27213355) (.n 8 1 (.l 2113945116
 33030627) (.n 8 4194304 (.l 2114387484 33030627) (.n 8 2097152 (.l 2114387484 33030627) (.n 8 16777216 (.l
 2113945116 33030627) (.n 8 8388608 (.l 2113945116 33030627) (.n 8 524288 (.l 2114387484 33030627) (.n 8
 1048576 (.l 2114387484 33030627) (.n 4 2 (.n 8 507920 .r (.n 18 67108864 (.l 1879048734 268419297) (.n 13
 2131713971 (.n 0 67108872 (.n 13 262144 (.l 236470285 1910980594) (.n 13 131072 .r (.n 13 65536 .r (.n 13
 268435456 .r (.n 13 1073741824 (.l 234930205 1879064546) (.n 13 536870912 (.l 234930205 1879064546) (.n 13
 16384 .r (.n 13 16777232 (.l 236470285 31670258) (.n 24 16384 (.l 32620556 235421683) (.n 0 67108864 .r
 .r)))))))))) (.n 8 67108864 .r (.n 8 33554432 .r .r))) (.n 30 8 (.l 2114469916 33013731) (.l 917519
 2146500336))))) (.n 8 33554432 (.l 2080833052 66585059) .r))))))))))))))))) (.n 19 16777216 .r (.n 19 8388608
 .r (.n 0 65544 .r (.n 1 67125248 .r (.n 18 256 (.l 508292 1106787883) (.n 25 256 (.l 33603988 1107246635) (.n
 30 256 (.l 2113978772 27213355) (.n 26 256 (.l 101171604 33046059) (.n 8 29360129 (.l 2117090844 29360611) (.n
 9 7340515 (.n 19 32768 (.l 622604 267781107) (.n 19 16384 (.l 540684 267879411) .r)) (.n 9 16777216 .r (.n 9
 8388608 .r (.n 9 33554432 (.n 24 32768 .r (.n 24 16384 .r (.n 0 67108864 (.l 234930197 33489898) (.n 8
 102760448 .r (.n 8 180240 (.l 2014853645 130269682) (.l 570475029 436026858)))))) (.n 9 268435456 (.n 0
 67108864 (.l 207110157 268436450) (.n 24 16384 (.l 33047564 469763042) (.n 24 32768 (.l 33145868 469763042)
 .r))) (.n 9 536870912 (.n 0 67108864 (.l 207110157 1610613730) (.n 24 16384 (.l 33046540 1711768562) (.n 24
 32768 (.l 33128460 1711670258) .r))) (.n 9 1073741824 (.n 0 67108864 (.l 207110157 1073742818) (.n 24 49152
 (.l 33144844 1174799346) (.n 8 237486096 (.l 538459661 535282162) (.l 2013512213 133709290)))) (.n 9 262144
 (.n 24 49152 (.l 33145868 101057522) (.n 0 67108864 (.l 234930197 33096682) (.n 24 64 (.l 33047628 101122994)
 (.n 24 128 (.l 33047692 101122866) (.n 8 262144 .r (.n 8 131072 .r (.n 8 65536 .r (.n 8 32768 .r (.n 8 16384
 (.l 941112845 132170226) (.n 8 16 .r .r)))))))))) (.n 9 131072 .r (.n 9 65536 .r (.n 10 7341027 (.n 19 32768
 (.l 622604 267782131) (.n 19 16384 (.l 540684 267880435) (.n 30 8 (.l 2113943580 33032163) (.n 26 8 (.l
 100677660 167249891) (.n 8 33554432 .r (.n 8 134217728 .r (.n 8 70647824 (.n 8 70516752 (.n 8 70254608 (.n 8
 2097152 .r (.n 8 1048576 .r .r)) (.n 0 512 .r (.n 24 49152 (.l 33157132 100925938) (.l 234942485 33031146))))
 .r) (.n 19 224 .r (.n 20 64 (.n 10 1049568 (.l 6815759 2140653552) (.l 1589324 31459235)) (.n 20 128 (.n 0
 67108864 .r (.n 10 867 (.l 1573004 130271091) .r)) (.n 8 524288 .r (.n 0 67108864 .r (.n 8 65536 .r (.n 8
 32768 .r (.n 8 16384 (.l 941112845 132170226) (.n 9 524288 .r (.n 8 8 .r (.n 13 2126568946 (.l 1573389
 2145451506) (.n 13 131072 .r (.n 13 65536 .r (.n 13 262144 .r (.n 13 16777216 .r (.n 13 524288 .r (.n 13
 2097152 .r (.n 18 512 (.l 2114453534 7864289) (.n 8 2048 .r (.n 8 8192 .r (.n 8 4096 .r (.n 10 4194304 .r (.n
 10 1 (.l 2117087772 29361635) (.n 10 2097152 .r (.n 10 1048576 .r (.n 30 1048576 (.l 2117136404 2018)
 .r))))))))))))))))))))))))))))))))) (.n 19 224 .r (.n 0 67108864 .r (.n 8 134217728 .r (.n 8 67108864 .r (.n 8
 33554432 .r (.n 8 16 .r (.n 8 131072 .r (.n 8 262144 .r (.n 8 2097152 .r
 .r)))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c180 : chk [D128, D181, D17, D74, D23, D28, D30, D185, D143, D144, D92, D91, D186, D189, D27, D135, D97, D190, D191, D53, D193, D207, D177, D129, D208, D212, D192, D182, D131, D209, D213, D234, D235, D237, D238, D239, D240, D132, D242, D243, D227, D236, D246, D225, D217, D248, D249, D197, D206, D198, D199, D200, D250] D180 t180 = true := by decide +kernel

theorem g180 : Good D180 := fun a ha => chk_sound a [D128, D181, D17, D74, D23, D28, D30, D185, D143, D144, D92, D91, D186, D189, D27, D135, D97, D190, D191, D53, D193, D207, D177, D129, D208, D212, D192, D182, D131, D209, D213, D234, D235, D237, D238, D239, D240, D132, D242, D243, D227, D236, D246, D225, D217, D248, D249, D197, D206, D198, D199, D200, D250] (refs_cons g128 (refs_cons g181 (refs_cons g17 (refs_cons g74 (refs_cons g23 (refs_cons g28 (refs_cons g30 (refs_cons g185 (refs_cons g143 (refs_cons g144 (refs_cons g92 (refs_cons g91 (refs_cons g186 (refs_cons g189 (refs_cons g27 (refs_cons g135 (refs_cons g97 (refs_cons g190 (refs_cons g191 (refs_cons g53 (refs_cons g193 (refs_cons g207 (refs_cons g177 (refs_cons g129 (refs_cons g208 (refs_cons g212 (refs_cons g192 (refs_cons g182 (refs_cons g131 (refs_cons g209 (refs_cons g213 (refs_cons g234 (refs_cons g235 (refs_cons g237 (refs_cons g238 (refs_cons g239 (refs_cons g240 (refs_cons g132 (refs_cons g242 (refs_cons g243 (refs_cons g227 (refs_cons g236 (refs_cons g246 (refs_cons g225 (refs_cons g217 (refs_cons g248 (refs_cons g249 (refs_cons g197 (refs_cons g206 (refs_cons g198 (refs_cons g199 (refs_cons g200 (refs_cons g250 refs_nil))))))))))))))))))))))))))))))))))))))))))))))))))))) t180 D180 c180 (by decide) ha

def D254 : List ℕ := [517, F, F, F, F, F, F, F, 2147483130, F, F, 1743179250, F, F, F, F, F, F, F, F, F, F, F, F, 503265770, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t254 : Nd :=
  (.n 8 1711328272 (.l 135868941 1743179250) (.l 570476053 503265770))

set_option maxRecDepth 100000 in
theorem c254 : chk [] D254 t254 = true := by decide +kernel

theorem g254 : Good D254 := fun a ha => chk_sound a [] refs_nil t254 D254 c254 (by decide) ha

def D261 : List ℕ := [1007141125, 37227770, F, F, F, F, F, F, F, F, F, F, F, 34078690, F, F, F, F, 67617059, F, F, F, F, F, 33144844, 2050493690, F, F, F, F, 2047344668]

set_option maxRecDepth 100000 in
def t261 : Nd :=
  (.n 13 33554432 (.l 33144844 100679650) .r)

set_option maxRecDepth 100000 in
theorem c261 : chk [D136] D261 t261 = true := by decide +kernel

theorem g261 : Good D261 := fun a ha => chk_sound a [D136] (refs_cons g136 refs_nil) t261 D261 c261 (by decide) ha

def D266 : List ℕ := [50693, F, F, F, 2080901626, F, F, F, 490, F, F, F, F, 524083, F, F, F, F, 2114453283, F, F, F, F, F, 33144876, 2062564346, F, F, F, F, 2050490396]

set_option maxRecDepth 100000 in
def t266 : Nd :=
  (.n 18 536870912 (.l 537394693 503841274) (.n 18 268435456 (.l 805830149 101188090) (.n 18 134217728 (.l
 941096453 101188090) (.n 18 33554432 (.l 35124741 2080901626) (.n 18 1073741824 (.l 1074265605 503841274) (.n
 25 512 (.l 35714580 471337451) (.n 24 32 (.l 234944021 301533674) .r)))))))

set_option maxRecDepth 100000 in
theorem c266 : chk [D157] D266 t266 = true := by decide +kernel

theorem g266 : Good D266 := fun a ha => chk_sound a [D157] (refs_cons g157 refs_nil) t266 D266 c266 (by decide) ha

def D265 : List ℕ := [517, F, F, F, 2080901626, F, F, F, 32234, F, F, F, F, 507186, F, F, F, F, 2114453283, F, F, F, F, F, 33144876, 2062564346, F, F, F, F, 2050490396]

set_option maxRecDepth 100000 in
def t265 : Nd :=
  (.n 8 8192 (.l 2014855693 101170674) (.n 8 4096 (.l 2014855693 101170674) (.n 8 2048 (.l 2014855693 101170674)
 (.n 8 1024 (.l 1075331597 535281138) (.n 8 16384 (.l 1075395085 535216626) .r)))))

set_option maxRecDepth 100000 in
theorem c265 : chk [D266] D265 t265 = true := by decide +kernel

theorem g265 : Good D265 := fun a ha => chk_sound a [D266] (refs_cons g266 refs_nil) t265 D265 c265 (by decide) ha

def D269 : List ℕ := [2080423957, F, F, 31473676, F, F, F, F, F, F, F, F, F, 671730, F, F, F, F, F, F, F, F, F, F, 133730282, F, F, F, F, F, 2146451468]

set_option maxRecDepth 100000 in
def t269 : Nd :=
  (.n 24 32768 (.l 31571980 503988210) (.n 24 100663296 (.l 2146451468 999411) (.l 2080423957 33034218)))

set_option maxRecDepth 100000 in
theorem c269 : chk [] D269 t269 = true := by decide +kernel

theorem g269 : Good D269 := fun a ha => chk_sound a [] refs_nil t269 D269 c269 (by decide) ha

def D268 : List ℕ := [2080423957, F, F, 31473676, F, F, F, F, F, F, F, F, F, 671730, F, F, F, F, F, F, F, F, F, F, 133746666, F, F, F, F, F, 2146451468]

set_option maxRecDepth 100000 in
def t268 : Nd :=
  (.n 24 16384 (.l 31473676 504053746) .r)

set_option maxRecDepth 100000 in
theorem c268 : chk [D269] D268 t268 = true := by decide +kernel

theorem g268 : Good D268 := fun a ha => chk_sound a [D269] (refs_cons g269 refs_nil) t268 D268 c268 (by decide) ha

def D267 : List ℕ := [201326597, F, F, 31473676, 2080375358, F, F, 100909296, F, F, F, F, F, 65072, F, F, F, F, 2114437667, F, F, F, F, F, 33079338, 2050506558, F, F, F, F, 1076887564]

set_option maxRecDepth 100000 in
def t267 : Nd :=
  (.n 4 546 (.l 202965005 283181042) (.n 4 1073741824 (.l 1008271501 1073807154) (.n 4 536870912 (.l 202965133
 1610678066) (.n 7 33554432 (.l 470544414 33554657) (.n 24 32 (.l 201572373 301469674) (.n 13 16 .r (.n 7
 67108864 (.l 33157134 201326817) (.n 18 33554979 (.l 2084044828 38272995) (.n 7 16 (.l 2114449414 15204593)
 (.n 25 544 (.l 202899469 1927806962) .r))))))))))

set_option maxRecDepth 100000 in
theorem c267 : chk [D268, D16] D267 t267 = true := by decide +kernel

theorem g267 : Good D267 := fun a ha => chk_sound a [D268, D16] (refs_cons g268 (refs_cons g16 refs_nil)) t267 D267 c267 (by decide) ha

def D271 : List ℕ := [517, F, F, F, 2080902138, F, F, F, 15850, F, F, F, F, 57650, F, F, F, F, 2114453283, F, F, F, F, F, 33144876, 2062564346, F, F, F, F, 2050490396]

set_option maxRecDepth 100000 in
def t271 : Nd :=
  (.n 8 8192 (.l 135863821 369156594) (.n 8 4096 (.l 135857677 369162738) (.n 8 2048 (.l 135857677 369162738)
 (.n 8 1024 (.l 135856653 394329586) (.n 4 512 (.l 2160148 504891883) .r)))))

set_option maxRecDepth 100000 in
theorem c271 : chk [D266] D271 t271 = true := by decide +kernel

theorem g271 : Good D271 := fun a ha => chk_sound a [D266] (refs_cons g266 refs_nil) t271 D271 c271 (by decide) ha

def D270 : List ℕ := [517, F, F, F, 2080902138, F, F, F, 32234, F, F, F, F, 57650, F, F, F, F, 2114453283, F, F, F, F, F, 33144876, 2062564346, F, F, F, F, 2050490396]

set_option maxRecDepth 100000 in
def t270 : Nd :=
  (.n 8 16384 (.l 1612265997 532726258) .r)

set_option maxRecDepth 100000 in
theorem c270 : chk [D271] D270 t270 = true := by decide +kernel

theorem g270 : Good D270 := fun a ha => chk_sound a [D271] (refs_cons g271 refs_nil) t270 D270 c270 (by decide) ha

def D264 : List ℕ := [67109381, F, F, 31473676, 2080375354, F, F, 100909296, 32234, F, F, F, F, 516144, F, F, F, F, 2114437667, F, F, F, F, F, 33079336, 2049981242, F, F, F, F, 1076887564]

set_option maxRecDepth 100000 in
def t264 : Nd :=
  (.n 13 491520 (.n 18 546 (.l 2117599260 507683) (.n 18 1 (.l 2117599260 524067) (.n 7 16 (.l 2114449414
 29363449) (.n 4 512 (.l 3146268 2139603169) (.n 0 67108864 (.n 18 268435456 (.l 202915853 268943330) (.n 18
 1073741824 (.l 239091869 1074249506) (.n 4 32 (.l 772272261 1105727290) (.n 24 32 (.l 235388949 301481962) (.n
 25 546 (.l 202915853 333955058) (.n 7 33554432 (.l 33550348 33554657) .r)))))) .r))))) (.n 0 67108864 .r .r))

set_option maxRecDepth 100000 in
theorem c264 : chk [D170, D265, D267, D270] D264 t264 = true := by decide +kernel

theorem g264 : Good D264 := fun a ha => chk_sound a [D170, D265, D267, D270] (refs_cons g170 (refs_cons g265 (refs_cons g267 (refs_cons g270 refs_nil)))) t264 D264 c264 (by decide) ha

def D263 : List ℕ := [67109381, F, F, 31473676, 1610612752, F, F, 100843760, 235404794, F, F, F, F, 34070576, F, F, F, F, 2114437667, F, F, F, F, F, 66633760, 2049981242, F, F, F, F, 1073741832]

set_option maxRecDepth 100000 in
def t263 : Nd :=
  (.n 7 100663296 (.l 1610739742 267911393) (.n 24 33554432 .r (.n 8 229392 (.l 202914317 1642316274) (.n 13
 33554432 (.l 1610727452 35143651) (.n 0 67108864 (.l 202899469 1642594290) (.n 8 100663296 .r (.n 8 134217728
 .r (.n 8 262144 .r .r))))))))

set_option maxRecDepth 100000 in
theorem c263 : chk [D35, D131, D132, D264] D263 t263 = true := by decide +kernel

theorem g263 : Good D263 := fun a ha => chk_sound a [D35, D131, D132, D264] (refs_cons g35 (refs_cons g131 (refs_cons g132 (refs_cons g264 refs_nil)))) t263 D263 c263 (by decide) ha

def D274 : List ℕ := [2080423957, F, F, 31457292, F, F, F, 2114519024, F, F, F, F, F, 540656, F, F, F, F, F, F, F, F, F, F, 133746666, F, F, F, F, F, 2146452236]

set_option maxRecDepth 100000 in
def t274 : Nd :=
  (.n 30 768 (.l 32964623 2114519024) .r)

set_option maxRecDepth 100000 in
theorem c274 : chk [D268] D274 t274 = true := by decide +kernel

theorem g274 : Good D274 := fun a ha => chk_sound a [D268] (refs_cons g268 refs_nil) t274 D274 c274 (by decide) ha

def D273 : List ℕ := [2080423957, F, F, 31457292, 2080387870, F, F, 67158240, F, F, F, F, F, 524016, F, F, F, F, 2114438115, F, F, F, F, F, 33079304, 2050506526, F, F, F, F, 1110442764]

set_option maxRecDepth 100000 in
def t273 : Nd :=
  (.n 13 262144 .r (.n 13 16 .r .r))

set_option maxRecDepth 100000 in
theorem c273 : chk [D170, D274, D171] D273 t273 = true := by decide +kernel

theorem g273 : Good D273 := fun a ha => chk_sound a [D170, D274, D171] (refs_cons g170 (refs_cons g274 (refs_cons g171 refs_nil))) t273 D273 c273 (by decide) ha

def D272 : List ℕ := [1006649349, F, F, 31457292, 2080387870, F, F, 67158256, F, F, F, F, F, 507632, F, F, F, F, 2114438115, F, F, F, F, F, 33079336, 2050506558, F, F, F, F, 1110442764]

set_option maxRecDepth 100000 in
def t272 : Nd :=
  (.n 25 546 (.l 1008222221 65519602) (.n 24 32 (.l 1006682133 33492970) (.n 7 67108880 (.l 33157132 1275068657)
 .r)))

set_option maxRecDepth 100000 in
theorem c272 : chk [D273] D272 t272 = true := by decide +kernel

theorem g272 : Good D272 := fun a ha => chk_sound a [D273] (refs_cons g273 refs_nil) t272 D272 c272 (by decide) ha

def D276 : List ℕ := [67109381, F, F, 31457292, 2080375098, F, F, 100712688, 235404794, F, F, F, F, 506928, F, F, F, F, 2114437923, F, F, F, F, F, 33079328, 2049981242, F, F, F, F, 1110441992]

set_option maxRecDepth 100000 in
def t276 : Nd :=
  (.n 0 67108864 (.n 4 34 (.l 236470285 300400626) (.n 7 33554432 .r .r)) (.n 8 134217728 .r (.n 8 67108864 .r
 (.n 8 33554432 .r (.n 8 16 .r (.n 8 131072 .r (.n 8 262144 .r (.n 8 65536 .r (.n 8 32768 .r .r)))))))))

set_option maxRecDepth 100000 in
theorem c276 : chk [D38, D272, D131, D132, D265] D276 t276 = true := by decide +kernel

theorem g276 : Good D276 := fun a ha => chk_sound a [D38, D272, D131, D132, D265] (refs_cons g38 (refs_cons g272 (refs_cons g131 (refs_cons g132 (refs_cons g265 refs_nil))))) t276 D276 c276 (by decide) ha

def D277 : List ℕ := [67109381, F, F, 31473676, 2080375354, F, F, 100909296, 235404794, F, F, F, F, 57392, F, F, F, F, 2114437667, F, F, F, F, F, 33079328, 2049981242, F, F, F, F, 1076887564]

set_option maxRecDepth 100000 in
def t277 : Nd :=
  (.n 0 67108864 .r (.n 8 235339776 .r (.n 8 32768 .r (.n 8 16384 .r (.n 8 16 .r .r)))))

set_option maxRecDepth 100000 in
theorem c277 : chk [D267, D132, D270, D271] D277 t277 = true := by decide +kernel

theorem g277 : Good D277 := fun a ha => chk_sound a [D267, D132, D270, D271] (refs_cons g267 (refs_cons g132 (refs_cons g270 (refs_cons g271 refs_nil)))) t277 D277 c277 (by decide) ha

def D275 : List ℕ := [67109381, F, F, 31457292, 469762098, F, F, 100712688, 235404794, F, F, F, F, 34070576, F, F, F, F, 2114437667, F, F, F, F, F, 66633760, 2049981242, F, F, F, F, 1073741832]

set_option maxRecDepth 100000 in
def t275 : Nd :=
  (.n 13 34045968 (.n 24 16384 (.l 33046540 503824370) (.n 13 491536 (.n 24 33554432 (.l 2146959372 524275) .r)
 (.n 4 134217728 (.l 2013986844 100679650) (.n 4 67108864 (.l 2081095708 33570787) (.n 8 131072 (.l 1813592589
 300335602) (.n 8 65536 (.l 1813527053 300401138) (.n 8 262144 (.l 1813592589 300335602) (.n 24 32768 (.l
 33128460 2114338610) (.n 7 100663296 (.l 49175 2147421928) (.n 24 33554432 .r (.n 0 67108864 (.l 235126805
 33034218) (.n 8 134217728 .r .r)))))))))))) (.n 24 33554432 (.l 2146959372 262131) .r))

set_option maxRecDepth 100000 in
theorem c275 : chk [D276, D35, D131, D133, D277] D275 t275 = true := by decide +kernel

theorem g275 : Good D275 := fun a ha => chk_sound a [D276, D35, D131, D133, D277] (refs_cons g276 (refs_cons g35 (refs_cons g131 (refs_cons g133 (refs_cons g277 refs_nil))))) t275 D275 c275 (by decide) ha

def D262 : List ℕ := [67109381, F, F, 31457292, 2080375346, F, F, 100712688, 235404794, F, F, F, F, 34070576, F, F, F, F, 2114437667, F, F, F, F, F, 66633760, 2049981242, F, F, F, F, 1073741832]

set_option maxRecDepth 100000 in
def t262 : Nd :=
  (.n 4 1073741824 .r (.n 4 536870912 .r (.n 4 512 (.n 7 33554432 .r (.n 24 33554432 .r (.n 8 134217728 (.l
 80412 402653666) (.n 8 8 (.l 65044 1573355) (.n 0 512 (.l 135791117 132644338) (.n 8 65536 (.l 50708
 135856619) (.n 8 262144 (.l 50708 1835499) (.n 8 131072 (.l 50708 136184299) (.n 13 458752 .r (.n 13 32768 .r
 (.n 13 16384 .r .r))))))))))) .r)))

set_option maxRecDepth 100000 in
theorem c262 : chk [D263, D38, D35, D272, D267, D159, D275] D262 t262 = true := by decide +kernel

theorem g262 : Good D262 := fun a ha => chk_sound a [D263, D38, D35, D272, D267, D159, D275] (refs_cons g263 (refs_cons g38 (refs_cons g35 (refs_cons g272 (refs_cons g267 (refs_cons g159 (refs_cons g275 refs_nil))))))) t262 D262 c262 (by decide) ha

def D260 : List ℕ := [67109637, 3673146, F, 31457292, 2080375354, F, F, 100712672, 2114452986, F, F, F, F, 34070576, F, F, F, F, 2114437155, F, F, F, F, F, 66633728, 2049968186, F, F, F, F, 1073741832]

set_option maxRecDepth 100000 in
def t260 : Nd :=
  (.n 13 16 (.l 2147074060 409395) (.n 4 8 (.l 28 2116026339) (.n 0 256 (.n 18 33554432 (.l 34075013 2113408570)
 (.n 18 536870912 (.l 671609221 372772410) (.n 18 268435456 (.l 805826949 104336954) (.n 18 134217728 (.l
 940044677 104336954) (.n 18 1073741824 (.l 1208480133 104336954) (.n 24 33554432 .r .r)))))) (.n 8 1879048192
 (.l 202979853 1879048674) .r))))

set_option maxRecDepth 100000 in
theorem c260 : chk [D34, D261, D262] D260 t260 = true := by decide +kernel

theorem g260 : Good D260 := fun a ha => chk_sound a [D34, D261, D262] (refs_cons g34 (refs_cons g261 (refs_cons g262 refs_nil))) t260 D260 c260 (by decide) ha

def D279 : List ℕ := [1006634757, 1206120498, F, 31571980, F, F, F, 101105905, F, F, F, F, F, 2082357235, F, F, F, F, F, F, F, F, F, F, 133726440, F, F, F, F, F, 2146963432]

set_option maxRecDepth 100000 in
def t279 : Nd :=
  (.n 24 32768 (.l 31571980 2082357235) .r)

set_option maxRecDepth 100000 in
theorem c279 : chk [D176] D279 t279 = true := by decide +kernel

theorem g279 : Good D279 := fun a ha => chk_sound a [D176] (refs_cons g176 refs_nil) t279 D279 c279 (by decide) ha

def D278 : List ℕ := [1006634757, 1206120498, F, 31473676, F, F, F, 101105905, F, F, F, F, F, 2082357235, F, F, F, F, F, F, F, F, F, F, 133742824, F, F, F, F, F, 2146963432]

set_option maxRecDepth 100000 in
def t278 : Nd :=
  (.n 24 16384 (.l 31473676 2082422771) .r)

set_option maxRecDepth 100000 in
theorem c278 : chk [D279] D278 t278 = true := by decide +kernel

theorem g278 : Good D278 := fun a ha => chk_sound a [D279] (refs_cons g279 refs_nil) t278 D278 c278 (by decide) ha

def D259 : List ℕ := [67109637, 65066, F, 31457292, 2080375610, F, F, 100712688, 2114452986, F, F, F, F, 34070576, F, F, F, F, 2114437923, F, F, F, F, F, 66633760, 2049968954, F, F, F, F, 1073741832]

set_option maxRecDepth 100000 in
def t259 : Nd :=
  (.n 1 8 (.n 4 256 (.l 61844 8326187) (.n 18 512 (.l 522116 7866411) (.n 18 256 (.l 520580 7867435) (.n 25 512
 (.l 33617556 33490987) (.n 25 256 (.l 33616276 33492523) (.n 24 32 (.l 201377557 1912539370) (.n 7 16 (.l
 133823246 134611185) .r))))))) (.n 0 256 (.l 2014839053 132644594) (.n 8 1879048192 (.l 202979853 1879048674)
 (.n 1 15872 (.n 4 256 (.l 49556 33504811) (.n 18 256 (.l 508292 33046075) (.n 4 8 (.n 7 33554432 .r (.n 24
 33554432 .r (.n 13 33554432 (.l 49180 35143651) (.n 13 262144 .r (.n 13 131072 .r (.n 13 65536 .r .r))))))
 .r))) (.n 0 512 (.l 2014853773 132366386) (.n 18 34 (.l 202899469 1879556322) (.n 18 1 .r (.n 25 34 (.l
 2081947661 65535986) (.n 24 32 .r (.n 4 268435490 (.l 1813526669 299941938) (.n 24 33554432 .r (.n 13 16 .r
 (.n 18 33554432 (.l 2080899868 40354019) (.n 13 262144 .r .r))))))))))))))

set_option maxRecDepth 100000 in
theorem c259 : chk [D260, D38, D35, D276, D277, D262, D84, D177, D176, D268, D278, D187] D259 t259 = true := by decide +kernel

theorem g259 : Good D259 := fun a ha => chk_sound a [D260, D38, D35, D276, D277, D262, D84, D177, D176, D268, D278, D187] (refs_cons g260 (refs_cons g38 (refs_cons g35 (refs_cons g276 (refs_cons g277 (refs_cons g262 (refs_cons g84 (refs_cons g177 (refs_cons g176 (refs_cons g268 (refs_cons g278 (refs_cons g187 refs_nil)))))))))))) t259 D259 c259 (by decide) ha

def D258 : List ℕ := [67109637, 65066, F, 31457292, 2080375610, F, F, 100712688, 2147483131, F, F, F, F, 65527856, F, F, F, F, 2114437923, F, F, F, F, F, 267960544, 2049968954, F, F, F, F, 1073741832]

set_option maxRecDepth 100000 in
def t258 : Nd :=
  (.n 8 1 (.l 2114666012 291) (.n 8 1048576 (.l 2114666012 1048867) (.n 8 524288 (.l 2114141724 1573155) (.n 8
 4194304 (.l 2114665500 4194595) (.n 8 2097152 (.l 2114665500 6291747) (.n 8 16777216 (.l 2114665500 16777507)
 (.n 8 8388608 (.l 2114665500 25166115) (.n 13 4194304 .r (.n 13 2097152 (.l 2114650140 6307619) (.n 13
 16777216 .r (.n 13 8388608 .r (.n 24 64 (.l 33030220 2047344563) (.n 24 128 (.l 33030284 2047344435) (.n 24
 134217728 .r (.n 24 67108864 (.l 2113404940 34078707) .r)))))))))))))))

set_option maxRecDepth 100000 in
theorem c258 : chk [D24, D29, D30, D1, D259] D258 t258 = true := by decide +kernel

theorem g258 : Good D258 := fun a ha => chk_sound a [D24, D29, D30, D1, D259] (refs_cons g24 (refs_cons g29 (refs_cons g30 (refs_cons g1 (refs_cons g259 refs_nil))))) t258 D258 c258 (by decide) ha

def D280 : List ℕ := [517, F, F, F, F, F, F, F, 15850, 230751031, 2147481595, 235399701, 2147475451, 2046311907, F, F, F, F, F, F, F, F, F, F, 33030626, F, F, F, F, F, 2117075484]

set_option maxRecDepth 100000 in
def t280 : Nd :=
  (.n 8 8200 (.l 234935829 33434090) (.n 8 2048 (.l 234931733 1912486378) (.n 8 4096 (.l 234931733 1912486378)
 (.n 9 4096 (.l 234934805 1912483306) (.n 9 8192 (.l 234938901 1912475114) (.n 10 503366130 (.l 1612263949
 535217650) (.n 10 131072 (.l 2014917133 132564466) (.n 10 65536 (.l 2014851597 132630002) (.n 10 262144 (.l
 2014917133 132564466) (.n 10 1073741824 (.l 941175309 1206306290) (.n 10 536870912 (.l 135868941 1743177202)
 (.n 10 1 (.l 2117153308 1507) (.n 11 33554432 (.l 2014917133 132566514) (.n 11 131072 (.l 2014917133
 132566514) (.n 11 65536 (.l 2014851597 132632050) (.n 11 262144 (.l 2014917133 132566514) (.n 12 2044202466
 (.l 33620509 2113412578) (.n 12 2097152 (.l 2014913037 132570610) (.n 12 67108864 (.l 2014913037 132570610)
 (.n 12 33554432 (.l 2014913037 132570610) (.n 12 16 (.l 2014913037 132570610) (.n 12 49152 (.l 2014913037
 132570610) (.n 12 131072 (.l 2014913037 132570610) (.n 12 65536 (.l 2014847501 132636146) (.n 12 262144 (.l
 2014913037 132570610) (.n 12 1 (.l 2117149212 29367779) (.n 13 268435456 (.l 1746469389 401014258) (.n 13
 1073741824 (.l 941163021 1206320626) (.n 13 536870912 (.l 135856653 1743191538) (.n 13 134217728 (.l
 1612251661 535231986) .r))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c280 : chk [D205] D280 t280 = true := by decide +kernel

theorem g280 : Good D280 := fun a ha => chk_sound a [D205] (refs_cons g205 refs_nil) t280 D280 c280 (by decide) ha

def D281 : List ℕ := [13, F, F, 31571980, F, F, F, 100712688, 1867243, F, F, F, F, 2147483635, F, F, F, F, F, F, F, F, F, F, 267452384, F, F, F, F, F, 2114978312]

set_option maxRecDepth 100000 in
def t281 : Nd :=
  (.n 13 2113937378 (.l 6537245 2113945570) (.n 8 16384 (.l 538523661 535216626) (.n 13 2146320 (.l 135856141
 401014770) (.n 13 524288 (.l 165789709 369639410) (.n 13 131072 (.l 135905293 400703474) (.n 13 65536 (.l
 135806989 400769010) (.n 13 262144 (.l 135905293 400965618) (.n 30 8 (.l 2114175132 33046307) (.n 13 8388608
 .r (.n 13 16777216 .r (.n 13 4194304 .r (.n 24 32768 (.l 31571980 504774643) (.n 24 16384 (.l 31571980
 504774643) (.n 7 100663296 (.l 49175 2146975720) (.n 24 234881024 (.l 2147039758 442609) .r)))))))))))))))

set_option maxRecDepth 100000 in
theorem c281 : chk [D30, D28, D23, D146] D281 t281 = true := by decide +kernel

theorem g281 : Good D281 := fun a ha => chk_sound a [D30, D28, D23, D146] (refs_cons g30 (refs_cons g28 (refs_cons g23 (refs_cons g146 refs_nil)))) t281 D281 c281 (by decide) ha

def D257 : List ℕ := [67109645, 65066, F, 31457292, 2080375610, F, F, 100712688, 2147483131, 230751031, 2147481595, 235399701, 2147475451, 2080374259, F, F, F, F, 2114437923, F, F, F, F, F, 267436256, 2049968954, F, F, F, F, 1073742600]

set_option maxRecDepth 100000 in
def t257 : Nd :=
  (.n 13 65519632 (.n 0 8 (.l 135790605 2011693042) (.n 30 512 (.l 1573135 2145910512) (.n 30 256 (.l 1572879
 2145910768) .r))) (.n 24 32768 (.l 31571980 2082357235) (.n 24 16384 (.l 31473676 2082422771) (.n 7 100663296
 (.l 49175 2147434472) (.n 24 134217728 .r (.n 24 100663296 (.l 536412430 1611055345) (.n 0 67108864 (.l
 201375765 1912553450) (.n 1 49152 (.l 2014855053 100909106) (.n 0 256 (.l 134267157 134168298) (.n 30 256 (.l
 2113978772 33504811) (.n 8 32506083 (.l 2114010652 33030627) (.n 8 524288 (.l 2139176476 7864803) (.n 8
 67108864 (.l 941178381 132563442) (.n 8 268435456 (.l 672742925 400998898) (.n 8 134217728 (.l 538525197
 535216626) (.n 8 1073741824 (.l 941178381 1206305266) (.n 8 536870912 (.l 135872013 1743176178) (.n 8 33554432
 (.l 941178381 132563442) (.n 8 16 (.l 941178381 132563442) (.n 8 131072 (.l 941178381 132563442) (.n 8 262144
 (.l 941178381 132563442) (.n 8 65536 (.l 941112845 132628978) (.n 8 32768 (.l 941178381 132563442) (.n 8 16384
 (.l 941178381 132563442) (.n 0 512 .r .r)))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c257 : chk [D258, D1, D280, D281] D257 t257 = true := by decide +kernel

theorem g257 : Good D257 := fun a ha => chk_sound a [D258, D1, D280, D281] (refs_cons g258 (refs_cons g1 (refs_cons g280 (refs_cons g281 refs_nil)))) t257 D257 c257 (by decide) ha

def D256 : List ℕ := [67109645, 65066, F, 31457292, 2080375610, F, F, 100712688, 2147483131, 230751031, 2147481595, 268429845, 2147475451, 2080374259, F, F, F, F, 2114437923, F, 2115555312, F, F, F, 267436256, 2049968954, F, F, F, F, 1073742600]

set_option maxRecDepth 100000 in
def t256 : Nd :=
  (.n 11 65519632 (.n 30 768 (.l 1585167 2145898480) (.n 11 31457280 (.l 2114662428 31461155) .r)) (.n 11 524288
 (.n 30 768 (.l 32976911 2114506736) (.l 2114138140 1576739)) (.n 11 1048576 (.n 30 768 (.l 31928335
 2115555312) (.l 2114662428 1052451)) .r)))

set_option maxRecDepth 100000 in
theorem c256 : chk [D257] D256 t256 = true := by decide +kernel

theorem g256 : Good D256 := fun a ha => chk_sound a [D257] (refs_cons g257 refs_nil) t256 D256 c256 (by decide) ha

def D255 : List ℕ := [67109645, 65066, F, 31457292, 2080375610, F, F, 100712688, 2147483131, 268434231, 2147481595, 268429845, 2147475451, 2147483635, F, F, F, F, 2114437923, F, 2115552240, F, F, F, 267436256, 2049968954, F, F, F, F, 1073742600]

set_option maxRecDepth 100000 in
def t255 : Nd :=
  (.n 13 469770210 .r (.n 9 65519632 (.n 0 8 (.l 1572877 2145895410) (.n 30 768 (.l 1588239 2145895408) (.n 9
 4194304 .r (.n 9 2097152 (.l 2114665500 6292259) (.n 9 16777216 .r (.n 9 8388608 .r (.n 13 1 (.l 2114650140
 16163) (.n 13 1048576 (.l 2114650140 1064739) (.n 13 524288 (.l 2114125852 1589027) (.n 13 4194304 .r (.n 13
 2097152 .r (.n 13 16777216 .r (.n 13 8388608 .r (.n 8 1 (.l 2114666012 291) (.n 8 1048576 (.l 2114666012
 1048867) (.n 8 524288 (.l 2114141724 1573155) (.n 8 4194304 (.l 2114665500 4194595) (.n 8 2097152 (.l
 2114665500 6291747) (.n 8 16777216 (.l 2114665500 16777507) (.n 8 8388608 (.l 2114665500 25166115) (.n 24
 201326592 (.l 2113404940 34063347) (.n 24 64 (.l 33030220 2114438066) (.n 24 128 (.l 33030284 2114437938) (.n
 0 67108864 (.n 13 1610612736 (.l 202899469 1879064546) .r) (.n 1 32768 (.l 2014870413 130252850) (.n 1 16384
 (.l 2014854029 132366386) (.n 4 256 (.l 49556 33504811) (.n 18 256 (.l 508292 33046075) (.n 25 256 (.l
 33603988 33504811) (.n 1 8192 (.l 1573645 2116549874) (.n 1 4096 (.l 1573645 2116546802) (.n 1 1024 (.l
 1573645 2145910002) (.n 0 256 (.n 18 536870912 (.l 940044677 104336954) (.n 18 268435456 (.l 940044677
 104336954) (.n 18 134217728 (.l 134738181 1714949882) (.n 18 1073741824 (.l 2013786501 104336954) (.n 18
 33554432 (.l 34075013 2113408570) (.n 1 512 (.l 1573133 2116535026) (.n 18 512 (.l 522116 7866411) (.n 25 512
 (.l 33617556 33490987) (.n 24 32 (.l 33603861 2113867498) (.n 7 16 (.l 133822734 134611185) (.n 24 33554432 .r
 (.n 13 16 .r (.n 13 536870912 (.l 33144844 2113945379) (.n 13 1073741824 (.l 33144844 2113945379)
 .r)))))))))))))) (.n 8 268435456 .r (.n 8 1073741824 (.l 1040924189 1073742114) (.n 8 536870912 (.l 235617821
 1610613026) (.n 8 134217728 .r (.n 8 67108864 .r (.n 8 33554432 .r (.n 8 16 .r (.n 8 131072 .r (.n 8 262144 .r
 (.n 8 65536 .r (.n 8 32768 .r (.n 8 16384 (.l 135803405 369148402) (.n 8 8192 (.l 135798285 1980228082) (.n 8
 4096 (.l 135792141 1980232178) (.n 8 2048 (.l 135792141 1980234226) (.n 8 1024 (.l 135791117 1980235250) (.n 4
 512 (.l 62996 505350635) (.n 18 536870912 (.l 1612709381 503316986) (.n 18 1073741824 (.l 1612709381
 503316986) (.n 18 134217728 (.l 134741509 369623546) (.n 24 32 (.l 234946069 301531626) (.n 7 16 (.l
 2147086862 393457) (.n 9 393232 (.l 2147089420 394035) (.n 4 8 (.l 28 1981793251) (.n 4 1073741824 (.l
 1610628124 505398243) (.n 4 536870912 (.l 1610628124 505398243) (.n 24 33554432 .r (.n 13 1073741824 (.l
 33144844 2080390947) (.n 13 536870912 (.l 33144844 2080390947)
 .r)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.n 9 524288 (.n 30 768 (.l 32979983
 2114503664) (.l 2114141212 1573667)) (.n 9 1048576 (.n 30 768 (.l 31931407 2115552240) (.l 2114665500
 1049379)) .r))))

set_option maxRecDepth 100000 in
theorem c255 : chk [D212, D256, D24, D258, D29, D30, D259, D34, D260, D261, D131, D132, D275] D255 t255 = true := by decide +kernel

theorem g255 : Good D255 := fun a ha => chk_sound a [D212, D256, D24, D258, D29, D30, D259, D34, D260, D261, D131, D132, D275] (refs_cons g212 (refs_cons g256 (refs_cons g24 (refs_cons g258 (refs_cons g29 (refs_cons g30 (refs_cons g259 (refs_cons g34 (refs_cons g260 (refs_cons g261 (refs_cons g131 (refs_cons g132 (refs_cons g275 refs_nil))))))))))))) t255 D255 c255 (by decide) ha

def D283 : List ℕ := [773, 33553962, F, F, F, F, F, 101105905, 2147483131, F, F, 1711672562, F, F, F, F, F, F, F, F, F, F, F, F, 536867048, F, F, F, F, F, 2113945352]

set_option maxRecDepth 100000 in
def t283 : Nd :=
  (.n 24 32768 (.l 33128460 2114326515) (.n 24 16384 (.l 33046540 2114424819) (.n 1 2048 (.l 1573645 2145897714)
 (.n 1 1024 (.l 1573645 2145897714) (.n 1 32768 (.l 2014871437 100892722) (.n 1 16384 (.l 2014855053 132366386)
 (.n 0 256 (.l 50453 536818410) (.n 30 256 (.l 2113979796 33501739) (.n 7 100663296 (.l 49175 2147434216) (.n
 24 33554432 .r (.n 8 7340259 (.l 2114010652 33030627) .r)))))))))))

set_option maxRecDepth 100000 in
theorem c283 : chk [D35, D254] D283 t283 = true := by decide +kernel

theorem g283 : Good D283 := fun a ha => chk_sound a [D35, D254] (refs_cons g35 (refs_cons g254 refs_nil)) t283 D283 c283 (by decide) ha

def D282 : List ℕ := [67109645, 33553962, F, F, F, F, F, 101105905, 2147483131, F, F, 1610615842, F, F, F, F, F, F, F, F, F, F, F, F, 536867048, F, F, F, F, F, 2113945352]

set_option maxRecDepth 100000 in
def t282 : Nd :=
  (.n 0 8 (.l 1572877 2145898482) (.n 0 67108864 (.l 235614237 1610616610) .r))

set_option maxRecDepth 100000 in
theorem c282 : chk [D283] D282 t282 = true := by decide +kernel

theorem g282 : Good D282 := fun a ha => chk_sound a [D283] (refs_cons g283 refs_nil) t282 D282 c282 (by decide) ha

def D253 : List ℕ := [67109645, 65066, F, 31457292, 2080375610, F, F, 100712688, 2147483131, 268434231, 2147481595, 2147479543, 2147475451, 2147483635, F, F, F, F, 2114437923, F, 2115552240, F, F, F, 267436256, 2049968954, F, F, F, F, 1073742600]

set_option maxRecDepth 100000 in
def t253 : Nd :=
  (.n 11 469764066 (.n 0 8 (.l 41676829 2080378850) (.n 24 32768 (.l 33128460 2114326515) (.n 24 16384 (.l
 33046540 2114424819) (.n 7 100663296 (.l 49175 2147434472) (.n 24 134217728 .r (.n 24 67108864 (.l 2113471246
 33997041) (.n 24 33554432 (.l 536412430 1611055345) (.n 0 67108864 (.l 201572373 301469674) (.n 1 14344 (.l
 134268693 134166762) (.n 1 32768 .r (.n 1 16384 .r (.n 0 256 (.l 134267157 134168298) (.n 30 256 (.l
 2113991060 33099307) (.n 8 2114945266 (.l 32535053 2114945522) (.n 8 16384 (.l 1651213 2114241010) (.n 8
 1048576 .r (.n 8 2097152 .r (.n 8 8388608 .r (.n 8 4194304 .r (.n 8 16777216 (.l 941178381 132563442) (.n 8 1
 (.l 2114010652 33030627) (.n 8 2056 (.l 234944021 33491434) (.n 8 8192 (.l 234937877 33497578) (.n 8 4096 (.l
 234931733 33501674) (.n 11 1506 .r (.n 11 268435456 (.l 65139229 268439010) .r)))))))))))))))))))))))))) (.n
 11 1073741824 .r (.n 11 536870912 .r .r)))

set_option maxRecDepth 100000 in
theorem c253 : chk [D1, D130, D131, D254, D255, D282] D253 t253 = true := by decide +kernel

theorem g253 : Good D253 := fun a ha => chk_sound a [D1, D130, D131, D254, D255, D282] (refs_cons g1 (refs_cons g130 (refs_cons g131 (refs_cons g254 (refs_cons g255 (refs_cons g282 refs_nil)))))) t253 D253 c253 (by decide) ha

def D286 : List ℕ := [517, F, F, F, F, F, F, F, 2147483131, 2013327893, F, F, F, F, F, F, F, F, 2147468259, F, F, F, F, F, 33489378, F, F, F, F, F, 2114534940]

set_option maxRecDepth 100000 in
def t286 : Nd :=
  (.n 8 33030378 (.l 234944021 33491434) (.n 8 2048 (.l 234944021 33491434) (.n 8 8192 (.l 234935829 33499626)
 (.n 8 4096 (.l 234931733 33503722) (.n 8 1024 (.l 2013327893 134155754) (.n 8 268435456 .r .r))))))

set_option maxRecDepth 100000 in
theorem c286 : chk [D131, D222] D286 t286 = true := by decide +kernel

theorem g286 : Good D286 := fun a ha => chk_sound a [D131, D222] (refs_cons g131 (refs_cons g222 refs_nil)) t286 D286 c286 (by decide) ha

def D285 : List ℕ := [773, 33553962, F, F, F, F, F, 101105905, 2147483131, 2013266449, F, F, F, F, F, F, F, F, 2147468259, F, F, F, F, F, 268419296, F, F, F, F, F, 2114469640]

set_option maxRecDepth 100000 in
def t285 : Nd :=
  (.n 24 16384 (.l 33046540 2114421747) (.n 24 32768 (.l 33128460 2114323443) (.n 1 32768 (.l 2014871437
 100892722) (.n 1 16384 (.l 2014855053 132366386) (.n 0 256 (.l 49429 536821482) (.n 30 256 (.l 2113978772
 33504811) (.n 7 100663296 (.l 49175 2147434216) (.n 24 67108864 .r (.n 24 33554432 .r (.n 24 134217728 .r
 .r))))))))))

set_option maxRecDepth 100000 in
theorem c285 : chk [D35, D1, D286] D285 t285 = true := by decide +kernel

theorem g285 : Good D285 := fun a ha => chk_sound a [D35, D1, D286] (refs_cons g35 (refs_cons g1 (refs_cons g286 refs_nil))) t285 D285 c285 (by decide) ha

def D284 : List ℕ := [67109645, 33553962, F, F, F, F, F, 101105905, 2147483131, 1073742336, F, F, F, F, F, F, F, F, 2147468259, F, F, F, F, F, 268419296, F, F, F, F, F, 2114469640]

set_option maxRecDepth 100000 in
def t284 : Nd :=
  (.n 0 8 (.l 1572877 2145895410) (.n 0 67108864 (.l 1040923677 1073742626) .r))

set_option maxRecDepth 100000 in
theorem c284 : chk [D285] D284 t284 = true := by decide +kernel

theorem g284 : Good D284 := fun a ha => chk_sound a [D285] (refs_cons g285 refs_nil) t284 D284 c284 (by decide) ha

def D287 : List ℕ := [67109645, 33553962, F, F, F, F, F, 101105905, 2147483131, 536871424, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 268434666, F, F, F, F, F, 2114010888]

set_option maxRecDepth 100000 in
def t287 : Nd :=
  (.n 0 8 (.l 1572877 2145895410) (.n 0 67108864 (.l 235617309 1610613538) (.n 24 32768 (.l 33128460 2114323443)
 (.n 24 16384 (.l 33046540 2114421747) (.n 1 32768 (.l 2014871437 100892722) (.n 1 16384 (.l 2014855053
 132366386) (.n 0 256 (.l 49429 536821482) (.n 30 256 (.l 2113978772 33504811) (.n 24 134217728 .r (.n 8
 7340259 (.l 2114010652 33030627) .r))))))))))

set_option maxRecDepth 100000 in
theorem c287 : chk [D1, D240] D287 t287 = true := by decide +kernel

theorem g287 : Good D287 := fun a ha => chk_sound a [D1, D240] (refs_cons g1 (refs_cons g240 refs_nil)) t287 D287 c287 (by decide) ha

def D252 : List ℕ := [67109645, 3735082, F, 31457288, 2080375610, F, F, 100712688, 2147483131, 2147482615, 2147481595, 2147479543, 2147475451, 2147483635, F, F, F, F, 2114437923, F, 2115027088, F, F, F, 267436256, 2049968954, F, F, F, F, 1074791176]

set_option maxRecDepth 100000 in
def t252 : Nd :=
  (.n 30 1048576 (.l 2115027092 31473451) (.n 1 1048576 (.l 2116288412 1572899) (.n 1 524288 (.l 2116288412
 1572899) (.n 1 2097152 (.l 2114191260 7864355) (.n 9 469762530 (.n 0 8 (.l 41679901 2080375778) (.n 24 32768
 (.l 33128460 2114323443) (.n 24 16384 (.l 33046540 2114421747) (.n 7 100663296 (.l 49175 2147434472) (.n 24
 134217728 .r (.n 24 67108864 (.l 2113471246 33997041) (.n 24 33554432 (.l 536412430 1611055345) (.n 0 67108864
 (.l 201572373 301466602) (.n 1 8192 .r (.n 1 4096 .r (.n 1 32768 .r (.n 1 16384 .r (.n 0 256 (.l 49429
 2147434218) (.n 30 256 (.l 2113991060 33099307) (.n 8 2146961642 (.l 62997 2147420650) (.n 8 1 .r (.n 8 32784
 .r (.n 9 201326592 .r (.n 9 268435456 .r (.n 30 8 (.l 2114056220 994) (.n 9 64 (.l 33504527 2113979120) (.n 9
 128 (.l 33504527 2113979120) .r)))))))))))))))))))))) (.n 9 1073741824 .r (.n 9 536870912 .r .r)))))))

set_option maxRecDepth 100000 in
theorem c252 : chk [D1, D130, D178, D121, D132, D253, D241, D284, D287] D252 t252 = true := by decide +kernel

theorem g252 : Good D252 := fun a ha => chk_sound a [D1, D130, D178, D121, D132, D253, D241, D284, D287] (refs_cons g1 (refs_cons g130 (refs_cons g178 (refs_cons g121 (refs_cons g132 (refs_cons g253 (refs_cons g241 (refs_cons g284 (refs_cons g287 refs_nil))))))))) t252 D252 c252 (by decide) ha

def D251 : List ℕ := [525, 3800618, F, 236981770, 2080375610, F, F, 100696304, 2147483131, 2147482615, 2147481595, 2147479543, 2147475451, 2147483635, 2114483734, F, F, F, 2147468067, 266981355, 2144370736, 27299627, 2135998512, 10534891, 267436256, 2050493242, F, F, F, F, 1075314688]

set_option maxRecDepth 100000 in
def t251 : Nd :=
  (.n 1 65536 (.l 2014870157 126025778) (.n 18 524288 .r (.n 18 1048576 .r (.n 18 2097152 .r (.n 3 2097152 (.n
 25 524288 (.l 34140308 1106251563) (.n 30 524288 (.l 2114515092 32509739) (.n 7 32768 (.l 2114483734 7440617)
 (.n 20 48 (.l 31981327 2115502320) (.n 18 4194305 .r (.n 21 32 (.l 2144399508 2097963) (.n 18 16777216 .r (.n
 18 8388608 .r (.n 23 32768 (.l 1895428110 252051697) (.n 20 32768 .r (.n 20 8388608 (.l 2123952276 23138091)
 (.n 20 16777216 (.l 2132340884 6360875) (.n 21 16777216 (.l 2127609876 18890731) (.n 21 32768 (.l 1882847246
 264634609) (.n 22 48 (.l 27787023 2119696624) (.l 2135998484 10502123)))))))))))))))) .r)))))

set_option maxRecDepth 100000 in
theorem c251 : chk [D117, D111, D119, D2, D252, D44] D251 t251 = true := by decide +kernel

theorem g251 : Good D251 := fun a ha => chk_sound a [D117, D111, D119, D2, D252, D44] (refs_cons g117 (refs_cons g111 (refs_cons g119 (refs_cons g2 (refs_cons g252 (refs_cons g44 refs_nil)))))) t251 D251 c251 (by decide) ha

def D289 : List ℕ := [98333, F, F, 31571980, F, F, F, F, F, F, F, F, F, 270024674, F, F, F, F, F, F, F, F, F, F, 536412130, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t289 : Nd :=
  (.n 24 32768 (.l 31571980 270024675) (.n 24 16384 (.l 31571980 270024675) (.l 98333 536362978)))

set_option maxRecDepth 100000 in
theorem c289 : chk [] D289 t289 = true := by decide +kernel

theorem g289 : Good D289 := fun a ha => chk_sound a [] refs_nil t289 D289 c289 (by decide) ha

def D288 : List ℕ := [65541, F, F, 31571980, F, F, F, 100909296, F, F, F, F, F, 2046820321, F, F, F, F, 67617762, F, F, F, F, F, 31506432, 2050506558, F, F, F, F, 1110967068]

set_option maxRecDepth 100000 in
def t288 : Nd :=
  (.n 7 100663312 (.l 33550348 234881265) (.n 25 32 (.l 68681743 65519856) (.n 13 2013265920 (.l 770069
 2013282274) (.n 13 262144 (.l 33144844 409587) (.n 18 512 (.l 503316510 33554401) (.n 18 256 (.l 100663326
 2046820321) (.n 13 31506432 (.l 135856141 132317170) (.n 13 524288 .r (.n 13 1048577 (.l 31571980 1064931)
 .r)))))))))

set_option maxRecDepth 100000 in
theorem c288 : chk [D289, D19] D288 t288 = true := by decide +kernel

theorem g288 : Good D288 := fun a ha => chk_sound a [D289, D19] (refs_cons g289 (refs_cons g19 refs_nil)) t288 D288 c288 (by decide) ha

def D295 : List ℕ := [F, F, F, 503332398, F, F, F, 234930416, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2147009256, F, F, F, F, F, 2117599232]

set_option maxRecDepth 100000 in
def t295 : Nd :=
  (.n 3 32 (.l 2117652500 69610) .r)

set_option maxRecDepth 100000 in
theorem c295 : chk [D44] D295 t295 = true := by decide +kernel

theorem g295 : Good D295 := fun a ha => chk_sound a [D44] (refs_cons g44 refs_nil) t295 D295 c295 (by decide) ha

def D294 : List ℕ := [F, F, F, 503332398, F, F, F, 234930416, 8331755, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2147009256, F, F, F, F, F, 2117599744]

set_option maxRecDepth 100000 in
def t294 : Nd :=
  (.n 30 512 (.l 2113986068 8331755) .r)

set_option maxRecDepth 100000 in
theorem c294 : chk [D295] D294 t294 = true := by decide +kernel

theorem g294 : Good D294 := fun a ha => chk_sound a [D295] (refs_cons g295 refs_nil) t294 D294 c294 (by decide) ha

def D293 : List ℕ := [F, F, F, 503332398, F, F, F, 234930416, 7864803, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2147009256, F, F, F, F, F, 2117599752]

set_option maxRecDepth 100000 in
def t293 : Nd :=
  (.n 30 8 (.l 2114009628 7864803) .r)

set_option maxRecDepth 100000 in
theorem c293 : chk [D294] D293 t293 = true := by decide +kernel

theorem g293 : Good D293 := fun a ha => chk_sound a [D294] (refs_cons g294 refs_nil) t293 D293 c293 (by decide) ha

def D292 : List ℕ := [F, F, F, 503332590, F, F, F, 234930416, 3670306, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2147009256, F, F, F, F, F, 2117599752]

set_option maxRecDepth 100000 in
def t292 : Nd :=
  (.n 3 64 (.l 80460 507036082) (.n 3 128 (.l 80524 507035954) .r))

set_option maxRecDepth 100000 in
theorem c292 : chk [D293] D292 t292 = true := by decide +kernel

theorem g292 : Good D292 := fun a ha => chk_sound a [D293] (refs_cons g293 refs_nil) t292 D292 c292 (by decide) ha

def D296 : List ℕ := [277, 2147434218, F, 503317226, F, F, F, 2147021560, F, F, F, F, F, 2147483635, F, F, F, F, 2147483363, F, F, F, F, F, 2147483362, F, F, F, F, F, 2146972408]

set_option maxRecDepth 100000 in
def t296 : Nd :=
  (.n 18 1 .r (.n 1 520 (.l 1612446997 503317226) .r))

set_option maxRecDepth 100000 in
theorem c296 : chk [D84, D135] D296 t296 = true := by decide +kernel

theorem g296 : Good D296 := fun a ha => chk_sound a [D84, D135] (refs_cons g84 (refs_cons g135 refs_nil)) t296 D296 c296 (by decide) ha

def D297 : List ℕ := [F, F, F, 503332398, F, F, F, 234930416, 7880171, F, F, F, F, 7880163, F, F, F, F, F, F, F, F, F, F, 2147009256, F, F, F, F, F, 2113929728]

set_option maxRecDepth 100000 in
def t297 : Nd :=
  (.n 8 8 .r (.l 2114175516 7880163))

set_option maxRecDepth 100000 in
theorem c297 : chk [D294] D297 t297 = true := by decide +kernel

theorem g297 : Good D297 := fun a ha => chk_sound a [D294] (refs_cons g294 refs_nil) t297 D297 c297 (by decide) ha

def D298 : List ℕ := [1572877, F, F, F, F, F, F, F, 1850859, F, F, F, F, 1105214947, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2115748380]

set_option maxRecDepth 100000 in
def t298 : Nd :=
  (.n 13 1073741824 (.l 7979149 1073757986) (.n 30 524288 .r .r))

set_option maxRecDepth 100000 in
theorem c298 : chk [D66, D65] D298 t298 = true := by decide +kernel

theorem g298 : Good D298 := fun a ha => chk_sound a [D66, D65] (refs_cons g66 (refs_cons g65 refs_nil)) t298 D298 c298 (by decide) ha

def D299 : List ℕ := [13, F, F, F, F, F, F, 264290544, F, F, F, F, F, 1073741810, F, F, F, F, 2114421283, F, F, F, F, F, 536870882, F, F, F, F, F, 2146972408]

set_option maxRecDepth 100000 in
def t299 : Nd :=
  (.n 13 1040187392 (.l 7979149 2113945378) .r)

set_option maxRecDepth 100000 in
theorem c299 : chk [D232] D299 t299 = true := by decide +kernel

theorem g299 : Good D299 := fun a ha => chk_sound a [D232] (refs_cons g232 refs_nil) t299 D299 c299 (by decide) ha

def D291 : List ℕ := [67109645, 268435002, F, 234881258, 1610612752, F, F, 100712688, 2147483131, F, F, F, F, 2147483635, F, F, F, F, 2114421539, F, F, F, F, F, 267960544, F, F, F, F, F, 1612186376]

set_option maxRecDepth 100000 in
def t291 : Nd :=
  (.n 1 33554432 (.l 1614544796 37748771) (.n 1 67108864 (.l 1614544796 71303203) (.n 1 134217728 (.l 1614544796
 138412067) (.n 1 2097168 (.l 236581773 1612972082) (.n 1 131072 (.l 209321869 1610743858) (.n 1 65536 (.l
 209223565 1610809394) (.n 1 262144 (.l 209321869 1610874930) (.n 1 32768 (.l 209289101 1610645554) (.n 1 16384
 (.l 202914701 1613217842) (.n 18 256 (.l 508292 1912094251) (.n 30 256 (.l 2113978772 33504811) (.n 30 1048576
 (.l 1614004244 532680683) (.n 30 524288 (.l 1879830548 242225131) (.n 8 100663522 (.l 1614544412 503316962)
 (.n 8 268435456 (.l 1614544540 402653474) (.n 8 134217728 (.l 1614544540 402653474) (.n 8 1 (.l 2116288156
 1573155) (.n 8 4194304 (.l 2114191004 7864611) (.n 8 16777216 (.l 2116288156 18350371) (.n 8 8388608 (.l
 2116288156 26738979) (.n 8 2097152 .r (.n 8 1048576 .r (.n 8 524288 .r (.n 0 256 .r (.n 3 134217728 .r (.n 0
 67108864 .r (.n 8 1611005968 (.l 135872013 1743176178) (.n 8 65536 (.l 1746419213 132628978) (.n 8 32768 .r
 (.n 8 16384 .r (.n 0 512 (.n 8 14344 (.l 2014889493 101071338) (.n 13 100720114 (.l 2014904845 132578802) (.n
 3 64 (.l 16460 2147434419) (.n 3 128 (.l 16524 2147434291) (.n 13 31457280 (.l 2014904845 132578802) (.n 13
 131072 .r (.n 13 65536 (.l 2014839309 132644338) (.n 13 262144 .r (.n 13 268435456 .r (.n 13 134217728 .r (.n
 13 1073741824 (.l 941163021 1206320626) (.n 13 536870912 (.l 135856653 1743191538) (.n 30 8 (.l 2114043932
 33046499) (.n 13 1048577 .r (.n 13 524288 .r .r))))))))))))))) (.n 13 7970 .r (.n 13 67108864 .r (.n 13
 268435456 .r (.n 13 134217728 .r (.n 13 1073741824 .r (.n 13 33554432 .r (.n 13 192 .r (.n 3 64 (.l 76
 671088563) (.n 3 128 (.l 140 671088435) (.n 13 536870912 .r (.n 13 16 .r (.n 13 31457280 .r (.n 13 131072 .r
 (.n 13 65536 .r (.n 13 262144 .r (.n 13 32768 .r (.n 13 16384 .r (.n 30 8 (.l 2116272156 30949347)
 .r)))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c291 : chk [D292, D296, D44, D70, D121, D151, D129, D134, D297, D24, D212, D298, D194, D299, D232] D291 t291 = true := by decide +kernel

theorem g291 : Good D291 := fun a ha => chk_sound a [D292, D296, D44, D70, D121, D151, D129, D134, D297, D24, D212, D298, D194, D299, D232] (refs_cons g292 (refs_cons g296 (refs_cons g44 (refs_cons g70 (refs_cons g121 (refs_cons g151 (refs_cons g129 (refs_cons g134 (refs_cons g297 (refs_cons g24 (refs_cons g212 (refs_cons g298 (refs_cons g194 (refs_cons g299 (refs_cons g232 refs_nil))))))))))))))) t291 D291 c291 (by decide) ha

def D300 : List ℕ := [34325021, F, F, 503332590, F, F, F, 234930416, 6045162, F, 1104152547, F, F, F, F, F, F, F, F, F, F, F, F, F, 2147009256, F, F, F, F, F, 2115502600]

set_option maxRecDepth 100000 in
def t300 : Nd :=
  (.n 8 524288 .r (.n 3 224 (.n 30 524288 (.l 2114517012 32506859) (.n 30 1048576 (.l 2117660692 4074) (.n 8
 1048576 (.l 2114534940 7340515) (.n 0 512 (.n 8 8 (.l 942208533 101059050) (.n 8 2048 (.l 783893 1879312874)
 (.n 8 8192 (.l 777749 1879319018) (.n 8 4096 (.l 771605 1879323114) (.n 10 1073741824 (.l 941175309
 1204209138) (.n 30 8 (.l 2116677660 30410723) .r)))))) (.n 10 1073742818 (.l 34324509 1073743842) (.n 30 8 (.l
 2114699292 32507875) .r)))))) .r))

set_option maxRecDepth 100000 in
theorem c300 : chk [D292, D250, D247, D44] D300 t300 = true := by decide +kernel

theorem g300 : Good D300 := fun a ha => chk_sound a [D292, D250, D247, D44] (refs_cons g292 (refs_cons g250 (refs_cons g247 (refs_cons g44 refs_nil)))) t300 D300 c300 (by decide) ha

def D302 : List ℕ := [524317, F, F, F, F, F, F, 264290544, F, F, 536332258, F, F, F, F, F, F, F, 2114421283, F, F, F, F, F, 536332258, F, F, F, F, F, 2146972408]

set_option maxRecDepth 100000 in
def t302 : Nd :=
  (.n 18 503317026 (.l 524317 536332258) .r)

set_option maxRecDepth 100000 in
theorem c302 : chk [D80] D302 t302 = true := by decide +kernel

theorem g302 : Good D302 := fun a ha => chk_sound a [D80] (refs_cons g80 refs_nil) t302 D302 c302 (by decide) ha

def D304 : List ℕ := [33813013, F, F, F, F, F, F, 2147012344, 2113670634, 33554945, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2147011304, F, F, F, F, F, 2146963176]

set_option maxRecDepth 100000 in
def t304 : Nd :=
  (.n 24 201326816 (.l 33813013 2113670634) .r)

set_option maxRecDepth 100000 in
theorem c304 : chk [D239] D304 t304 = true := by decide +kernel

theorem g304 : Good D304 := fun a ha => chk_sound a [D239] (refs_cons g239 refs_nil) t304 D304 c304 (by decide) ha

def D306 : List ℕ := [939524613, F, F, F, F, F, F, 101105905, 134217194, 939573781, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2146959912, F, F, F, F, F, 2146960104]

set_option maxRecDepth 100000 in
def t306 : Nd :=
  (.n 7 100663296 .r (.n 24 32 .r .r))

set_option maxRecDepth 100000 in
theorem c306 : chk [D45, D241, D35] D306 t306 = true := by decide +kernel

theorem g306 : Good D306 := fun a ha => chk_sound a [D45, D241, D35] (refs_cons g45 (refs_cons g241 (refs_cons g35 refs_nil))) t306 D306 c306 (by decide) ha

def D305 : List ℕ := [939524613, F, F, F, F, F, F, 101105905, 134217194, 268435969, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2147009256, F, F, F, F, F, 2146960104]

set_option maxRecDepth 100000 in
def t305 : Nd :=
  (.n 24 64 .r (.n 24 128 .r (.n 24 32768 (.l 33160332 268436259) (.n 24 16384 (.l 33160332 268436259) .r))))

set_option maxRecDepth 100000 in
theorem c305 : chk [D241, D306] D305 t305 = true := by decide +kernel

theorem g305 : Good D305 := fun a ha => chk_sound a [D241, D306] (refs_cons g241 (refs_cons g306 refs_nil)) t305 D305 c305 (by decide) ha

def D307 : List ℕ := [939524613, F, F, F, F, F, F, 101105905, 134217194, 134218241, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2147009256, F, F, F, F, F, 2146960104]

set_option maxRecDepth 100000 in
def t307 : Nd :=
  (.n 24 49152 (.l 33160332 134218531) (.n 24 64 .r (.n 24 128 .r .r)))

set_option maxRecDepth 100000 in
theorem c307 : chk [D241, D306] D307 t307 = true := by decide +kernel

theorem g307 : Good D307 := fun a ha => chk_sound a [D241, D306] (refs_cons g241 (refs_cons g306 refs_nil)) t307 D307 c307 (by decide) ha

def D308 : List ℕ := [508565, F, F, F, F, F, F, F, 2146975018, 393745, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2147024362, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t308 : Nd :=
  (.n 24 64 (.l 33144908 394163) (.n 24 128 (.l 33144972 394035) (.n 24 32768 (.l 33144844 394227) .r)))

set_option maxRecDepth 100000 in
theorem c308 : chk [D242] D308 t308 = true := by decide +kernel

theorem g308 : Good D308 := fun a ha => chk_sound a [D242] (refs_cons g242 refs_nil) t308 D308 c308 (by decide) ha

def D310 : List ℕ := [234930709, F, F, F, F, F, F, 101105905, 1106853354, 234930709, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 1341653224, F, F, F, F, F, 2146960104]

set_option maxRecDepth 100000 in
def t310 : Nd :=
  (.n 24 134217728 .r (.n 7 100663296 .r (.n 24 67108864 .r (.n 24 33554432 .r (.l 234930709 1106853354)))))

set_option maxRecDepth 100000 in
theorem c310 : chk [D1, D45, D35] D310 t310 = true := by decide +kernel

theorem g310 : Good D310 := fun a ha => chk_sound a [D1, D45, D35] (refs_cons g1 (refs_cons g45 (refs_cons g35 refs_nil))) t310 D310 c310 (by decide) ha

def D309 : List ℕ := [234930709, F, F, F, F, F, F, 101105905, 1106853354, 67109377, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 1341702376, F, F, F, F, F, 2146960104]

set_option maxRecDepth 100000 in
def t309 : Nd :=
  (.n 24 32768 (.l 33144972 67109667) (.n 24 16384 (.l 33144972 67109667) .r))

set_option maxRecDepth 100000 in
theorem c309 : chk [D310] D309 t309 = true := by decide +kernel

theorem g309 : Good D309 := fun a ha => chk_sound a [D310] (refs_cons g310 refs_nil) t309 D309 c309 (by decide) ha

def D303 : List ℕ := [517, F, F, 503316522, F, F, F, 100712688, 1588522, 1041234453, 372770274, F, F, F, F, F, F, F, 2114437667, F, F, F, F, F, 267960544, F, F, F, F, F, 2117599744]

set_option maxRecDepth 100000 in
def t303 : Nd :=
  (.n 8 8 .r (.n 8 8192 .r (.n 8 4096 (.l 3720725 503394794) (.n 8 2048 (.l 3733013 503384554) (.n 18 503316514
 (.l 12829 536856034) (.n 9 537393156 (.l 1745353221 372770290) (.n 9 33554432 .r (.n 9 268435456 .r (.n 9
 134217728 .r (.n 8 1572864 .r (.n 9 16 .r (.n 9 524288 (.l 586261 503320042) .r))))))))))))

set_option maxRecDepth 100000 in
theorem c303 : chk [D294, D304, D305, D307, D131, D308, D309] D303 t303 = true := by decide +kernel

theorem g303 : Good D303 := fun a ha => chk_sound a [D294, D304, D305, D307, D131, D308, D309] (refs_cons g294 (refs_cons g304 (refs_cons g305 (refs_cons g307 (refs_cons g131 (refs_cons g308 (refs_cons g309 refs_nil))))))) t303 D303 c303 (by decide) ha

def D301 : List ℕ := [525, F, F, 503316714, F, F, F, 100712688, 1588522, 1041234453, 1049890, F, F, F, F, F, F, F, 2114421283, F, F, F, F, F, 267436256, F, F, F, F, F, 2117599752]

set_option maxRecDepth 100000 in
def t301 : Nd :=
  (.n 3 64 (.l 114764 418908083) (.n 3 128 (.l 114828 418907955) (.n 30 8 (.l 2116286620 1574691) (.n 0 8 .r
 .r))))

set_option maxRecDepth 100000 in
theorem c301 : chk [D302, D303] D301 t301 = true := by decide +kernel

theorem g301 : Good D301 := fun a ha => chk_sound a [D302, D303] (refs_cons g302 (refs_cons g303 refs_nil)) t301 D301 c301 (by decide) ha

def D311 : List ℕ := [525, F, F, 503316714, F, F, F, 100712688, 1588522, 1041234453, 3147042, F, F, F, F, F, F, F, 2114421283, F, F, F, F, F, 267436256, F, F, F, F, F, 2117599752]

set_option maxRecDepth 100000 in
def t311 : Nd :=
  (.n 0 8 .r (.n 3 64 (.l 114764 418908083) (.n 3 128 (.l 114828 418907955) (.n 30 524296 (.l 2114568220
 7342051) .r))))

set_option maxRecDepth 100000 in
theorem c311 : chk [D302, D303] D311 t311 = true := by decide +kernel

theorem g311 : Good D311 := fun a ha => chk_sound a [D302, D303] (refs_cons g302 (refs_cons g303 refs_nil)) t311 D311 c311 (by decide) ha

def D313 : List ℕ := [524317, F, F, F, F, F, F, 264290544, F, F, F, 536334306, F, F, F, F, F, F, 2114421283, F, F, F, F, F, 536334306, F, F, F, F, F, 2146972408]

set_option maxRecDepth 100000 in
def t313 : Nd :=
  (.n 18 503317026 (.l 524317 536334306) .r)

set_option maxRecDepth 100000 in
theorem c313 : chk [D80] D313 t313 = true := by decide +kernel

theorem g313 : Good D313 := fun a ha => chk_sound a [D80] (refs_cons g80 refs_nil) t313 D313 c313 (by decide) ha

def D314 : List ℕ := [533, F, F, 503328810, F, F, F, 234930416, 536870378, F, F, 7835104, F, F, F, F, F, F, 2114422307, F, F, F, F, F, 536396000, F, F, F, F, F, 2117599744]

set_option maxRecDepth 100000 in
def t314 : Nd :=
  (.n 8 8 .r (.n 8 8192 .r (.n 8 4096 (.l 3720725 503394794) .r)))

set_option maxRecDepth 100000 in
theorem c314 : chk [D294, D201] D314 t314 = true := by decide +kernel

theorem g314 : Good D314 := fun a ha => chk_sound a [D294, D201] (refs_cons g294 (refs_cons g201 refs_nil)) t314 D314 c314 (by decide) ha

def D312 : List ℕ := [541, F, F, 503329002, F, F, F, 234930416, 536870378, F, F, 1051936, F, F, F, F, F, F, 2114421283, F, F, F, F, F, 535871712, F, F, F, F, F, 2117599752]

set_option maxRecDepth 100000 in
def t312 : Nd :=
  (.n 3 64 (.l 114764 418910131) (.n 3 128 (.l 114828 418910003) (.n 30 8 (.l 2116284572 1576739) (.n 0 8 .r
 .r))))

set_option maxRecDepth 100000 in
theorem c312 : chk [D313, D314] D312 t312 = true := by decide +kernel

theorem g312 : Good D312 := fun a ha => chk_sound a [D313, D314] (refs_cons g313 (refs_cons g314 refs_nil)) t312 D312 c312 (by decide) ha

def D315 : List ℕ := [541, F, F, 503329002, F, F, F, 234930416, 536870378, F, F, 7343392, F, F, F, F, F, F, 2114421283, F, F, F, F, F, 535871712, F, F, F, F, F, 2117599752]

set_option maxRecDepth 100000 in
def t315 : Nd :=
  (.n 0 8 .r (.n 3 64 (.l 76 1073729459) (.n 3 128 (.l 140 1073729331) (.n 30 524296 (.l 2114453532 7344099)
 .r))))

set_option maxRecDepth 100000 in
theorem c315 : chk [D313, D314] D315 t315 = true := by decide +kernel

theorem g315 : Good D315 := fun a ha => chk_sound a [D313, D314] (refs_cons g313 (refs_cons g314 refs_nil)) t315 D315 c315 (by decide) ha

def D318 : List ℕ := [941163021, F, F, F, F, F, F, F, 4201954, F, F, F, 130997746, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2114044444]

set_option maxRecDepth 100000 in
def t318 : Nd :=
  (.n 12 524288 (.l 2114044444 7871971) (.l 941163021 130473458))

set_option maxRecDepth 100000 in
theorem c318 : chk [] D318 t318 = true := by decide +kernel

theorem g318 : Good D318 := fun a ha => chk_sound a [] refs_nil t318 D318 c318 (by decide) ha

def D317 : List ℕ := [1573389, F, F, F, F, F, F, F, 4201954, F, F, F, 1070587378, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2114044444]

set_option maxRecDepth 100000 in
def t317 : Nd :=
  (.n 12 1040646144 (.l 1589773 2143788530) .r)

set_option maxRecDepth 100000 in
theorem c317 : chk [D318] D317 t317 = true := by decide +kernel

theorem g317 : Good D317 := fun a ha => chk_sound a [D318] (refs_cons g318 refs_nil) t317 D317 c317 (by decide) ha

def D320 : List ℕ := [1075315213, F, F, 503332398, F, F, F, 234930416, 8332779, F, F, F, 535289330, F, F, F, F, F, F, F, F, F, F, F, 2147009256, F, F, F, F, F, 2117599744]

set_option maxRecDepth 100000 in
def t320 : Nd :=
  (.n 8 1024 (.l 1075315213 535289330) .r)

set_option maxRecDepth 100000 in
theorem c320 : chk [D294] D320 t320 = true := by decide +kernel

theorem g320 : Good D320 := fun a ha => chk_sound a [D294] (refs_cons g294 refs_nil) t320 D320 c320 (by decide) ha

def D319 : List ℕ := [1573389, F, F, 503332398, F, F, F, 234930416, 8338923, F, F, F, 2101730, F, F, F, F, F, F, F, F, F, F, F, 2147009256, F, F, F, F, F, 2117599752]

set_option maxRecDepth 100000 in
def t319 : Nd :=
  (.n 30 524296 (.l 2114453532 7348195) (.n 8 4096 (.l 5883405 102765042) (.n 8 2048 (.l 5891597 102767090)
 .r)))

set_option maxRecDepth 100000 in
theorem c319 : chk [D320] D319 t319 = true := by decide +kernel

theorem g319 : Good D319 := fun a ha => chk_sound a [D320] (refs_cons g320 refs_nil) t319 D319 c319 (by decide) ha

def D322 : List ℕ := [F, F, F, F, F, F, F, 2143739888, 32513507, F, F, F, 32514019, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2113978896]

set_option maxRecDepth 100000 in
def t322 : Nd :=
  (.n 12 29360640 (.l 1638415 2143739888) (.l 2114568732 32513507))

set_option maxRecDepth 100000 in
theorem c322 : chk [] D322 t322 = true := by decide +kernel

theorem g322 : Good D322 := fun a ha => chk_sound a [] refs_nil t322 D322 c322 (by decide) ha

def D321 : List ℕ := [115229, F, F, 503332398, F, F, F, 234930416, 7650, F, F, F, 1103109923, F, F, F, F, F, F, F, F, F, F, F, 2147009256, F, F, F, F, F, 2115551768]

set_option maxRecDepth 100000 in
def t321 : Nd :=
  (.n 12 1073741824 (.l 115229 1476402658) (.n 30 524296 (.l 2114658332 29368099) (.n 30 1048576 .r .r)))

set_option maxRecDepth 100000 in
theorem c321 : chk [D295, D322] D321 t321 = true := by decide +kernel

theorem g321 : Good D321 := fun a ha => chk_sound a [D295, D322] (refs_cons g295 (refs_cons g322 refs_nil)) t321 D321 c321 (by decide) ha

def D323 : List ℕ := [F, F, F, 503332398, F, F, F, 234930416, 8338923, F, F, F, 30416867, F, F, F, F, F, F, F, F, F, F, F, 2147009256, F, F, F, F, F, 2113929736]

set_option maxRecDepth 100000 in
def t323 : Nd :=
  (.n 30 8 (.l 2116272156 30941155) (.n 8 4096 .r (.n 8 2048 .r (.n 8 1024 .r .r))))

set_option maxRecDepth 100000 in
theorem c323 : chk [D322, D294] D323 t323 = true := by decide +kernel

theorem g323 : Good D323 := fun a ha => chk_sound a [D322, D294] (refs_cons g322 (refs_cons g294 refs_nil)) t323 D323 c323 (by decide) ha

def D324 : List ℕ := [524317, F, F, F, F, F, F, 264290544, F, F, F, F, 536338402, F, F, F, F, F, 2114421283, F, F, F, F, F, 536338402, F, F, F, F, F, 2146972408]

set_option maxRecDepth 100000 in
def t324 : Nd :=
  (.n 18 503317026 (.l 524317 536338402) .r)

set_option maxRecDepth 100000 in
theorem c324 : chk [D80] D324 t324 = true := by decide +kernel

theorem g324 : Good D324 := fun a ha => chk_sound a [D80] (refs_cons g80 refs_nil) t324 D324 c324 (by decide) ha

def D327 : List ℕ := [F, F, F, 503332398, F, F, F, 234930416, 8335851, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2147009256, F, F, F, F, F, 2117599744]

set_option maxRecDepth 100000 in
def t327 : Nd :=
  (.n 30 512 (.l 2113979924 8335851) .r)

set_option maxRecDepth 100000 in
theorem c327 : chk [D295] D327 t327 = true := by decide +kernel

theorem g327 : Good D327 := fun a ha => chk_sound a [D295] (refs_cons g295 refs_nil) t327 D327 c327 (by decide) ha

def D328 : List ℕ := [F, F, F, F, F, F, F, F, 32521707, F, F, 32509411, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2113929748]

set_option maxRecDepth 100000 in
def t328 : Nd :=
  (.n 8 14344 (.l 2113979924 33110507) (.l 2114454044 32509411))

set_option maxRecDepth 100000 in
theorem c328 : chk [] D328 t328 = true := by decide +kernel

theorem g328 : Good D328 := fun a ha => chk_sound a [] refs_nil t328 D328 c328 (by decide) ha

def D326 : List ℕ := [517, F, F, 503332398, F, F, F, 234930416, 4210154, 802, 2147481595, 2147479543, 2147475451, 2147483635, F, F, F, F, 2114422307, F, F, F, F, F, 33030368, F, F, F, F, F, 2113929736]

set_option maxRecDepth 100000 in
def t326 : Nd :=
  (.n 30 8 (.l 2116665372 994) (.n 8 8 .r (.n 8 2048 (.l 2113992212 8260075) (.n 8 8192 .r (.n 8 4096 .r (.n 10
 2113929506 (.l 1651213 2143733234) (.n 10 8388816 (.l 25114895 2122368752) (.n 10 131072 (.l 33372431
 2114111216) (.n 10 65536 (.l 33306895 2114176752) (.n 10 262144 (.l 33110287 2114373360) (.n 10 32768 (.l
 33503503 2113980144) (.n 10 16384 (.l 33503503 2113980144) (.n 10 1 .r (.n 11 2122369008 (.l 25112591
 2122371056) (.n 11 2097152 .r (.n 11 16777216 .r (.n 11 4194304 .r (.n 11 131072 .r (.n 11 262144 .r (.n 11
 65536 .r (.n 11 2 .r (.n 11 524288 (.l 2114007580 7867875) (.n 11 1048576 .r (.n 12 2122354162 (.l 1647117
 2143739378) (.n 12 16384 .r (.n 12 2097152 .r (.n 12 16777216 .r (.n 12 4194304 .r (.n 12 131072 .r (.n 12
 262144 .r (.n 12 65536 .r (.n 12 524288 .r (.n 12 1048576 .r (.n 12 1 .r (.n 13 2122375152 (.l 25100303
 2122383344) (.n 13 24641538 .r .r))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c326 : chk [D294, D327, D247, D328, D254, D201, D318, D320, D317, D322, D205, D204] D326 t326 = true := by decide +kernel

theorem g326 : Good D326 := fun a ha => chk_sound a [D294, D327, D247, D328, D254, D201, D318, D320, D317, D322, D205, D204] (refs_cons g294 (refs_cons g327 (refs_cons g247 (refs_cons g328 (refs_cons g254 (refs_cons g201 (refs_cons g318 (refs_cons g320 (refs_cons g317 (refs_cons g322 (refs_cons g205 (refs_cons g204 refs_nil)))))))))))) t326 D326 c326 (by decide) ha

def D325 : List ℕ := [517, F, F, 503332398, F, F, F, 234930416, 4210154, 1073742626, 2147481595, 2147479543, 2147475451, 2147483635, F, F, F, F, 2114421283, F, F, F, F, F, 33030368, F, F, F, F, F, 2113929736]

set_option maxRecDepth 100000 in
def t325 : Nd :=
  (.n 9 1073741824 .r .r)

set_option maxRecDepth 100000 in
theorem c325 : chk [D286, D326] D325 t325 = true := by decide +kernel

theorem g325 : Good D325 := fun a ha => chk_sound a [D286, D326] (refs_cons g286 (refs_cons g326 refs_nil)) t325 D325 c325 (by decide) ha

def D330 : List ℕ := [13, F, F, F, F, F, F, 264290544, 1850859, F, F, F, F, 1105215459, F, F, F, F, 2114421283, F, F, F, F, F, 536870882, F, F, F, F, F, 2115502616]

set_option maxRecDepth 100000 in
def t330 : Nd :=
  (.n 13 8162 .r .r)

set_option maxRecDepth 100000 in
theorem c330 : chk [D194, D298] D330 t330 = true := by decide +kernel

theorem g330 : Good D330 := fun a ha => chk_sound a [D194, D298] (refs_cons g194 (refs_cons g298 refs_nil)) t330 D330 c330 (by decide) ha

def D331 : List ℕ := [508573, F, F, F, F, F, F, 264290544, 1588522, 393745, F, F, F, 1105215459, F, F, F, F, 2114421283, F, F, F, F, F, 536411618, F, F, F, F, F, 2115502616]

set_option maxRecDepth 100000 in
def t331 : Nd :=
  (.n 0 8 .r .r)

set_option maxRecDepth 100000 in
theorem c331 : chk [D330, D308] D331 t331 = true := by decide +kernel

theorem g331 : Good D331 := fun a ha => chk_sound a [D330, D308] (refs_cons g330 (refs_cons g308 refs_nil)) t331 D331 c331 (by decide) ha

def D332 : List ℕ := [234930709, F, F, F, F, F, F, 101105905, 1106853354, 33554961, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 1341702376, F, F, F, F, F, 2146960104]

set_option maxRecDepth 100000 in
def t332 : Nd :=
  (.n 24 32768 (.l 33144972 33555251) (.n 24 16384 (.l 33144972 33555251) .r))

set_option maxRecDepth 100000 in
theorem c332 : chk [D310] D332 t332 = true := by decide +kernel

theorem g332 : Good D332 := fun a ha => chk_sound a [D310] (refs_cons g310 refs_nil) t332 D332 c332 (by decide) ha

def D333 : List ℕ := [536871429, F, F, F, F, F, F, F, 133971242, 536871425, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 1610415594, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t333 : Nd :=
  (.n 24 64 .r (.n 24 128 .r (.n 24 16384 (.l 33144972 536871715) (.n 24 32768 (.l 33144972 536871715) (.l
 537117333 1610366250)))))

set_option maxRecDepth 100000 in
theorem c333 : chk [D241] D333 t333 = true := by decide +kernel

theorem g333 : Good D333 := fun a ha => chk_sound a [D241] (refs_cons g241 refs_nil) t333 D333 c333 (by decide) ha

def D334 : List ℕ := [517, F, F, F, F, F, F, F, 3673378, 258564, F, F, F, 1103118307, F, F, F, F, 2147483619, F, F, F, F, F, 1610403298, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t334 : Nd :=
  (.n 18 512 (.l 520836 1618480427) (.n 18 805306369 (.l 805827077 104336890) (.n 13 1103109602 (.l 541
 1610612194) (.n 24 16384 (.l 33144972 16163) (.n 24 64 (.l 33144908 503726003) (.n 24 128 (.l 33144972
 503725875) .r))))))

set_option maxRecDepth 100000 in
theorem c334 : chk [D202] D334 t334 = true := by decide +kernel

theorem g334 : Good D334 := fun a ha => chk_sound a [D202] (refs_cons g202 refs_nil) t334 D334 c334 (by decide) ha

def D335 : List ℕ := [517, 33553962, F, 503332590, F, F, F, 100712688, 1574370, 576021, 2114975226, 1041230357, 1070587386, F, F, F, F, F, 2147468259, F, F, F, F, F, 536396000, F, F, F, F, F, 2115502600]

set_option maxRecDepth 100000 in
def t335 : Nd :=
  (.n 3 224 (.n 30 1572864 (.l 2117660692 29364203) (.n 8 1048576 .r (.n 8 524288 .r (.n 10 524288 (.l
 2114007580 7865827) (.n 10 402653184 (.l 538522125 533120498) (.n 10 100712464 (.l 941175309 130467314) (.n 11
 34127892 (.l 34130453 1879520746) (.n 11 134217728 (.l 539542045 503320034) (.n 11 67108864 .r (.n 11
 536870912 .r (.n 11 268435456 (.l 673759773 369102306) (.n 10 458752 (.l 941109773 130532850) (.n 11 262144 .r
 (.n 10 8200 (.l 776725 1879320042) (.n 12 8 (.l 780821 1879315946) .r))))))))))))))) .r)

set_option maxRecDepth 100000 in
theorem c335 : chk [D131, D283, D317, D44] D335 t335 = true := by decide +kernel

theorem g335 : Good D335 := fun a ha => chk_sound a [D131, D283, D317, D44] (refs_cons g131 (refs_cons g283 (refs_cons g317 (refs_cons g44 refs_nil)))) t335 D335 c335 (by decide) ha

def D338 : List ℕ := [517, F, F, F, F, F, F, 264290544, 519570914, F, F, F, F, 1044381170, F, F, F, F, 1610596834, F, F, F, F, F, 536855010, F, F, F, F, F, 2146972408]

set_option maxRecDepth 100000 in
def t338 : Nd :=
  (.n 18 1073741824 .r (.n 13 507494400 (.l 541 536870370) (.n 13 536870912 (.l 541 2147483106) .r)))

set_option maxRecDepth 100000 in
theorem c338 : chk [D80, D151] D338 t338 = true := by decide +kernel

theorem g338 : Good D338 := fun a ha => chk_sound a [D80, D151] (refs_cons g80 (refs_cons g151 refs_nil)) t338 D338 c338 (by decide) ha

def D337 : List ℕ := [517, F, F, F, F, F, F, 264290544, 104334626, 134738437, F, F, F, 1044381170, F, F, F, F, 2147468259, F, F, F, F, F, 536855010, F, F, F, F, F, 2146972408]

set_option maxRecDepth 100000 in
def t337 : Nd :=
  (.n 18 134218241 (.l 138932869 104336698) (.n 18 805306368 (.l 940044805 104336890) .r))

set_option maxRecDepth 100000 in
theorem c337 : chk [D338] D337 t337 = true := by decide +kernel

theorem g337 : Good D337 := fun a ha => chk_sound a [D338] (refs_cons g338 refs_nil) t337 D337 c337 (by decide) ha

def D339 : List ℕ := [517, F, F, F, F, F, F, 264290544, 104334626, 944239237, F, F, F, 1044381170, F, F, F, F, 2147468259, F, F, F, F, F, 536855010, F, F, F, F, F, 2146972408]

set_option maxRecDepth 100000 in
def t339 : Nd :=
  (.n 18 939524609 (.l 944239237 104336698) .r)

set_option maxRecDepth 100000 in
theorem c339 : chk [D338] D339 t339 = true := by decide +kernel

theorem g339 : Good D339 := fun a ha => chk_sound a [D338] (refs_cons g338 refs_nil) t339 D339 c339 (by decide) ha

def D340 : List ℕ := [115221, F, F, F, F, F, F, 2113979120, 1912093986, 234930832, F, F, F, 1044381491, F, F, F, F, F, F, F, F, F, F, 2146959392, F, F, F, F, F, 2146960012]

set_option maxRecDepth 100000 in
def t340 : Nd :=
  (.n 24 32 (.l 235127445 1912356138) (.n 13 506986496 (.l 246429 2146975010) (.n 30 512 (.l 33504527
 2113979120) (.n 13 536870912 (.l 115229 2146975202) (.l 2146959500 524083)))))

set_option maxRecDepth 100000 in
theorem c340 : chk [] D340 t340 = true := by decide +kernel

theorem g340 : Good D340 := fun a ha => chk_sound a [] refs_nil t340 D340 c340 (by decide) ha

def D336 : List ℕ := [525, 33553962, F, 503316522, 473437690, F, F, 100712688, 1588522, 1040775701, 1041233402, 1041230357, 1041225210, 1044380978, F, F, F, F, 2114421283, F, F, F, F, F, 267960544, F, F, F, F, F, 2115502600]

set_option maxRecDepth 100000 in
def t336 : Nd :=
  (.n 0 512 (.n 8 8 (.l 8124053 503318826) (.n 8 2048 (.l 8124053 503318826) (.n 8 8192 (.l 8115861 503327018)
 (.n 8 4096 (.l 8111765 503329066) (.n 9 4096 .r (.n 9 8192 .r (.n 9 536870912 .r (.n 9 268435456 .r (.n 9
 134217728 .r (.n 9 33554432 .r (.n 9 16 (.n 24 16384 (.l 33157260 819) (.n 24 64 .r (.n 24 128 .r (.n 24 32768
 (.l 33157260 819) .r)))) (.n 9 67108864 (.n 24 64 (.l 33160396 1946157858) (.n 24 128 (.l 33160332 1946157858)
 (.n 24 32768 (.l 33157260 67109667) (.n 24 16384 (.l 33157260 67109667) .r)))) (.n 3 32 (.n 30 1572864 (.l
 2117857428 4198187) (.n 24 134217728 .r (.n 7 33554432 .r (.n 24 33554432 .r (.n 8 1048576 .r (.n 8 524288 .r
 (.n 9 524288 (.l 943256085 101060074) (.n 10 33554432 (.l 941175309 130467314) (.n 10 268435456 (.l 672739853
 398902770) (.n 10 134217728 (.l 538522125 533120498) (.n 10 536870912 (.l 135868941 1741080050) (.n 10 524288
 (.l 2114007580 7865827) (.n 10 49168 (.l 941175309 130467314) (.n 11 573460 (.l 7916053 101135850) (.n 11
 33554432 .r (.n 11 134217728 (.l 540590621 503320034) (.n 11 67108864 .r (.n 11 536870912 .r (.n 11 268435456
 (.l 674808349 369102306) (.n 10 262144 (.l 941175309 130467314) (.n 10 65544 (.l 941160981 101123562) (.n 10
 131072 (.l 941175309 130467314) (.n 10 8192 (.l 8116757 100935146) (.n 12 100663312 (.l 941212173 130424306)
 (.n 12 131072 (.l 941163021 130473458) (.n 12 262144 (.l 941212173 130424306) (.n 12 268435456 (.l 672727565
 398908914) (.n 12 134217728 (.l 538509837 533126642) (.n 12 536870912 (.l 135856653 1741086194) (.n 12 65536
 (.l 941097485 130538994) (.n 12 32768 (.l 941163021 130473458) (.n 12 16384 (.l 941163021 130473458) (.n 18
 134218241 (.l 134736389 104338938) (.n 18 536870912 .r (.n 18 268435456 (.l 1886906885 126359034) (.n 18
 1073741824 .r (.n 18 33554432 (.l 1648880133 473437690) .r)))))))))))))))))))))))))))))))))))))
 .r))))))))))))) .r)

set_option maxRecDepth 100000 in
theorem c336 : chk [D337, D339, D304, D241, D340, D1, D38, D35, D131, D283, D80, D156, D44, D299] D336 t336 = true := by decide +kernel

theorem g336 : Good D336 := fun a ha => chk_sound a [D337, D339, D304, D241, D340, D1, D38, D35, D131, D283, D80, D156, D44, D299] (refs_cons g337 (refs_cons g339 (refs_cons g304 (refs_cons g241 (refs_cons g340 (refs_cons g1 (refs_cons g38 (refs_cons g35 (refs_cons g131 (refs_cons g283 (refs_cons g80 (refs_cons g156 (refs_cons g44 (refs_cons g299 refs_nil)))))))))))))) t336 D336 c336 (by decide) ha

def D341 : List ℕ := [508573, F, F, F, F, F, F, 264290544, 2146975018, 393745, F, F, F, 1073741810, F, F, F, F, 2114421283, F, F, F, F, F, 536411618, F, F, F, F, F, 2146972408]

set_option maxRecDepth 100000 in
def t341 : Nd :=
  (.n 0 8 .r .r)

set_option maxRecDepth 100000 in
theorem c341 : chk [D299, D308] D341 t341 = true := by decide +kernel

theorem g341 : Good D341 := fun a ha => chk_sound a [D299, D308] (refs_cons g299 (refs_cons g308 refs_nil)) t341 D341 c341 (by decide) ha

def D329 : List ℕ := [525, 33553962, F, 503316714, 473437690, F, F, 100712688, 1588522, 1041234453, 1041233402, 1041230357, 1041225210, 2147483635, F, F, F, F, 2114421283, F, F, F, F, F, 267960544, 2079866874, F, F, F, F, 1645740552]

set_option maxRecDepth 100000 in
def t329 : Nd :=
  (.n 13 1103110115 (.n 9 65536 (.n 0 8 .r .r) (.n 9 131072 .r (.n 9 262144 .r (.n 9 33554448 (.n 0 8 .r .r) (.n
 9 67108864 (.n 0 8 .r .r) (.n 9 134217728 (.n 0 8 .r .r) (.n 9 268435456 (.n 0 8 .r .r) (.n 9 536870912 (.n 0
 8 .r .r) (.n 0 512 (.n 8 8 (.l 7587349 503319018) (.n 8 2048 (.l 7587349 503319018) (.n 8 8192 (.l 7587349
 503327210) (.n 8 4096 (.l 7587349 503329258) (.n 9 4096 .r (.n 9 8192 .r .r)))))) .r))))))))) (.n 3 64 (.l 76
 1073741747) (.n 3 128 (.l 140 1073741619) (.n 9 114692 (.n 25 512 (.l 33800852 1618754859) (.n 30 512 (.l
 2114175636 1850667) (.n 9 16388 .r (.n 0 8 .r .r)))) (.n 9 131072 .r (.n 9 262144 .r .r))))))

set_option maxRecDepth 100000 in
theorem c329 : chk [D330, D244, D331, D332, D309, D307, D305, D333, D334, D335, D336, D299, D245, D341] D329 t329 = true := by decide +kernel

theorem g329 : Good D329 := fun a ha => chk_sound a [D330, D244, D331, D332, D309, D307, D305, D333, D334, D335, D336, D299, D245, D341] (refs_cons g330 (refs_cons g244 (refs_cons g331 (refs_cons g332 (refs_cons g309 (refs_cons g307 (refs_cons g305 (refs_cons g333 (refs_cons g334 (refs_cons g335 (refs_cons g336 (refs_cons g299 (refs_cons g245 (refs_cons g341 refs_nil)))))))))))))) t329 D329 c329 (by decide) ha

def D316 : List ℕ := [525, 33553962, F, 503316714, 473437690, F, F, 100712688, 539946, 2114976567, 1041233402, 1041230357, 2147475451, 2147483635, F, F, F, F, 2114421283, F, F, F, F, F, 267436256, 2079866874, F, F, F, F, 1644691976]

set_option maxRecDepth 100000 in
def t316 : Nd :=
  (.n 12 2112884707 (.n 3 224 (.n 30 524288 (.l 2117857300 4075) (.n 8 524288 .r (.n 0 512 (.n 8 2056 (.l
 1828373 2080639466) (.n 8 8192 (.l 1820181 2080645610) (.n 12 469765602 .r (.n 3 64 (.l 114764 1643126691) (.n
 3 128 (.l 114828 1643126563) (.n 12 2097152 .r (.n 12 1073741824 .r (.n 12 536870912 .r .r)))))))) (.n 12
 1879052258 (.l 41664541 1879056354) (.n 3 64 (.l 114764 233840547) (.n 3 128 (.l 114828 233840419) (.n 12
 232783872 .r .r))))))) .r) (.n 9 2013266211 (.n 3 64 (.l 130252 2017329971) (.n 3 128 (.l 130188 2017329971)
 (.n 24 32768 (.l 33144844 2013660147) (.n 24 16384 (.l 33144844 2013660147) (.n 7 100663296 .r (.n 24
 234881024 .r (.n 30 524288 .r (.n 8 524288 .r (.n 0 512 (.n 9 134217729 .r (.n 9 536870912 .r (.n 9 268435456
 .r .r))) (.n 9 1879048482 (.l 41664541 1879049186) .r)))))))))) .r))

set_option maxRecDepth 100000 in
theorem c316 : chk [D292, D317, D319, D321, D323, D324, D44, D45, D35, D295, D293, D241, D325, D329] D316 t316 = true := by decide +kernel

theorem g316 : Good D316 := fun a ha => chk_sound a [D292, D317, D319, D321, D323, D324, D44, D45, D35, D295, D293, D241, D325, D329] (refs_cons g292 (refs_cons g317 (refs_cons g319 (refs_cons g321 (refs_cons g323 (refs_cons g324 (refs_cons g44 (refs_cons g45 (refs_cons g35 (refs_cons g295 (refs_cons g293 (refs_cons g241 (refs_cons g325 (refs_cons g329 refs_nil)))))))))))))) t316 D316 c316 (by decide) ha

def D342 : List ℕ := [F, F, F, F, F, F, F, 2113979120, F, 736, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2117714460]

set_option maxRecDepth 100000 in
def t342 : Nd :=
  (.n 30 512 (.l 33504527 2113979120) (.l 2117713948 4195299))

set_option maxRecDepth 100000 in
theorem c342 : chk [] D342 t342 = true := by decide +kernel

theorem g342 : Good D342 := fun a ha => chk_sound a [] refs_nil t342 D342 c342 (by decide) ha

def D344 : List ℕ := [524317, F, F, F, F, F, F, 264290544, F, 536331234, F, F, F, F, F, F, F, F, 2114421283, F, F, F, F, F, 536331234, F, F, F, F, F, 2146972408]

set_option maxRecDepth 100000 in
def t344 : Nd :=
  (.n 18 503317026 (.l 524317 536331234) .r)

set_option maxRecDepth 100000 in
theorem c344 : chk [D80] D344 t344 = true := by decide +kernel

theorem g344 : Good D344 := fun a ha => chk_sound a [D80] (refs_cons g80 refs_nil) t344 D344 c344 (by decide) ha

def D343 : List ℕ := [508429, F, F, F, 473447930, F, F, 234930416, 3685674, 229888, F, F, F, F, F, F, F, F, 2114421283, F, F, F, F, F, 536331234, 2079866874, F, F, F, F, 1647837720]

set_option maxRecDepth 100000 in
def t343 : Nd :=
  (.n 0 8 .r .r)

set_option maxRecDepth 100000 in
theorem c343 : chk [D344, D244] D343 t343 = true := by decide +kernel

theorem g343 : Good D343 := fun a ha => chk_sound a [D344, D244] (refs_cons g344 (refs_cons g244 refs_nil)) t343 D343 c343 (by decide) ha

def D345 : List ℕ := [525, F, F, F, 473446906, F, F, 264290544, 540138, F, 460066, F, F, F, F, F, F, F, 2114388515, F, F, F, F, F, 536332258, 2076720122, F, F, F, F, 2050490904]

set_option maxRecDepth 100000 in
def t345 : Nd :=
  (.n 0 8 .r (.n 8 1024 (.l 538456589 535283186) (.n 18 536870912 .r (.n 18 1073741824 .r (.n 18 134217728 (.l
 940033541 104348154) (.n 18 268435456 (.l 1883751941 104348154) (.n 18 33554432 (.l 34063877 473446906) (.n 25
 512 (.l 33605140 478099947) (.n 30 512 (.l 2116077076 31406571) (.n 25 1073741824 (.l 2050551964 67569443) (.n
 25 536870912 (.l 2050551964 67569443) (.n 25 134217728 (.l 2050551964 67569443) (.n 18 67108864 (.l 1813497349
 331889146) (.l 2130231324 17237987))))))))))))))

set_option maxRecDepth 100000 in
theorem c345 : chk [D302, D80] D345 t345 = true := by decide +kernel

theorem g345 : Good D345 := fun a ha => chk_sound a [D302, D80] (refs_cons g302 (refs_cons g80 refs_nil)) t345 D345 c345 (by decide) ha

def D347 : List ℕ := [3731989, F, F, 503318570, F, F, F, 234930416, 8338923, 3731989, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2147009256, F, F, F, F, F, 2117599744]

set_option maxRecDepth 100000 in
def t347 : Nd :=
  (.n 8 2048 (.l 3733013 503384554) (.n 8 1024 (.l 3731989 503320042) .r))

set_option maxRecDepth 100000 in
theorem c347 : chk [D327] D347 t347 = true := by decide +kernel

theorem g347 : Good D347 := fun a ha => chk_sound a [D327] (refs_cons g327 refs_nil) t347 D347 c347 (by decide) ha

def D346 : List ℕ := [2146845, F, F, 503318762, F, F, F, 234930416, 2047466, 2097664, F, F, F, F, F, F, F, F, 2114421283, F, 534379768, F, F, F, 533774560, F, F, F, F, F, 2014839304]

set_option maxRecDepth 100000 in
def t346 : Nd :=
  (.n 0 8 .r (.n 3 64 (.l 114764 519570354) (.n 3 128 (.l 114828 519570226) (.n 20 32768 (.l 1687564 6292451)
 (.n 20 16384 (.l 1687564 517997554) (.n 20 64 (.l 1687628 6292387) (.n 20 128 (.l 1687692 6292259) (.n 30 512
 .r (.n 20 67108864 .r (.n 20 33554432 (.l 2115616796 6292451) (.n 20 16 (.l 2115616796 6292451) (.n 20 32 (.l
 1042334229 2047466) (.n 24 100663520 (.l 2146837 534724074) (.l 2044328972 103154483))))))))))))))

set_option maxRecDepth 100000 in
theorem c346 : chk [D344, D347, D103] D346 t346 = true := by decide +kernel

theorem g346 : Good D346 := fun a ha => chk_sound a [D344, D347, D103] (refs_cons g344 (refs_cons g347 (refs_cons g103 refs_nil))) t346 D346 c346 (by decide) ha

def D348 : List ℕ := [F, F, F, 503332398, F, F, F, 234930416, 18824683, 2126561812, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2147009256, F, F, F, F, F, 2127610388]

set_option maxRecDepth 100000 in
def t348 : Nd :=
  (.n 30 1048576 .r (.l 2126561812 18824683))

set_option maxRecDepth 100000 in
theorem c348 : chk [D295] D348 t348 = true := by decide +kernel

theorem g348 : Good D348 := fun a ha => chk_sound a [D295] (refs_cons g295 refs_nil) t348 D348 c348 (by decide) ha

def D349 : List ℕ := [F, F, F, 503332398, F, F, F, 234930416, F, 16777760, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2147009256, F, F, F, F, F, 2140717816]

set_option maxRecDepth 100000 in
def t349 : Nd :=
  (.n 30 8 (.l 2117860508 16778019) (.n 30 1048576 .r (.n 30 524288 .r (.l 8338703 2139144944))))

set_option maxRecDepth 100000 in
theorem c349 : chk [D295] D349 t349 = true := by decide +kernel

theorem g349 : Good D349 := fun a ha => chk_sound a [D295] (refs_cons g295 refs_nil) t349 D349 c349 (by decide) ha

def D350 : List ℕ := [3731997, F, F, 503318762, F, F, F, 234930416, 8338923, 1049088, F, F, F, F, F, F, F, F, 2114421283, F, F, F, F, F, 535872224, F, F, F, F, F, 2117599752]

set_option maxRecDepth 100000 in
def t350 : Nd :=
  (.n 3 64 (.l 114764 418907059) (.n 3 128 (.l 114828 418906931) (.n 30 8 (.l 2116287644 1573667) (.n 0 8 .r
 .r))))

set_option maxRecDepth 100000 in
theorem c350 : chk [D344, D347] D350 t350 = true := by decide +kernel

theorem g350 : Good D350 := fun a ha => chk_sound a [D344, D347] (refs_cons g344 (refs_cons g347 refs_nil)) t350 D350 c350 (by decide) ha

def D351 : List ℕ := [781, 33553962, F, F, F, F, F, 101105905, 2147483131, 2013266432, F, F, F, F, F, F, F, F, 2147468259, F, F, F, F, F, 268419296, F, F, F, F, F, 2114469640]

set_option maxRecDepth 100000 in
def t351 : Nd :=
  (.n 0 8 (.l 40107165 2013266722) .r)

set_option maxRecDepth 100000 in
theorem c351 : chk [D285] D351 t351 = true := by decide +kernel

theorem g351 : Good D351 := fun a ha => chk_sound a [D285] (refs_cons g285 refs_nil) t351 D351 c351 (by decide) ha

def D353 : List ℕ := [F, F, F, F, F, F, F, F, 32521707, F, F, 32509219, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2113929756]

set_option maxRecDepth 100000 in
def t353 : Nd :=
  (.n 30 8 (.l 2113978396 32509731) .r)

set_option maxRecDepth 100000 in
theorem c353 : chk [D328] D353 t353 = true := by decide +kernel

theorem g353 : Good D353 := fun a ha => chk_sound a [D328] (refs_cons g328 refs_nil) t353 D353 c353 (by decide) ha

def D352 : List ℕ := [1687565, F, F, F, F, F, F, F, 32521707, F, F, 1106251747, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2113929756]

set_option maxRecDepth 100000 in
def t352 : Nd :=
  (.n 11 1103103970 (.l 1687565 1205866482) .r)

set_option maxRecDepth 100000 in
theorem c352 : chk [D353] D352 t352 = true := by decide +kernel

theorem g352 : Good D352 := fun a ha => chk_sound a [D353] (refs_cons g353 refs_nil) t352 D352 c352 (by decide) ha

def D356 : List ℕ := [7979021, F, F, 503332590, F, F, F, 234930416, 8338923, F, F, F, 1104158691, F, F, F, F, F, F, F, F, F, F, F, 2147009256, F, F, F, F, F, 2115502600]

set_option maxRecDepth 100000 in
def t356 : Nd :=
  (.n 12 1073745890 (.l 7979021 1073749986) (.n 3 64 (.l 114764 433594275) (.n 3 128 (.l 114828 433594147) (.n
 30 524288 .r (.n 30 1048576 .r .r)))))

set_option maxRecDepth 100000 in
theorem c356 : chk [D295, D323] D356 t356 = true := by decide +kernel

theorem g356 : Good D356 := fun a ha => chk_sound a [D295, D323] (refs_cons g295 (refs_cons g323 refs_nil)) t356 D356 c356 (by decide) ha

def D357 : List ℕ := [508573, F, F, 503332590, F, F, F, 234930416, 7879978, 393745, F, F, 1104158691, F, F, F, F, F, F, F, F, F, F, F, 2147008744, F, F, F, F, F, 2115502600]

set_option maxRecDepth 100000 in
def t357 : Nd :=
  (.n 0 8 .r .r)

set_option maxRecDepth 100000 in
theorem c357 : chk [D356, D308] D357 t357 = true := by decide +kernel

theorem g357 : Good D357 := fun a ha => chk_sound a [D356, D308] (refs_cons g356 (refs_cons g308 refs_nil)) t357 D357 c357 (by decide) ha

def D358 : List ℕ := [536879645, F, F, F, F, F, F, 264290544, 18353442, 61956, F, F, 1610604515, F, F, F, F, F, 2147475427, F, F, F, F, F, 1610604002, F, F, F, F, F, 2117599768]

set_option maxRecDepth 100000 in
def t358 : Nd :=
  (.n 30 512 (.l 2128671252 18353451) (.n 18 512 (.l 520708 536350202) (.n 18 1 .r (.n 18 536870912 .r (.n 12
 29361123 (.l 2117713948 29368291) (.l 536879645 1610604002))))))

set_option maxRecDepth 100000 in
theorem c358 : chk [D84, D80] D358 t358 = true := by decide +kernel

theorem g358 : Good D358 := fun a ha => chk_sound a [D84, D80] (refs_cons g84 (refs_cons g80 refs_nil)) t358 D358 c358 (by decide) ha

def D355 : List ℕ := [525, 33553962, F, 503316714, 472913210, F, F, 100712688, 1588522, 1041234453, 1041233402, 1041230357, 2147475451, 2147483635, F, F, F, F, 2114421283, 237553122, F, F, F, F, 266387680, 2079866874, F, F, F, F, 1645740552]

set_option maxRecDepth 100000 in
def t355 : Nd :=
  (.n 12 1103106019 (.n 9 65536 (.n 0 8 .r .r) (.n 9 131072 .r (.n 9 262144 .r (.n 9 33554448 (.n 0 8 .r .r) (.n
 0 8 .r (.n 8 14344 (.l 7587349 503331306) (.n 9 8192 .r (.n 9 4096 .r (.n 9 536870912 .r (.n 9 268435456 .r
 (.n 9 134217728 .r (.n 9 67108864 .r (.n 3 64 (.n 30 524288 (.l 2130239508 16778219) (.n 30 1048576 (.l
 2117660692 69610) (.n 8 1048576 .r (.n 8 524288 .r (.n 12 29363682 .r (.l 114764 1106255779)))))) (.n 8
 1572864 .r (.n 12 3554 .r (.n 3 128 (.l 114828 1509433123) .r)))))))))))))))) (.n 12 2097152 (.n 3 64 (.l 76
 1073733555) (.n 3 128 (.l 140 1073733427) .r)) (.n 12 1048576 (.n 4 8 (.l 245916 1618485027) (.n 19 49152 (.l
 639116 1617960739) (.n 0 8 .r (.n 8 8 (.l 3735061 503382506) (.n 8 2048 (.l 3733013 503384554) (.n 8 8192 (.l
 3726869 503390698) (.n 18 503316514 (.l 541 536862178) (.n 9 537387012 (.l 1615323653 532159994) (.n 9
 33554432 .r (.n 9 268435456 .r (.n 9 134217728 .r (.n 18 1073741824 .r (.n 18 536870912 .r (.n 8 4096 (.l
 50709 503722474) (.n 9 4096 (.l 4715013 532155898) (.n 8 524288 .r (.n 8 1048576 .r (.n 9 524304 (.l 582165
 503320042) (.n 19 134217728 .r (.n 19 33554432 (.l 34087437 485498162) (.n 24 234881248 (.l 524829 535829986)
 (.n 9 67108864 .r (.n 10 1040236560 (.l 8335885 2139145714) (.n 19 2097152 (.l 32096268 303046643) (.n 11
 134266900 (.l 134269461 68105706) (.n 11 805306368 (.l 33144844 1979715554) (.n 11 33554432 (.l 33144844
 100667362) (.n 10 991240 (.l 33610261 336537066) (.n 11 524288 (.l 1074790941 503844322) (.n 11 67108864 (.l
 33144844 503713778) (.l 4712965 531633658))))))))))))))))))))))))))))))) .r)))

set_option maxRecDepth 100000 in
theorem c355 : chk [D356, D244, D357, D332, D358, D333, D305, D307, D309, D131, D318, D335, D321, D319, D324, D80, D46, D329] D355 t355 = true := by decide +kernel

theorem g355 : Good D355 := fun a ha => chk_sound a [D356, D244, D357, D332, D358, D333, D305, D307, D309, D131, D318, D335, D321, D319, D324, D80, D46, D329] (refs_cons g356 (refs_cons g244 (refs_cons g357 (refs_cons g332 (refs_cons g358 (refs_cons g333 (refs_cons g305 (refs_cons g307 (refs_cons g309 (refs_cons g131 (refs_cons g318 (refs_cons g335 (refs_cons g321 (refs_cons g319 (refs_cons g324 (refs_cons g80 (refs_cons g46 (refs_cons g329 refs_nil)))))))))))))))))) t355 D355 c355 (by decide) ha

def D354 : List ℕ := [525, 33553962, F, 503316714, 472913210, F, F, 100712688, 1588522, 1041234453, 2147481595, 2147479543, 2147475451, 2147483635, F, F, F, F, 2114421283, 237553122, F, F, F, F, 266387680, 2079866874, F, F, F, F, 1645740552]

set_option maxRecDepth 100000 in
def t354 : Nd :=
  (.n 10 1103102947 .r (.n 10 2097152 .r (.n 10 1048576 .r (.n 11 1103103971 (.n 3 224 (.n 30 1048576 (.l
 2117660692 25235435) (.n 30 524288 (.l 2114514964 32968683) (.n 8 1048576 (.l 2114534940 7340515) (.n 8 524288
 (.l 2114010652 7864803) (.n 0 512 (.n 8 8 (.l 235863573 66026) (.n 8 14336 (.l 235849237 80362) (.n 11 513 .r
 (.l 941507085 1205898738)))) .r))))) .r) (.n 11 2097152 .r (.n 11 1048576 .r .r))))))

set_option maxRecDepth 100000 in
theorem c354 : chk [D300, D311, D301, D355, D352, D44, D315, D312] D354 t354 = true := by decide +kernel

theorem g354 : Good D354 := fun a ha => chk_sound a [D300, D311, D301, D355, D352, D44, D315, D312] (refs_cons g300 (refs_cons g311 (refs_cons g301 (refs_cons g355 (refs_cons g352 (refs_cons g44 (refs_cons g315 (refs_cons g312 refs_nil)))))))) t354 D354 c354 (by decide) ha

def D360 : List ℕ := [31457797, F, F, 31457805, F, F, F, F, 2115976682, F, F, F, F, 2116025842, F, F, F, F, F, F, 2115961314, F, F, F, F, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t360 : Nd :=
  (.n 8 8192 (.l 31514133 2115969514) (.n 8 4096 (.l 31507989 2115973610) (.n 8 2048 (.l 31520277 2115963370)
 (.n 8 1024 (.l 31457805 2116025842) (.l 31522325 2115961322)))))

set_option maxRecDepth 100000 in
theorem c360 : chk [] D360 t360 = true := by decide +kernel

theorem g360 : Good D360 := fun a ha => chk_sound a [] refs_nil t360 D360 c360 (by decide) ha

def D359 : List ℕ := [67109645, 2118123258, F, 31457289, F, F, F, F, 2147483131, F, F, F, F, 2147483635, F, F, F, F, F, F, 1048640, F, F, F, F, F, F, F, F, F, 2115107804]

set_option maxRecDepth 100000 in
def t359 : Nd :=
  (.n 0 67108864 (.l 201572373 1880887274) (.n 30 1048576 (.l 2115027156 31932203) (.n 1 2097152 (.l 2114059228
 33030179) (.n 13 31465379 (.l 1687628 2045132723) (.n 0 8 (.l 31457293 2116026354) (.n 1 1587208 (.l 241420053
 1880897770) (.n 0 256 (.l 31457549 2116026098) (.n 8 132169744 (.l 941177357 132563442) (.n 8 1 (.l 1652812
 132563379) .r)))))))))

set_option maxRecDepth 100000 in
theorem c359 : chk [D360] D359 t359 = true := by decide +kernel

theorem g359 : Good D359 := fun a ha => chk_sound a [D360] (refs_cons g360 refs_nil) t359 D359 c359 (by decide) ha

def D361 : List ℕ := [73401101, 2118123258, F, 31457289, F, F, F, F, 2147483131, F, F, F, F, 2147483635, F, F, F, F, F, F, 1048704, F, F, F, F, F, F, F, F, F, 2115107740]

set_option maxRecDepth 100000 in
def t361 : Nd :=
  (.n 0 67108864 (.l 201572373 1880887274) (.n 30 1048576 (.l 2115027092 31932203) (.n 1 2097152 (.l 2114059164
 33030179) (.n 13 31465251 (.l 1687692 2045132595) (.n 0 8 (.l 31457293 2116026354) (.n 1 1587208 (.l 241420053
 1880897706) (.n 0 256 (.l 31457549 2116026098) (.n 8 132562960 (.l 1573004 2145894706) (.n 8 1 (.l 1652876
 132563251) .r)))))))))

set_option maxRecDepth 100000 in
theorem c361 : chk [D360] D361 t361 = true := by decide +kernel

theorem g361 : Good D361 := fun a ha => chk_sound a [D360] (refs_cons g360 refs_nil) t361 D361 c361 (by decide) ha

def D362 : List ℕ := [201834501, 264700131, F, F, 2101328702, F, F, 2147483624, F, F, F, F, F, F, F, F, F, F, 67567617, F, F, F, F, F, 536392456, 2079342586, F, F, F, F, 2016936712]

set_option maxRecDepth 100000 in
def t362 : Nd :=
  (.n 4 10 (.l 235401349 15205178) (.n 1 134217728 .r (.n 4 32 (.l 235401349 1882722106) .r)))

set_option maxRecDepth 100000 in
theorem c362 : chk [D167, D168] D362 t362 = true := by decide +kernel

theorem g362 : Good D362 := fun a ha => chk_sound a [D167, D168] (refs_cons g167 (refs_cons g168 refs_nil)) t362 D362 c362 (by decide) ha

def D363 : List ℕ := [202930317, 2113994787, F, F, 1879244850, F, F, 2147483624, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 536392456, F, F, F, F, F, 2147434472]

set_option maxRecDepth 100000 in
def t363 : Nd :=
  (.n 1 65536 (.l 202930317 1879244850) .r)

set_option maxRecDepth 100000 in
theorem c363 : chk [D75] D363 t363 = true := by decide +kernel

theorem g363 : Good D363 := fun a ha => chk_sound a [D75] (refs_cons g75 refs_nil) t363 D363 c363 (by decide) ha

def D366 : List ℕ := [1006634757, 1206120498, F, F, 469762078, F, F, 67158241, F, F, F, F, F, F, F, F, F, F, 34046177, F, F, F, F, F, 133726440, F, F, F, F, F, 2146963432]

set_option maxRecDepth 100000 in
def t366 : Nd :=
  (.n 7 32768 (.l 469778462 34046177) (.n 7 16384 (.l 2080374814 34062561) .r))

set_option maxRecDepth 100000 in
theorem c366 : chk [D175] D366 t366 = true := by decide +kernel

theorem g366 : Good D366 := fun a ha => chk_sound a [D175] (refs_cons g175 refs_nil) t366 D366 c366 (by decide) ha

def D365 : List ℕ := [1006634757, 1340338226, F, F, 469762078, F, F, 100712672, F, F, F, F, F, F, F, F, F, F, 174571745, F, F, F, F, F, 267943944, F, F, F, F, F, 2146963432]

set_option maxRecDepth 100000 in
def t365 : Nd :=
  (.n 7 33554432 (.l 2081420062 39846113) (.n 1 134217728 .r (.n 24 134217728 .r (.n 18 33554432 .r .r))))

set_option maxRecDepth 100000 in
theorem c365 : chk [D167, D1, D366, D174] D365 t365 = true := by decide +kernel

theorem g365 : Good D365 := fun a ha => chk_sound a [D167, D1, D366, D174] (refs_cons g167 (refs_cons g1 (refs_cons g366 (refs_cons g174 refs_nil)))) t365 D365 c365 (by decide) ha

def D367 : List ℕ := [2080423957, F, F, 31457292, F, F, F, 134807520, F, F, F, F, F, 33161200, F, F, F, F, 167772129, F, F, F, F, F, 133746666, F, F, F, F, F, 2146452236]

set_option maxRecDepth 100000 in
def t367 : Nd :=
  (.n 13 33144832 (.l 100663326 167772129) .r)

set_option maxRecDepth 100000 in
theorem c367 : chk [D274] D367 t367 = true := by decide +kernel

theorem g367 : Good D367 := fun a ha => chk_sound a [D274] (refs_cons g274 refs_nil) t367 D367 c367 (by decide) ha

def D364 : List ℕ := [201326597, 1073938466, F, 31457292, 469762078, F, F, 100712672, F, F, F, F, F, 234881008, F, F, F, F, 1811939297, F, F, F, F, F, 133726216, F, F, F, F, F, 2146435592]

set_option maxRecDepth 100000 in
def t364 : Nd :=
  (.n 18 1073741824 (.l 202915853 1342636258) (.n 18 536870912 (.l 234373133 1879507170) (.n 18 33554432 .r (.n
 13 134610944 .r (.n 7 33554432 .r (.n 7 67108864 .r (.n 13 67108880 .r .r)))))))

set_option maxRecDepth 100000 in
theorem c364 : chk [D365, D279, D38, D175, D367] D364 t364 = true := by decide +kernel

theorem g364 : Good D364 := fun a ha => chk_sound a [D365, D279, D38, D175, D367] (refs_cons g365 (refs_cons g279 (refs_cons g38 (refs_cons g175 (refs_cons g367 refs_nil))))) t364 D364 c364 (by decide) ha

def D368 : List ℕ := [201326597, 1340338226, F, F, 2080374846, F, F, 100712672, F, F, F, F, F, F, F, F, F, F, 168280193, F, F, F, F, F, 267943944, F, F, F, F, F, 2146963432]

set_option maxRecDepth 100000 in
def t368 : Nd :=
  (.n 4 1073741824 (.l 235401349 1074266938) (.n 4 536870912 (.l 235401349 1611137850) (.n 4 32 (.l 235401349
 15205178) .r)))

set_option maxRecDepth 100000 in
theorem c368 : chk [D365] D368 t368 = true := by decide +kernel

theorem g368 : Good D368 := fun a ha => chk_sound a [D365] (refs_cons g365 refs_nil) t368 D368 c368 (by decide) ha

def D370 : List ℕ := [F, F, F, F, F, F, F, 234930417, F, F, F, F, F, F, F, F, F, F, F, F, 337117192, F, F, F, F, F, F, F, F, F, 2081948648]

set_option maxRecDepth 100000 in
def t370 : Nd :=
  (.n 7 67108864 (.l 65534999 2081948648) (.l 337197070 167821553))

set_option maxRecDepth 100000 in
theorem c370 : chk [] D370 t370 = true := by decide +kernel

theorem g370 : Good D370 := fun a ha => chk_sound a [] refs_nil t370 D370 c370 (by decide) ha

def D372 : List ℕ := [100712469, 234946595, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, F, 2014854920, F, F, F, F, F, 1995701149, F, F, F, 1880128268]

set_option maxRecDepth 100000 in
def t372 : Nd :=
  (.n 26 1 (.l 100712469 2015313898) (.n 1 67108864 (.l 2014969740 67108898) (.n 1 33619968 (.l 2014871308
 33751283) (.l 1995701148 134217763))))

set_option maxRecDepth 100000 in
theorem c372 : chk [] D372 t372 = true := by decide +kernel

theorem g372 : Good D372 := fun a ha => chk_sound a [] refs_nil t372 D372 c372 (by decide) ha

def D374 : List ℕ := [F, F, F, 31571980, F, F, F, F, F, F, F, F, F, 2117615603, F, F, F, F, F, F, 31047692, F, F, F, 29474828, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t374 : Nd :=
  (.n 13 236978193 (.l 31047692 237125619) (.l 31571980 2081964003))

set_option maxRecDepth 100000 in
theorem c374 : chk [] D374 t374 = true := by decide +kernel

theorem g374 : Good D374 := fun a ha => chk_sound a [] refs_nil t374 D374 c374 (by decide) ha

def D373 : List ℕ := [F, F, F, 31571980, F, F, F, 2122383344, F, F, F, F, F, 2146975731, F, F, F, F, F, F, 31047692, F, F, F, 29474828, F, F, F, F, F, 2123431928]

set_option maxRecDepth 100000 in
def t373 : Nd :=
  (.n 13 16777216 .r (.n 13 8388608 .r (.n 13 4194304 .r .r)))

set_option maxRecDepth 100000 in
theorem c373 : chk [D28, D30, D23, D374] D373 t373 = true := by decide +kernel

theorem g373 : Good D373 := fun a ha => chk_sound a [D28, D30, D23, D374] (refs_cons g28 (refs_cons g30 (refs_cons g23 (refs_cons g374 refs_nil)))) t373 D373 c373 (by decide) ha

def D371 : List ℕ := [67108869, 234946595, F, 31571980, F, F, F, 2122383328, F, F, F, F, F, 2147024883, F, F, F, F, 1879572450, F, 165265420, F, F, F, 536392456, F, 1995701149, F, F, F, 1880111880]

set_option maxRecDepth 100000 in
def t371 : Nd :=
  (.n 13 32768 (.l 202899469 1879572450) (.n 13 16384 (.l 202899469 1879572450) (.n 20 134217728 .r (.n 24 32768
 .r .r))))

set_option maxRecDepth 100000 in
theorem c371 : chk [D372, D373, D7] D371 t371 = true := by decide +kernel

theorem g371 : Good D371 := fun a ha => chk_sound a [D372, D373, D7] (refs_cons g372 (refs_cons g373 (refs_cons g7 refs_nil))) t371 D371 c371 (by decide) ha

def D369 : List ℕ := [67108869, 234946594, F, 31571980, 2080374846, F, F, 100712672, F, F, F, F, F, 2147483635, F, F, F, F, 2114453475, F, 232374284, F, F, F, 267943944, 2079342586, 1995701149, F, F, F, 1880097544]

set_option maxRecDepth 100000 in
def t369 : Nd :=
  (.n 20 67108864 .r (.n 18 67108865 .r (.n 18 167772160 .r (.n 13 262144 (.l 202899469 1879572450) (.n 13
 131072 (.l 202899469 1879572450) (.n 13 65536 (.l 202899469 1879572450) .r))))))

set_option maxRecDepth 100000 in
theorem c369 : chk [D370, D362, D368, D371] D369 t369 = true := by decide +kernel

theorem g369 : Good D369 := fun a ha => chk_sound a [D370, D362, D368, D371] (refs_cons g370 (refs_cons g362 (refs_cons g368 (refs_cons g371 refs_nil)))) t369 D369 c369 (by decide) ha

def D375 : List ℕ := [F, 235077875, F, F, F, F, F, 2147483624, F, F, F, F, F, F, F, 1912126220, F, F, F, F, F, F, F, F, 536392456, F, F, F, F, F, 1912093448]

set_option maxRecDepth 100000 in
def t375 : Nd :=
  (.n 24 32768 (.l 1912126220 235077875) .r)

set_option maxRecDepth 100000 in
theorem c375 : chk [D7] D375 t375 = true := by decide +kernel

theorem g375 : Good D375 := fun a ha => chk_sound a [D7] (refs_cons g7 refs_nil) t375 D375 c375 (by decide) ha

def D376 : List ℕ := [201326597, 196642, F, 31457292, 469762076, F, F, 100712672, F, F, F, F, F, 268435441, F, 35192803, F, F, 2080374753, F, F, F, F, F, 133726216, F, F, F, F, F, 2080374792]

set_option maxRecDepth 100000 in
def t376 : Nd :=
  (.n 13 35176449 (.l 2080636956 35192803) (.n 18 268435456 (.l 234373133 268894434) .r))

set_option maxRecDepth 100000 in
theorem c376 : chk [D364] D376 t376 = true := by decide +kernel

theorem g376 : Good D376 := fun a ha => chk_sound a [D364] (refs_cons g364 refs_nil) t376 D376 c376 (by decide) ha

def D379 : List ℕ := [F, F, F, 31571980, F, F, F, 2122370784, F, F, F, F, F, 2146975731, F, F, F, F, F, F, 31047692, F, F, F, 2146995720, F, F, F, F, F, 2123370216]

set_option maxRecDepth 100000 in
def t379 : Nd :=
  (.n 24 32768 .r .r)

set_option maxRecDepth 100000 in
theorem c379 : chk [D373, D34] D379 t379 = true := by decide +kernel

theorem g379 : Good D379 := fun a ha => chk_sound a [D373, D34] (refs_cons g373 (refs_cons g34 refs_nil)) t379 D379 c379 (by decide) ha

def D378 : List ℕ := [201850893, F, F, 31571980, 1879195634, F, F, 2122370784, F, F, F, F, F, 2147483635, F, F, F, F, 1879572450, F, 31047692, F, F, F, 2146995720, F, F, F, F, F, 2123370216]

set_option maxRecDepth 100000 in
def t378 : Nd :=
  (.n 13 262144 (.l 203014157 1894137842) (.n 13 131072 (.l 203014157 1894137842) (.n 13 65536 (.l 202915853
 1879293938) (.n 13 49152 (.l 201850909 1879572450) .r))))

set_option maxRecDepth 100000 in
theorem c378 : chk [D379] D378 t378 = true := by decide +kernel

theorem g378 : Good D378 := fun a ha => chk_sound a [D379] (refs_cons g379 refs_nil) t378 D378 c378 (by decide) ha

def D377 : List ℕ := [201326597, F, F, 31571980, 1610616626, F, F, 2122370784, F, F, F, F, F, 2147483635, F, F, F, F, 2114453475, F, 31047692, F, F, F, 2146995720, F, F, F, F, F, 2123370216]

set_option maxRecDepth 100000 in
def t377 : Nd :=
  (.n 18 201326593 (.l 235401349 1642598202) (.n 18 33554432 (.l 235401349 1642598202) .r))

set_option maxRecDepth 100000 in
theorem c377 : chk [D378] D377 t377 = true := by decide +kernel

theorem g377 : Good D377 := fun a ha => chk_sound a [D378] (refs_cons g378 refs_nil) t377 D377 c377 (by decide) ha

def D385 : List ℕ := [F, F, F, F, F, F, F, 2117091552, F, F, F, F, F, F, F, F, F, F, 2118632999, 101201934, F, F, F, F, 2147467488, F, F, F, F, F, 2117075168]

set_option maxRecDepth 100000 in
def t385 : Nd :=
  (.n 18 2113929248 (.l 31 2147467488) (.n 7 16384 (.l 101201934 31506673) (.l 4703751 2117075184)))

set_option maxRecDepth 100000 in
theorem c385 : chk [] D385 t385 = true := by decide +kernel

theorem g385 : Good D385 := fun a ha => chk_sound a [] refs_nil t385 D385 c385 (by decide) ha

def D386 : List ℕ := [67109381, F, F, 31866346, F, F, F, 1040236785, 32042, 2147482615, 2147481595, 235399701, 2147475451, 2046311907, F, F, F, F, F, F, 1910258986, F, F, F, 130023456, F, F, F, F, F, 2117075464]

set_option maxRecDepth 100000 in
def t386 : Nd :=
  (.n 7 100663296 (.l 49175 2147434216) (.n 24 67108864 (.l 133758990 2013577457) (.n 24 33554432 (.l 133758990
 939573489) (.n 0 67108864 (.l 234930197 1912553450) (.n 8 16384 (.l 2014920205 132563442) (.n 9 245781 (.l
 939770389 133971434) (.n 9 524288 (.l 235454997 32914922) (.n 9 1048576 (.l 940622357 132529642) (.n 9 2097152
 (.l 237224597 1910258986) (.n 9 64 (.l 234930773 33439146) (.n 9 128 (.l 234930837 33439018) (.n 9 33554432
 (.l 234930709 33439210) (.n 9 536870912 (.l 939573781 134102506) (.n 9 268435456 (.l 939573781 134102506) (.n
 9 1073741824 (.l 2013315605 134102506) (.n 9 262144 (.l 235192853 33111530) .r))))))))))))))))

set_option maxRecDepth 100000 in
theorem c386 : chk [D280] D386 t386 = true := by decide +kernel

theorem g386 : Good D386 := fun a ha => chk_sound a [D280] (refs_cons g280 refs_nil) t386 D386 c386 (by decide) ha

def D384 : List ℕ := [67109381, F, F, 31457288, 2080375354, F, F, 100712688, 32042, 2147482615, 2147481595, 235399701, 2147475451, 2147483635, F, F, F, F, 2114437667, 133169135, 30933032, F, F, F, 130072800, 2049981242, F, F, F, F, 1074790920]

set_option maxRecDepth 100000 in
def t384 : Nd :=
  (.n 13 132636400 (.n 30 512 (.l 1573135 2145910512) (.n 13 29368032 (.l 2117795868 29376483) (.n 19 64 (.l
 524364 2146959282) (.n 19 128 (.l 524428 2146959154) (.n 13 67108864 .r (.n 19 67108864 (.n 30 8 (.l
 2080899212 36175667) (.n 7 49168 (.l 470366734 60866801) .r)) (.n 13 33554432 .r (.n 19 33554432 (.n 7 16 (.l
 2114581006 29753585) (.n 7 32768 (.l 503872014 25198833) (.n 30 8 (.l 2114453516 2621427) .r))) (.n 13 2097152
 (.n 19 49152 (.l 638988 2116435763) (.n 30 8 (.l 2114650140 6307811) (.n 19 33 (.l 2117124116 29888491) (.n 20
 32 (.l 32456463 2115027184) (.n 24 49152 (.l 31047692 505430003) (.n 24 64 (.l 31047756 2113459) (.n 24 128
 (.l 31047820 2113331) .r))))))) (.n 24 64 (.l 33030220 302514099) (.n 24 128 (.l 33030284 302513971) (.n 24
 67108864 (.l 2113404940 34078707) (.n 24 33554432 (.l 2146959372 524275) .r))))))))))))) (.n 24 64 (.l
 31572172 2015117107) (.n 24 128 (.l 31572108 2015117107) (.n 24 16384 (.l 31572108 2015117107) (.n 24 32768
 (.l 31572108 2015117107) .r)))))

set_option maxRecDepth 100000 in
theorem c384 : chk [D154, D385, D159, D386, D264] D384 t384 = true := by decide +kernel

theorem g384 : Good D384 := fun a ha => chk_sound a [D154, D385, D159, D386, D264] (refs_cons g154 (refs_cons g385 (refs_cons g159 (refs_cons g386 (refs_cons g264 refs_nil))))) t384 D384 c384 (by decide) ha

def D383 : List ℕ := [517, F, F, 31457288, 2080375354, F, F, 100712688, 3362, 2147482615, 2147481595, 2115496469, 2147475451, 2147483635, F, F, F, F, 2114437667, 133169135, 30933032, F, F, F, 29360352, 2049981242, F, F, F, F, 1074790920]

set_option maxRecDepth 100000 in
def t383 : Nd :=
  (.n 11 402653184 (.l 538571277 533073394) (.n 11 1048576 (.l 235532829 32509410) (.n 11 1073741824 (.l
 941224461 1204162034) (.n 11 536870912 (.l 135918093 1741032946) .r))))

set_option maxRecDepth 100000 in
theorem c383 : chk [D384] D383 t383 = true := by decide +kernel

theorem g383 : Good D383 := fun a ha => chk_sound a [D384] (refs_cons g384 refs_nil) t383 D383 c383 (by decide) ha

def D382 : List ℕ := [67109389, F, F, 31457288, 2080375354, F, F, 100712688, 32042, 2147482615, 2147481595, 2147479543, 2147475451, 2147483635, F, F, F, F, 2114437667, 133169135, 30933032, F, F, F, 29360352, 2049981242, F, F, F, F, 1073742344]

set_option maxRecDepth 100000 in
def t382 : Nd :=
  (.n 0 67108864 (.l 1040236565 33046506) (.n 8 16384 (.l 941178381 132563442) (.n 0 512 (.n 8 8 (.l 33605141
 33438186) (.n 8 8192 (.l 33605141 33438186) (.n 8 4096 (.l 33605141 33438186) (.n 11 25167330 (.l 2014966285
 132517362) (.n 11 1147142144 (.l 941224461 1206259186) (.n 11 524288 (.l 2139222556 7867875) .r)))))) .r)))

set_option maxRecDepth 100000 in
theorem c382 : chk [D383, D281] D382 t382 = true := by decide +kernel

theorem g382 : Good D382 := fun a ha => chk_sound a [D383, D281] (refs_cons g383 (refs_cons g281 refs_nil)) t382 D382 c382 (by decide) ha

def D388 : List ℕ := [67109389, F, F, 31457288, 2080375354, F, F, 100712688, 32042, 2147482615, 2147481595, 2080378851, 2147475451, 2147483635, F, F, F, F, 2114437667, 133169135, 30933032, F, F, F, 29409504, 2049981242, F, F, F, F, 1073742344]

set_option maxRecDepth 100000 in
def t388 : Nd :=
  (.n 24 32768 (.l 33144844 2080378851) (.n 24 16384 (.l 33046540 2080378851) .r))

set_option maxRecDepth 100000 in
theorem c388 : chk [D382] D388 t388 = true := by decide +kernel

theorem g388 : Good D388 := fun a ha => chk_sound a [D382] (refs_cons g382 refs_nil) t388 D388 c388 (by decide) ha

def D387 : List ℕ := [67109389, F, F, 25165832, 2080375354, F, F, 100712688, 15658, 2147482615, 2147481595, 2113408995, 2147475451, 2147483635, F, F, F, F, 2114437667, 133169135, 30933032, F, F, F, 29409504, 2049981242, F, F, F, F, 1073742344]

set_option maxRecDepth 100000 in
def t387 : Nd :=
  (.n 11 1760 .r (.n 11 524288 (.n 24 32768 (.l 25264140 372772850) (.n 24 16384 (.l 25182220 372805618) .r))
 (.n 11 2080374787 .r .r)))

set_option maxRecDepth 100000 in
theorem c387 : chk [D388, D382, D353] D387 t387 = true := by decide +kernel

theorem g387 : Good D387 := fun a ha => chk_sound a [D388, D382, D353] (refs_cons g388 (refs_cons g382 (refs_cons g353 refs_nil))) t387 D387 c387 (by decide) ha

def D381 : List ℕ := [67109389, F, F, 25165832, 2080375354, F, F, 49376, 32042, 2147482615, 2147481595, 2113408995, 2147475451, 2147483635, F, F, F, F, 67617314, 133169135, 30933032, F, F, F, 29409504, 2046820890, F, F, F, F, 1073742344]

set_option maxRecDepth 100000 in
def t381 : Nd :=
  (.n 8 16384 (.n 0 512 (.l 941112845 132170226) (.n 24 64 .r (.n 24 128 .r (.n 13 1879056290 (.l 202981389
 1879064546) (.n 24 32 .r (.n 13 234881041 (.l 33144844 235159347) .r)))))) .r)

set_option maxRecDepth 100000 in
theorem c381 : chk [D382, D172, D387] D381 t381 = true := by decide +kernel

theorem g381 : Good D381 := fun a ha => chk_sound a [D382, D172, D387] (refs_cons g382 (refs_cons g172 (refs_cons g387 refs_nil))) t381 D381 c381 (by decide) ha

def D380 : List ℕ := [67109389, F, F, 25165832, 2080375354, F, F, 100712688, 32042, 2147482615, 2147481595, 2113408995, 2147475451, 2147483635, 2146911219, F, F, F, 2114404899, 267386863, 30933032, F, F, F, 264290528, 2047869498, F, F, F, F, 1074790920]

set_option maxRecDepth 100000 in
def t380 : Nd :=
  (.n 30 1048576 (.l 2117136532 29429547) (.n 25 1048576 (.l 36761748 1103171371) (.n 7 33554432 .r (.n 7 32768
 (.n 14 100663826 (.l 2113961494 1671401) (.n 14 268435456 (.l 1946189318 1671401) (.n 14 131072 (.l 100826646
 1671401) (.n 14 262144 (.l 100957718 1671401) (.n 14 134217728 (.l 2080407046 1671401) (.n 14 1073741824 (.l
 1073774086 259227889) (.n 14 536870912 (.l 1677753862 1671401) (.n 19 134217728 .r (.n 25 32 (.l 2014839311
 65257712) (.n 24 201326592 .r (.n 24 33554432 .r (.n 18 32 .r (.n 18 1 (.l 1980236318 167231713) (.n 14 65536
 (.l 2114420230 32538865) (.n 8 16384 (.l 2114469404 32522723) .r))))))))))))))) (.n 7 16384 (.n 18 1 (.l
 369623582 158843105) (.n 25 32 (.l 941097487 65061104) (.n 18 536870912 (.l 1174929950 569884897) (.n 18
 268435456 (.l 1174929950 838320353) (.n 18 1073741824 (.l 101188126 1106755809) (.n 18 134217728 (.l
 1980236318 166183137) (.n 24 100663296 .r (.n 24 134217728 .r (.n 19 134217728 .r (.n 4 32 (.l 1041776143
 31506672) (.n 18 33554432 (.l 2080899614 66568417) .r))))))))))) (.n 24 32768 (.l 33157132 1275461873) (.n 24
 16384 (.l 33157132 1275461873) (.n 19 134217728 .r (.n 24 134217728 .r (.n 24 67108864 .r (.n 24 33554432 .r
 .r)))))))))))

set_option maxRecDepth 100000 in
theorem c380 : chk [D38, D47, D35, D381, D387, D1, D48, D46, D382] D380 t380 = true := by decide +kernel

theorem g380 : Good D380 := fun a ha => chk_sound a [D38, D47, D35, D381, D387, D1, D48, D46, D382] (refs_cons g38 (refs_cons g47 (refs_cons g35 (refs_cons g381 (refs_cons g387 (refs_cons g1 (refs_cons g48 (refs_cons g46 (refs_cons g382 refs_nil))))))))) t380 D380 c380 (by decide) ha

def D391 : List ℕ := [517, F, F, 6291464, 2080375354, F, F, 100712688, 15658, 2147482615, 2147481595, 2147479543, 2147475451, 2147483635, F, F, F, F, 2114437667, 133169135, 30933032, F, F, F, 29360352, 2049981242, F, F, F, F, 1074790920]

set_option maxRecDepth 100000 in
def t391 : Nd :=
  (.n 8 8 (.l 234931733 33438186) (.n 8 8192 (.l 234931733 33438186) (.n 8 4096 (.l 234931733 33438186) (.n 11
 25167330 (.l 941224461 130420210) (.n 11 4194304 (.l 941224461 130420210) (.n 11 2097152 (.l 941224461
 132517362) (.n 11 524288 (.l 945943053 126750194) .r)))))))

set_option maxRecDepth 100000 in
theorem c391 : chk [D383] D391 t391 = true := by decide +kernel

theorem g391 : Good D391 := fun a ha => chk_sound a [D383] (refs_cons g383 refs_nil) t391 D391 c391 (by decide) ha

def D390 : List ℕ := [67109381, F, F, 6291464, 2080375354, F, F, 100712688, 32042, 2147482615, 2147481595, 2114064371, 2147475451, 2147483635, F, F, F, F, 2114437667, 133169135, 30933032, F, F, F, 29409504, 2049981242, F, F, F, F, 1074790920]

set_option maxRecDepth 100000 in
def t390 : Nd :=
  (.n 24 49152 (.l 33144844 2114064371) (.n 0 67108864 (.l 201506837 1912094698) (.n 8 16384 (.l 941112845
 132170226) .r)))

set_option maxRecDepth 100000 in
theorem c390 : chk [D391] D390 t390 = true := by decide +kernel

theorem g390 : Good D390 := fun a ha => chk_sound a [D391] (refs_cons g391 refs_nil) t390 D390 c390 (by decide) ha

def D389 : List ℕ := [67109389, F, F, 6291464, 2080375322, F, F, 49376, 32042, 2147482615, 2147481595, 2113408995, 2147475451, 2147483635, F, F, F, F, 2114437667, 133169135, 30933032, F, F, F, 29409504, 2049981242, F, F, F, F, 1074790920]

set_option maxRecDepth 100000 in
def t389 : Nd :=
  (.n 18 33 (.l 369623582 167231713) (.n 18 33554432 (.l 2080899614 59228385) (.n 18 134217728 (.l 1980236318
 159891681) (.n 18 536870912 (.l 1174929950 562544865) (.n 18 268435456 (.l 1174929950 830980321) (.n 18
 1073741824 (.l 101188126 1099415777) (.n 0 8 .r (.n 11 2097154019 (.n 11 16779235 (.n 30 1048576 (.l
 2117124116 29364195) (.n 30 8 (.l 2114322460 33034211) (.n 11 16778976 (.l 7864335 2139148016) .r))) .r) (.n
 30 8 (.l 2113978396 33034211) (.n 18 512 (.l 2113929246 33541857) (.n 18 67108864 (.l 33567007 2113916640) (.n
 0 67108864 (.l 201326621 1912590306) (.n 8 16384 (.l 941112845 132170226) (.n 8 2048 (.l 234894877 33540578)
 (.n 8 1024 (.l 1040187933 33541602) (.n 20 32 (.l 2113979925 1651178) (.n 30 512 (.l 2113979924 33108459) (.n
 11 8388608 (.l 2118041620 25169891) (.n 11 4194304 (.l 2126430228 4198371) (.n 24 224 .r (.n 11 2097152 (.l
 31047692 102764530) (.l 31571980 1576931))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c389 : chk [D281, D390, D391] D389 t389 = true := by decide +kernel

theorem g389 : Good D389 := fun a ha => chk_sound a [D281, D390, D391] (refs_cons g281 (refs_cons g390 (refs_cons g391 refs_nil))) t389 D389 c389 (by decide) ha

def D397 : List ℕ := [201375765, F, F, F, F, F, F, F, F, F, F, F, F, 472006643, F, F, F, F, F, F, 31047692, F, F, F, 301596650, F, F, F, F, F, F]

set_option maxRecDepth 100000 in
def t397 : Nd :=
  (.n 24 49152 (.l 31047692 472006643) (.l 201375765 301547498))

set_option maxRecDepth 100000 in
theorem c397 : chk [] D397 t397 = true := by decide +kernel

theorem g397 : Good D397 := fun a ha => chk_sound a [] refs_nil t397 D397 c397 (by decide) ha

def D398 : List ℕ := [201375765, F, F, F, 2080387870, F, F, 67354848, F, F, F, F, F, 168034016, F, F, F, F, 2114438115, F, 31047692, F, F, F, 33144840, 2050506526, F, F, F, F, 1110967068]

set_option maxRecDepth 100000 in
def t398 : Nd :=
  (.n 13 33554432 (.l 33144844 503332835) (.n 13 134217728 .r .r))

set_option maxRecDepth 100000 in
theorem c398 : chk [D397, D171] D398 t398 = true := by decide +kernel

theorem g398 : Good D398 := fun a ha => chk_sound a [D397, D171] (refs_cons g397 (refs_cons g171 refs_nil)) t398 D398 c398 (by decide) ha

def D396 : List ℕ := [201326597, 1206120498, F, 31571980, 2080387870, F, F, 67289312, F, F, F, F, F, 235405025, F, F, F, F, 2114438115, F, 31047692, F, F, F, 100171784, 2050506526, F, F, F, F, 1110967048]

set_option maxRecDepth 100000 in
def t396 : Nd :=
  (.n 24 67108864 .r (.n 13 67108865 .r (.n 13 262144 .r .r)))

set_option maxRecDepth 100000 in
theorem c396 : chk [D176, D397, D279, D398] D396 t396 = true := by decide +kernel

theorem g396 : Good D396 := fun a ha => chk_sound a [D176, D397, D279, D398] (refs_cons g176 (refs_cons g397 (refs_cons g279 (refs_cons g398 refs_nil)))) t396 D396 c396 (by decide) ha

def D399 : List ℕ := [201327621, 1206120498, F, F, 2089277494, F, F, 100712673, F, F, F, F, F, F, F, F, F, F, 134725761, F, F, F, F, F, 133726440, F, F, F, F, F, 2146963432]

set_option maxRecDepth 100000 in
def t399 : Nd :=
  (.n 4 1073741824 (.l 235396229 1895310138) (.n 4 536870912 (.l 235396229 1626874682) (.n 4 32 (.l 235396229
 1626874682) .r)))

set_option maxRecDepth 100000 in
theorem c399 : chk [D173] D399 t399 = true := by decide +kernel

theorem g399 : Good D399 := fun a ha => chk_sound a [D173] (refs_cons g173 refs_nil) t399 D399 c399 (by decide) ha

def D400 : List ℕ := [201326597, 258082, F, 31457292, 2080375614, F, F, 100712688, F, F, F, F, F, 61488, F, F, F, F, 2114437923, F, F, F, F, F, 133745704, 2050506558, F, F, F, F, 1076888328]

set_option maxRecDepth 100000 in
def t400 : Nd :=
  (.n 24 67108864 .r (.n 24 33554432 .r (.n 25 1879048994 (.l 202965005 1912667954) (.n 4 802 (.l 1041825805
 1073807154) (.n 24 32 .r (.n 13 16 .r (.n 18 35 (.l 2130182940 523491) (.n 18 33554432 (.l 2096106268
 34074851) .r))))))))

set_option maxRecDepth 100000 in
theorem c400 : chk [D176, D177, D274, D188] D400 t400 = true := by decide +kernel

theorem g400 : Good D400 := fun a ha => chk_sound a [D176, D177, D274, D188] (refs_cons g176 (refs_cons g177 (refs_cons g274 (refs_cons g188 refs_nil)))) t400 D400 c400 (by decide) ha

def D395 : List ℕ := [201326597, 12322, F, 31457292, 2080375606, F, F, 100712672, F, F, F, F, F, 235388449, F, F, F, F, 2114388771, F, 31047692, F, F, F, 133726216, 2050494266, F, F, F, F, 1076888328]

set_option maxRecDepth 100000 in
def t395 : Nd :=
  (.n 4 256 (.l 180500 2115583723) (.n 4 512 (.l 181780 2115582187) (.n 30 256 (.l 2128856468 1585707) (.n 30
 512 (.l 2128856724 1585195) (.n 13 131072 .r (.n 13 262144 .r (.n 18 100663296 (.n 4 1073741824 (.l 235396229
 1879581498) (.n 4 536870912 (.l 235396229 1611146042) (.n 4 32 (.l 235396229 1879581498) (.n 7 33554432 (.l
 478664726 1113063649) (.n 24 33554432 .r (.n 18 67108864 (.n 25 1073741824 .r (.n 25 536870912 .r (.n 25
 134217728 .r (.l 201834501 318246906)))) .r)))))) (.n 18 1 .r (.n 18 134217728 .r (.n 13 65536 (.l 202915853
 1879523298) (.n 13 32768 .r .r)))))))))))

set_option maxRecDepth 100000 in
theorem c395 : chk [D269, D279, D176, D396, D366, D399, D400, D179] D395 t395 = true := by decide +kernel

theorem g395 : Good D395 := fun a ha => chk_sound a [D269, D279, D176, D396, D366, D399, D400, D179] (refs_cons g269 (refs_cons g279 (refs_cons g176 (refs_cons g396 (refs_cons g366 (refs_cons g399 (refs_cons g400 (refs_cons g179 refs_nil)))))))) t395 D395 c395 (by decide) ha

def D401 : List ℕ := [201327365, 192546, F, 31457292, 2080375614, F, F, 100712688, F, F, F, F, F, 61488, F, F, F, F, 2114437923, F, F, F, F, F, 133745704, 2050506558, F, F, F, F, 1076888328]

set_option maxRecDepth 100000 in
def t401 : Nd :=
  (.n 0 256 (.l 538444045 535232242) (.n 0 512 (.l 1573389 2145910002) .r))

set_option maxRecDepth 100000 in
theorem c401 : chk [D400] D401 t401 = true := by decide +kernel

theorem g401 : Good D401 := fun a ha => chk_sound a [D400] (refs_cons g400 refs_nil) t401 D401 c401 (by decide) ha

def D394 : List ℕ := [67109645, 61474, F, 31457292, 2080375606, F, F, 100712688, F, F, F, F, F, 2114453299, F, F, F, F, 2114388771, F, 31047724, F, F, F, 133742632, 2050494266, F, F, F, F, 1074791176]

set_option maxRecDepth 100000 in
def t394 : Nd :=
  (.n 13 2114428707 (.n 24 16384 (.l 33046540 2114437107) (.n 20 32 (.n 0 67108864 (.l 201375765 1881083882) (.n
 13 2114424866 (.l 1576717 2145906930) (.n 30 1048576 (.l 2117124116 29376483) (.n 30 8 (.l 2113978396
 33046499) (.n 1 12288 (.l 2113980308 33501227) (.l 941113229 1205911602)))))) (.n 0 8 (.n 13 1073741824 (.l
 234930205 1879064546) (.n 13 536870912 (.l 33603613 1879064546) (.n 1 32768 (.l 1669133 2139521266) (.n 1
 16384 (.l 2014853261 126074930) (.n 30 256 (.l 2114176404 33305131) (.n 30 512 (.l 2114176660 33304619)
 .r)))))) (.n 0 67108864 (.n 13 1610620706 .r (.n 24 32 .r (.n 13 268435456 .r (.n 7 16 (.l 133808142
 134349041) (.n 1 4096 .r (.n 1 8192 .r (.n 4 34 (.l 236468365 245810) (.n 25 34 (.l 202899469 1915207922) (.n
 24 33554432 .r (.n 7 33554432 (.l 1710880782 167772385) .r)))))))))) (.n 13 65536 (.l 1574669 503838962) (.n
 13 33554432 (.l 1640205 503773426) (.n 13 32768 .r .r))))))) (.n 0 8 (.l 1572877 535297842) .r))

set_option maxRecDepth 100000 in
theorem c394 : chk [D66, D279, D177, D395, D176, D396, D401] D394 t394 = true := by decide +kernel

theorem g394 : Good D394 := fun a ha => chk_sound a [D66, D279, D177, D395, D176, D396, D401] (refs_cons g66 (refs_cons g279 (refs_cons g177 (refs_cons g395 (refs_cons g176 (refs_cons g396 (refs_cons g401 refs_nil))))))) t394 D394 c394 (by decide) ha

def D393 : List ℕ := [67109645, 12322, F, 31457292, 2080375614, F, F, 100712688, F, F, F, F, F, 2147483635, F, F, F, F, 2114388771, F, 31047724, F, F, F, 267960552, 2050494266, F, F, F, F, 1073742600]

set_option maxRecDepth 100000 in
def t393 : Nd :=
  (.n 30 256 (.l 2113979796 33501739) (.n 30 512 (.l 2113980052 33501227) (.n 13 7394 (.l 2114453532 16354) (.n
 13 1073741824 (.l 202900237 1879063778) (.n 13 536870912 (.l 202900237 1879063778) (.n 13 1048576 (.l
 2139095068 7880675) (.n 13 524288 (.l 2139095068 7880675) (.n 0 8 .r (.n 13 4194304 .r (.n 13 2097152 (.l
 2114650140 7356195) (.n 13 16777216 .r (.n 13 8388608 .r (.n 24 64 .r (.n 24 128 .r (.n 24 32 .r (.n 13 16 (.l
 2147074060 16179) (.n 4 8 (.l 524316 2115502051) (.n 24 134217728 .r .r))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c393 : chk [D66, D24, D29, D30, D177, D1, D394] D393 t393 = true := by decide +kernel

theorem g393 : Good D393 := fun a ha => chk_sound a [D66, D24, D29, D30, D177, D1, D394] (refs_cons g66 (refs_cons g24 (refs_cons g29 (refs_cons g30 (refs_cons g177 (refs_cons g1 (refs_cons g394 refs_nil))))))) t393 D393 c393 (by decide) ha

def D392 : List ℕ := [67109645, 61474, F, 29360136, 2080375614, F, F, 100712688, F, F, F, F, F, 2147483635, F, F, F, F, 2114388771, F, 31047724, F, F, F, 267960552, 2048397114, F, F, F, F, 1074791176]

set_option maxRecDepth 100000 in
def t392 : Nd :=
  (.n 25 1048576 (.l 36749460 1103118123) (.n 30 1048576 (.l 2117124244 29376299) (.n 1 8192 .r (.n 1 4096 .r
 (.n 0 8 (.l 941112461 1176748082) (.n 0 256 (.l 1587597 2116075570) (.n 0 512 (.l 1587853 2116075570) (.n 25
 34 (.l 1008205837 1122222322) (.n 24 64 .r (.n 24 128 .r (.n 24 134217728 .r (.n 24 33554432 .r (.n 24
 67108864 .r (.n 4 268435490 (.l 1847147533 268484658) (.n 20 32 (.l 201375765 1880690666) (.n 7 33554432 (.l
 2080963358 59769057) (.n 24 32 .r (.n 18 34 (.l 2114468636 1556643) (.n 18 67108864 (.l 2047360796 67616802)
 (.n 13 1879056162 .r (.n 13 235274240 (.l 33144844 2114338611) (.n 7 67108864 (.l 33419276 234881249) (.n 18
 33554432 (.l 2080915228 35110947) (.n 7 16 (.l 33554188 33554673) (.n 18 1073741824 (.l 503316510 1107280097)
 (.n 18 536870912 (.l 100663326 545243361) (.n 18 268435456 (.l 100663326 805814497) (.n 13 1 .r
 .r))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c392 : chk [D393, D177, D1, D176, D278, D397, D367] D392 t392 = true := by decide +kernel

theorem g392 : Good D392 := fun a ha => chk_sound a [D393, D177, D1, D176, D278, D397, D367] (refs_cons g393 (refs_cons g177 (refs_cons g1 (refs_cons g176 (refs_cons g278 (refs_cons g397 (refs_cons g367 refs_nil))))))) t392 D392 c392 (by decide) ha

def D402 : List ℕ := [2080424733, 503902450, F, 6291468, F, F, F, 2114519024, F, F, F, F, F, 536816, F, F, F, F, F, F, F, F, F, F, 133746666, F, F, F, F, F, 2146452236]

set_option maxRecDepth 100000 in
def t402 : Nd :=
  (.n 0 8 (.l 6291469 529530866) (.n 0 256 (.l 7340301 503902450) (.n 0 512 (.l 7340557 503902450) .r)))

set_option maxRecDepth 100000 in
theorem c402 : chk [D274] D402 t402 = true := by decide +kernel

theorem g402 : Good D402 := fun a ha => chk_sound a [D274] (refs_cons g274 refs_nil) t402 D402 c402 (by decide) ha

def D290 : List ℕ := [67175181, 239074874, F, 266453228, 2081948474, F, 1608434547, 100712688, 2147483131, 2147482615, 2147481595, 2147479543, 2147475451, 2147483635, 2146911219, 2115960811, F, F, 2114192163, 266913251, 265339120, 262193377, 256950516, 245416161, 264290528, 2048394042, 1981293341, F, F, F, 1075315464]

set_option maxRecDepth 100000 in
def t290 : Nd :=
  (.n 3 234881248 (.n 0 65536 (.l 1612443669 503320554) (.n 4 524288 (.l 782356 1853100011) (.n 4 1073741824 .r
 (.n 4 536870912 .r (.n 0 67108864 .r (.n 1 134217728 (.l 1644298141 402653218) (.n 1 67108864 (.l 2054815629
 67108898) (.n 1 33554432 (.l 2021261197 100663330) (.n 1 2342928 (.l 1588109 1713618994) (.n 1 262144 (.l
 135921549 1206255666) (.n 18 256 (.l 508292 1618492971) (.n 30 256 (.l 2113978644 33505003) (.n 8 226 (.l
 2117845532 482) (.n 8 1 (.l 2117845660 4194595) (.n 8 4194304 (.l 2117845660 4194595) (.n 8 16777216 (.l
 2117845660 16777507) (.n 8 8388608 (.l 2117845660 25166115) (.n 0 256 .r (.n 8 100663312 (.l 947503757
 1174405426) (.n 8 268435456 (.l 538525197 535216626) (.n 8 1073741824 (.l 538525197 1608958450) (.n 8
 536870912 (.l 1654285 2145829362) (.n 8 2097152 .r (.n 8 131072 (.l 538525197 535216626) (.n 8 262144 (.l
 2021245581 100925746) (.n 8 65536 (.l 538459661 535282162) (.n 8 32768 (.l 538525197 535216626) (.n 8 16384
 (.l 7864973 1711325490) (.n 8 134217728 (.l 1652162189 402653474) (.n 4 512 (.n 8 8 (.l 247444 1618753835) (.n
 7 33554432 .r (.n 7 67108864 .r .r))) (.n 19 29360353 (.n 25 1048576 (.l 36945940 1640501227) (.n 30 1048576
 (.l 2117320724 29888491) (.n 8 1048576 .r (.n 9 16388 (.n 30 512 (.l 2113978900 2047467) (.n 10 994 .r (.n 10
 1 .r (.n 10 1048576 .r (.n 10 4194304 .r (.n 10 2097152 .r (.n 10 16777216 .r (.n 10 8388608 .r (.n 11 2018
 (.l 2114453532 4066) (.n 11 1048576 .r (.n 11 4194304 .r (.n 11 2097152 .r (.n 11 16777216 (.l 2117599260
 29364195) (.n 11 8388608 (.l 2117599260 29364195) (.n 0 512 (.n 8 524288 .r (.l 1612235285 503332330)) (.n 10
 1073741824 .r (.n 11 1073741824 (.l 544813069 1602670578) .r))))))))))))))))) (.n 9 64 .r (.n 9 128 .r (.n 9
 32768 .r (.n 9 65536 .r (.n 9 393216 (.n 0 8 .r .r) (.n 3 134217728 .r (.n 10 2128659184 (.n 0 8 (.l 1652749
 2129053682) (.n 8 8 (.l 2015100437 100663786) (.n 8 8192 (.l 2015092245 100671978) (.n 8 4096 (.l 2015086101
 100676074) (.n 8 2048 (.l 2015098389 100665834) (.n 10 736 .r .r)))))) (.n 10 131072 .r (.n 10 16777216 .r (.n
 10 65536 .r (.n 9 33554448 (.n 0 8 (.l 7994509 2114323250) .r) (.n 9 2097152 .r (.n 9 12582912 (.n 3 64 (.l
 114764 32506787) (.n 3 128 (.l 114828 32506659) (.n 30 524296 (.l 2114568220 32506851) .r))) (.n 9 16777216
 (.n 3 64 (.l 114764 24118179) (.n 3 128 (.l 114828 24118051) .r)) (.n 9 1048576 .r (.n 9 67108864 (.n 0 8 .r
 .r) (.n 3 67109088 (.n 10 1048579 .r (.n 10 524288 (.n 3 64 (.l 129228 2017330995) (.n 3 128 (.l 129164
 2017330995) (.n 30 8 (.l 2116286620 1574691) (.n 0 8 (.n 13 130080754 .r (.n 13 131072 .r (.n 13 65536 .r (.n
 13 262144 .r (.n 13 268435456 .r (.n 13 1073741824 .r (.n 13 536870912 .r (.n 13 134217728 .r (.n 30 524288 .r
 .r))))))))) (.n 8 8 .r (.n 8 2048 (.l 168883861 1946159402) (.n 8 8192 .r (.n 8 4096 .r (.n 30 524288 .r (.l
 2114007580 7865827)))))))))) (.n 11 2112882659 (.n 9 134217728 .r (.n 9 268435456 .r (.n 9 536870912 .r (.n 9
 1073741824 .r (.n 3 224 (.n 30 524288 (.l 2117860372 1003) (.n 7 67108864 .r (.n 24 134217728 .r (.n 24
 67108864 (.l 1979267598 168214769) (.n 7 33554432 .r (.n 24 33554432 .r (.n 8 524288 .r (.n 0 512 (.n 9 524289
 (.l 2115748373 15850) (.n 8 8 (.l 259605 2080637418) (.n 13 32513507 (.l 2114175516 33045987) (.n 3 64 (.l 76
 2147483571) (.n 3 128 (.l 140 2147483443) (.n 8 2048 (.l 2014901781 101059050) (.n 8 8192 (.l 2014893589
 101067242) (.n 8 4096 (.l 2014889493 101071338) (.n 9 4096 (.l 242995861 1879321898) (.n 9 8192 (.l 243004053
 1879313706) (.n 11 98567650 (.l 2014917133 132566514) (.n 9 2048 (.l 2122042005 275754) (.n 24 49152 .r
 .r))))))))))))) (.n 11 1073743842 .r (.n 11 805306368 .r (.n 11 67108864 .r (.n 11 134217728 .r .r))))))))))))
 .r))))) .r))) .r))))))))))))))))))))) (.n 9 1103102435 (.n 9 128 .r (.n 3 128 (.l 65676 1608434547) (.n 9 64
 .r (.n 3 64 (.l 114764 1507722163) (.n 9 16777216 .r (.n 9 8388608 (.n 30 524296 (.l 2114665500 25166627) .r)
 (.n 9 4194304 (.n 30 524296 (.l 2114665500 4195107) .r) (.n 24 16384 (.l 33144972 1073742627) (.n 24 32768 (.l
 33144972 1073742627) (.n 7 100663296 .r (.n 24 134217728 .r (.n 24 67108864 .r (.n 24 33554432 .r (.n 30
 1048576 .r (.n 30 524288 .r (.n 8 1048576 .r (.n 8 524288 .r (.n 0 512 (.n 9 1 .r .r) (.n 9 1073742114 (.l
 34324509 1073742818) .r))))))))))))))))))) (.n 9 2097152 .r (.n 9 1048576 .r
 .r)))))))))))))))))))))))))))))))))) (.n 3 31457280 (.n 4 524288 (.l 782484 1643384619) (.n 30 524288 (.l
 2114502804 32980779) (.n 26 524288 (.l 101236884 1240940331) (.n 25 524288 (.l 34128020 1308049195) (.n 0
 65536 (.n 18 1 (.l 25686149 1714949946) (.n 18 536870912 (.l 805826693 1177030458) (.n 18 268435456 (.l
 805826693 1177030458) (.n 18 134217728 (.l 151515269 1714949946) (.n 18 1073741824 (.l 1074262149 371724090)
 (.n 18 33554432 (.l 34062469 2113421114) (.n 13 100671474 (.l 2014904333 100679666) (.n 24 224 (.l 235126805
 1912356842) (.n 24 67108864 (.l 33800213 2113683434) (.n 24 134217728 .r (.n 24 33554432 (.l 245781
 2147237866) .r))))))))))) (.n 1 235339792 (.n 0 520 (.l 538475149 1577517106) (.n 0 256 (.l 538474893
 1577517106) (.n 19 64 (.l 553164 242679859) (.n 19 128 (.l 553100 242679859) (.n 20 64 .r (.n 20 128 .r (.n 20
 16384 (.l 1604620 2120712243) (.n 24 64 (.l 33059020 235339827) (.n 24 128 (.l 33058956 235339827) (.n 24
 16384 (.l 33061900 2114420787) (.n 13 8162 (.l 2114650141 16354) (.n 13 1073741824 (.l 1040908317 1073757986)
 (.n 13 536870912 (.l 235601949 1610628898) (.n 13 268435456 (.l 1846214685 268451618) (.n 19 32 (.l 2115235861
 528170) (.n 20 32 (.l 234930197 270483434) (.n 24 32 (.l 234930197 301940714) (.n 1 16 (.l 2147073804 393267)
 (.n 4 512 (.l 25228948 243206187) (.n 4 256 (.l 25227668 243207723) (.n 1 131072 (.l 2147073804 393267) (.n 1
 262144 (.l 2147073804 393267) (.n 7 16 (.l 536474382 131313) (.n 15 131072 (.n 18 256 (.l 457988 2120286267)
 (.n 18 512 (.l 458244 2120286267) (.n 4 1048584 (.l 3194908 2143748323) (.n 20 33587216 (.n 26 1048576 (.l
 102299796 165741355) (.n 13 100663313 .r (.n 18 67108865 .r (.n 24 134217728 .r (.n 18 2013265954 (.n 26 8 (.l
 100663324 2046820323) (.n 4 1879048226 .r (.n 1 33554432 .r (.n 1 67108864 .r (.n 26 1 (.l 67124765
 2013774050) (.n 30 768 (.l 1981872020 135858219) (.n 1 134217728 .r (.n 18 268435490 (.l 201900053 1879507170)
 .r)))))))) .r))))) .r)))) (.n 15 262144 (.n 24 32768 (.l 33353868 235077683) .r) (.n 15 8 .r (.n 15 1073741824
 .r (.n 15 536870912 .r (.n 15 268435456 .r (.n 4 1048576 (.n 18 201326593 (.l 206041221 28312378) (.n 18
 536870912 (.l 738717829 32506682) (.n 18 268435456 (.l 1007153285 32506682) (.n 18 33554432 (.l 235401349
 300942138) (.n 19 234881024 (.l 11792532 1313607467) (.n 13 458752 (.l 11583644 1078411043) (.n 20 32784 (.l
 1634452 501285675) (.n 19 16777217 (.l 3194900 433012715) (.n 3 29360128 (.l 3731604 499188523) (.n 20 8388608
 .r (.n 20 16777216 .r (.n 1 134217728 .r (.n 20 134217728 .r (.n 24 134217728 .r (.n 7 33554432 (.l 3731484
 1644167393) (.n 7 67108864 .r (.n 20 67108864 .r (.n 19 4194304 (.l 3194900 30359531) .r)))))))))))))))))) (.n
 20 33587216 (.n 25 1048576 (.l 35385364 2111835947) (.n 30 1048576 (.l 2115563668 31523627) (.n 18 67108865 .r
 (.n 15 67108865 (.n 4 10 (.l 235991173 15401786) (.n 4 536870912 .r (.n 4 1073741824 .r (.n 1 134217728 .r (.n
 24 134217728 .r (.n 4 32 .r (.n 1 33554432 .r (.n 25 810 (.l 201375749 302989306) (.n 30 512 (.l 2061694612
 68749355) (.n 18 34 (.l 2046820636 67567842) (.n 30 256 (.l 2046882196 75042347) (.n 1 67108864 .r (.n 15
 67108864 (.l 2147022988 196659) .r))))))))))))) (.n 4 536870912 .r (.n 4 1073741824 .r (.n 1 65536 (.n 15
 167772160 (.l 2147008268 196659) (.n 30 512 (.l 2128672404 1640491) (.n 30 256 (.l 2128671124 1642027) (.n 24
 134217728 .r (.n 4 34 (.l 2081978509 196658) (.n 18 34 (.l 201375765 268894434) .r)))))) .r)))))))
 .r))))))))))))))))))))))))))))))) (.n 4 1048576 (.n 20 49168 (.l 1306772 1642336043) (.n 20 64 .r (.n 20 128
 .r (.n 3 29360128 (.l 3928212 2042892075) (.n 20 8388608 (.l 9695380 2019823403) (.n 20 16777216 (.l 18083988
 2019823403) (.n 7 33554432 (.l 3194900 2143289569) (.n 7 67108864 (.l 3194900 2143289569) .r)))))))) (.n 20
 33603600 .r (.n 20 128 .r (.n 20 201326592 .r (.n 20 64 .r (.n 1 3673608 (.n 4 256 (.l 258452 2021396011) (.n
 25 256 (.l 33800596 2021408299) (.n 26 256 (.l 100909460 2021408299) (.n 30 256 (.l 2113978644 33505003) (.n
 18 256 (.l 520580 1106775595) (.n 8 226 (.l 2117336604 482) (.n 8 1 (.l 2117336732 291) (.n 8 4194304 (.l
 2117336732 4194595) (.n 8 16777216 (.l 2117336732 16777507) (.n 8 8388608 (.l 2117336732 25166115) (.n 0 256
 (.n 18 134217729 (.l 134738309 1190661690) (.n 18 536870912 (.l 671609221 1459097146) (.n 18 268435456 (.l
 805826949 1190661690) (.n 18 1073741824 (.l 1208480133 116919866) (.n 18 33554432 (.l 34062725 2096643642) (.n
 1 2097152 (.l 135921037 1189478450) (.n 20 32 (.l 49429 2115976938) (.n 24 224 (.l 33603861 2113879786) (.n 24
 67108864 (.l 33603861 2113879786) (.n 24 33554432 (.l 49429 2147434218) (.n 24 134217728 .r (.n 13 8162 .r (.n
 13 1073741824 .r (.n 13 268435456 .r (.n 13 536870912 .r (.n 13 67108864 .r (.n 13 33554432 .r (.n 13
 134217728 .r (.n 13 1 .r (.n 13 16 .r (.n 1 3584 (.l 2046820637 100662818) (.n 13 2097152 .r (.n 13 524288 .r
 (.n 25 512 (.l 33736212 2113746987) (.n 30 512 (.l 2139158420 8325163) (.n 7 33554432 .r (.n 7 67108864 .r (.n
 25 32 (.l 2113879823 33603824) (.n 7 16 (.l 33159436 235274481) (.n 13 1048576 .r
 .r)))))))))))))))))))))))))))))) (.n 8 268435456 (.l 241434269 1879048482) (.n 8 1073741824 (.l 241434269
 1879048482) (.n 8 536870912 (.l 241434269 1879048482) (.n 8 239042576 (.n 0 8 (.n 8 134217728 (.l 538523661
 535216626) (.n 8 67108864 (.l 538523661 535216626) (.n 8 33554432 (.l 538523661 535216626) (.n 8 16 (.l
 538523661 535216626) (.n 13 100671202 (.l 134266909 369115106) (.n 13 134217728 (.l 33603613 402669538) (.n 13
 1073741824 (.l 234930205 1342193634) (.n 13 536870912 (.l 33603613 1879064546) (.n 13 2097168 (.l 135905293
 400965618) (.n 13 25165824 .r (.n 13 131072 (.l 135905293 400965618) (.n 13 65536 (.l 135806989 383991794) (.n
 13 262144 (.l 135905293 400965618) (.n 13 32768 (.l 135806989 400801778) (.n 13 16384 (.l 135790605 400621554)
 (.n 8 229376 (.l 538458125 535282162) (.n 30 512 (.l 2113994260 8258027) (.n 13 4194305 .r
 .r)))))))))))))))))) (.n 0 512 .r (.n 20 32 (.l 234930197 270480362) (.n 24 224 (.l 234930197 301937642) (.n 7
 16 (.l 536473614 241) (.n 8 16 (.l 2147089932 393523) (.n 8 262144 (.l 2147089932 393523) (.n 8 524288 (.l
 2146565644 917811) (.n 8 2097152 (.l 2144992780 2490675) (.n 24 16384 (.l 31489036 2115207475) (.n 4 512 .r
 (.n 4 2 .r (.n 4 268435456 (.n 18 771751937 (.l 772272261 1374162746) .r) (.n 4 1073741824 .r (.n 4 536870912
 .r (.n 7 67108864 .r (.n 24 134217728 .r (.n 24 67108864 .r (.n 25 32 (.l 202899471 33800432) (.n 18 33554432
 (.n 4 134217728 (.l 403193118 35111137) (.n 4 67108864 (.l 67648798 169328865) (.l 235401349 1642598202))) (.n
 18 67108865 (.n 4 32 (.l 235401349 1642598202) (.n 8 33554432 (.l 2084044316 33554723) (.n 25 522 (.l
 201834501 37225466) (.n 7 33554432 .r (.n 24 33554432 .r (.n 25 1048576 (.l 36700188 231194849) (.n 8
 134217728 (.l 33402892 503448050) (.n 30 512 (.l 2047361564 74940899) (.n 8 1048576 (.l 31830028 35258867) (.l
 2058910748 71795171)))))))))) (.n 18 939524096 (.n 4 8 (.l 1007153285 1105727290) (.n 4 67108864 (.l
 1141391134 973586657) (.n 4 32 (.l 1007153285 1105727290) (.n 30 1048576 (.l 2146955396 528187) (.n 8 1048576
 (.l 2122838556 7340515) (.n 8 67108864 (.l 2013934108 100663778) (.n 18 536870912 (.l 402653214 603963617) (.n
 8 33554432 (.l 2014196252 100663778) (.n 26 1048584 (.l 103809052 432521699) (.n 26 1 (.l 68956173 404996594)
 (.n 24 33554432 .r (.n 8 134217728 (.l 33533964 503316978) (.n 18 268435456 (.l 1846551069 268943842) (.l
 1988108828 159367651)))))))))))))) (.n 13 262144 (.l 1041760269 1074265890) (.n 13 131072 (.l 1041760269
 1074265890) (.n 13 65536 (.l 1041760269 1074265890) (.n 13 32768 (.l 1041760269 1074265890) (.n 13 16384 (.l
 1041760269 1074265890) .r))))))))))))))))))))))))))) (.n 11 2113406947 (.n 3 16777216 .r (.n 3 8388608 .r (.n
 7 33554432 .r (.n 24 33554432 .r (.n 19 134217728 .r (.n 24 134217728 .r (.n 7 67108864 .r (.n 4 32 (.l
 2147434255 49392) (.n 24 67108864 (.l 2113486350 33997041) (.n 7 32768 .r (.n 7 16384 .r (.n 18 512 (.l 509444
 261634297) (.n 18 268435456 (.l 1879569926 265816313) (.n 18 1073741824 (.l 1879569926 264767737) (.n 18
 536870912 (.l 1611134470 266864889) (.n 18 134217728 (.l 2013787654 66586873) (.n 18 100663296 (.l 2114450950
 30935289) (.n 18 1 (.l 507911 2146975480) (.n 8 16384 (.l 1008221709 508386) (.n 24 32768 (.l 33157644 393457)
 (.n 24 16384 (.l 33157644 393457) (.n 0 67108864 (.l 234930197 1912082410) (.n 0 512 .r
 .r))))))))))))))))))))))) (.n 0 8 .r (.n 19 134217728 .r (.n 24 134217728 .r .r))))))))))))))))))) (.n 3
 16777216 .r (.n 3 8388608 .r (.n 24 134217728 .r (.n 4 8 (.n 13 2147475427 (.l 28 2147483619) .r) (.n 13
 2146951091 (.n 13 2143805235 (.n 13 2139610931 (.n 13 2114445107 (.n 24 64 (.l 33030220 2114453427) (.n 24 128
 (.l 33030284 2114453299) .r)) .r) .r) (.n 30 8 (.l 2113978396 33046499) (.n 0 8 (.n 1 32768 (.l 2014869645
 132350002) (.n 18 100663330 (.l 134217757 2013265890) (.n 1 16384 (.l 2015115405 132366386) (.n 18 512 (.l
 509572 2146971707) (.n 18 256 (.l 509316 2146972219) (.n 30 256 (.l 2114176404 33305131) (.n 30 512 (.l
 2114176660 33304619) (.n 7 32768 (.l 100679710 2021621985) (.n 7 16384 (.l 100663326 2021638369) (.n 18
 1073741824 (.l 1074265094 1067974905) (.n 18 536870912 (.l 1611136006 262668537) (.n 18 1 (.l 507911
 2117599472) (.l 536870941 536870882))))))))))))) (.n 13 1048576 .r (.n 0 256 (.l 538444045 535232242) (.n 0
 512 (.l 1573389 2145910002) (.n 20 32 (.l 201375765 270077930) (.n 24 100663296 (.l 2144862988 2161907)
 .r)))))))) .r))))))))))))))))) .r))

set_option maxRecDepth 100000 in
theorem c290 : chk [D291, D70, D296, D292, D38, D37, D106, D300, D301, D311, D312, D315, D131, D316, D342, D343, D344, D308, D44, D199, D345, D332, D346, D348, D349, D350, D309, D232, D194, D298, D299, D295, D297, D294, D327, D351, D284, D1, D35, D239, D326, D352, D313, D353, D45, D293, D241, D325, D354, D288, D359, D361, D6, D362, D363, D75, D167, D364, D368, D369, D7, D375, D371, D372, D175, D370, D104, D376, D101, D252, D102, D374, D148, D28, D66, D289, D132, D377, D378, D34, D379, D380, D46, D389, D391, D281, D384, D392, D402, D394, D23, D278, D397, D13] D290 t290 = true := by decide +kernel

theorem g290 : Good D290 := fun a ha => chk_sound a [D291, D70, D296, D292, D38, D37, D106, D300, D301, D311, D312, D315, D131, D316, D342, D343, D344, D308, D44, D199, D345, D332, D346, D348, D349, D350, D309, D232, D194, D298, D299, D295, D297, D294, D327, D351, D284, D1, D35, D239, D326, D352, D313, D353, D45, D293, D241, D325, D354, D288, D359, D361, D6, D362, D363, D75, D167, D364, D368, D369, D7, D375, D371, D372, D175, D370, D104, D376, D101, D252, D102, D374, D148, D28, D66, D289, D132, D377, D378, D34, D379, D380, D46, D389, D391, D281, D384, D392, D402, D394, D23, D278, D397, D13] (refs_cons g291 (refs_cons g70 (refs_cons g296 (refs_cons g292 (refs_cons g38 (refs_cons g37 (refs_cons g106 (refs_cons g300 (refs_cons g301 (refs_cons g311 (refs_cons g312 (refs_cons g315 (refs_cons g131 (refs_cons g316 (refs_cons g342 (refs_cons g343 (refs_cons g344 (refs_cons g308 (refs_cons g44 (refs_cons g199 (refs_cons g345 (refs_cons g332 (refs_cons g346 (refs_cons g348 (refs_cons g349 (refs_cons g350 (refs_cons g309 (refs_cons g232 (refs_cons g194 (refs_cons g298 (refs_cons g299 (refs_cons g295 (refs_cons g297 (refs_cons g294 (refs_cons g327 (refs_cons g351 (refs_cons g284 (refs_cons g1 (refs_cons g35 (refs_cons g239 (refs_cons g326 (refs_cons g352 (refs_cons g313 (refs_cons g353 (refs_cons g45 (refs_cons g293 (refs_cons g241 (refs_cons g325 (refs_cons g354 (refs_cons g288 (refs_cons g359 (refs_cons g361 (refs_cons g6 (refs_cons g362 (refs_cons g363 (refs_cons g75 (refs_cons g167 (refs_cons g364 (refs_cons g368 (refs_cons g369 (refs_cons g7 (refs_cons g375 (refs_cons g371 (refs_cons g372 (refs_cons g175 (refs_cons g370 (refs_cons g104 (refs_cons g376 (refs_cons g101 (refs_cons g252 (refs_cons g102 (refs_cons g374 (refs_cons g148 (refs_cons g28 (refs_cons g66 (refs_cons g289 (refs_cons g132 (refs_cons g377 (refs_cons g378 (refs_cons g34 (refs_cons g379 (refs_cons g380 (refs_cons g46 (refs_cons g389 (refs_cons g391 (refs_cons g281 (refs_cons g384 (refs_cons g392 (refs_cons g402 (refs_cons g394 (refs_cons g23 (refs_cons g278 (refs_cons g397 (refs_cons g13 refs_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) t290 D290 c290 (by decide) ha

def D108 : List ℕ := [67207949, 239074874, F, 267436265, 2081948474, F, 130204531, 100712688, 2147483131, 2147482615, 2147481595, 2147479543, 2147475451, 2147483635, 2147435507, 2147418091, F, F, 2147222307, 266911969, 265339120, 262193377, 256950512, 245416161, 251707616, 2048394042, 1981285149, F, F, F, 1075315464]

set_option maxRecDepth 100000 in
def t108 : Nd :=
  (.n 3 1048577 (.n 4 524288 (.l 782484 1617956651) (.n 25 524288 (.l 34324628 1618231083) (.n 26 524288 (.l
 101236884 1240940331) (.n 30 524288 (.l 2114502804 32980779) (.n 3 1 (.n 4 1048576 (.l 3403924 1614810923) (.n
 25 1048576 (.l 36958356 1614810923) (.n 26 1048576 (.l 103858324 1237794603) (.n 30 1048576 (.l 2117124244
 29835051) (.n 1 3670016 (.l 2114191260 7864355) (.n 0 32768 (.n 18 134217729 (.l 164098181 372772666) (.n 18
 1048576 (.l 139980933 1713901370) (.n 18 524288 (.l 140505221 1713377082) (.n 18 4194304 .r (.n 18 2097152 (.l
 141029509 1711804218) (.n 18 16777216 .r (.n 18 8388608 .r (.n 18 536870912 (.l 805826693 1189613370) (.n 18
 1073741824 (.l 1879568517 115871546) (.n 18 268435456 (.l 805826693 1189613370) (.n 18 33554432 (.l 34062469
 2083012410) (.n 13 402661346 (.l 1644920861 402669538) (.n 13 1073741824 (.l 1040941085 1073757986) (.n 13
 536870912 (.l 235634717 1610628898) (.n 13 67108864 (.l 35356701 469778210) (.n 13 33554432 (.l 1802269
 503332642) (.n 13 262144 (.l 1687565 535183346) (.n 13 33030160 (.l 98317 536362994) .r)))))))))))))))))) (.n
 0 65536 (.n 18 134217729 (.l 138932357 372772666) (.n 18 1048576 .r (.n 18 524288 .r (.n 18 4194304 .r (.n 18
 2097152 .r (.n 18 16777216 .r (.n 18 8388608 .r (.n 18 536870912 (.l 805826693 1189613370) (.n 18 1073741824
 (.l 1879568517 115871546) (.n 18 268435456 (.l 805826693 1189613370) (.n 18 33554432 (.l 34062469 2083012410)
 (.n 1 100712464 (.l 1652877 1981857842) (.n 1 134217728 (.l 34290717 2013265954) (.n 30 256 (.l 2113978772
 8338987) (.n 8 67109090 .r (.n 8 1073741824 (.l 1040923677 1073742114) (.n 8 536870912 (.l 235617309
 1610613026) (.n 8 268435456 (.l 235617309 1879048482) (.n 8 134217728 (.l 34290717 2013266210) (.n 8 33554432
 .r (.n 8 16777216 .r (.n 8 8388608 .r (.n 8 16 .r (.n 8 131072 .r (.n 8 262144 .r (.n 8 32768 .r (.n 8 16384
 .r (.n 13 8162 (.l 2114650141 16354) (.n 13 1073741824 (.l 1040908317 1073757986) (.n 13 536870912 (.l
 235601949 1610628898) (.n 13 268435456 (.l 1846214685 268451618) (.n 13 134217728 (.l 1644888093 402669346)
 (.n 13 67108864 (.l 35323933 469778210) (.n 13 262144 (.l 135905293 371474418) (.n 13 33554432 (.l 1769501
 503332642) (.n 13 16 (.l 136298509 371212274) (.n 13 2097152 .r (.n 13 1048576 .r (.n 13 524288 .r (.n 13
 8388608 .r (.n 13 4194304 .r (.n 13 16777216 .r .r)))))))))))))))))))))))))))))))))))))))))) (.n 15 524288 (.n
 7 32768 (.l 115375134 18383073) (.n 7 16384 (.l 100678686 33079521) (.l 33094663 2114388984))) (.n 18 524288
 .r (.n 15 1048576 (.n 7 32768 (.l 115375134 1081569) (.n 7 16384 (.l 101202974 141607137) (.l 33094663
 2114388984))) (.n 18 1048576 .r (.n 15 2097152 .r (.n 18 2097152 .r (.n 15 4194304 .r (.n 18 4194304 .r (.n 15
 8388608 .r (.n 18 8388608 .r (.n 15 16777216 .r (.n 18 16777216 .r (.n 19 134217728 .r (.n 24 134217728 .r (.n
 4 8 (.n 1 134217728 (.l 3932060 2013265954) (.n 1 33554432 (.l 129948 1174405154) (.n 1 67108864 (.l 3931292
 2080374818) (.n 7 33554432 .r (.n 24 100663296 .r (.n 13 402661347 (.l 3915804 2013282275) (.n 13 67108864 (.l
 28 100679650) (.n 13 1612185600 (.l 28 1719156707) (.n 13 4194304 .r (.n 13 16777216 .r (.n 13 2097152 (.l 28
 108543971) (.n 13 33554432 (.l 28 100679650) (.n 13 262144 (.l 28 2147483619) (.n 13 131072 (.l 28 2147483619)
 (.n 13 65536 (.l 28 2147483619) (.n 13 32768 (.l 28 2147483619) (.n 13 16384 (.l 28 2147483619) (.n 24 49152
 .r (.n 0 67108864 (.l 234930197 33505258) .r))))))))))))))))))) (.n 0 67108864 (.n 8 226 (.l 2114665501 482)
 (.n 8 1073741824 (.l 1040923677 1073742114) (.n 8 536870912 (.l 235617309 1610613026) (.n 8 268435456 (.l
 235617309 1879048482) (.n 13 8162 (.l 2114650141 16354) (.n 13 1073741824 (.l 1040908317 1073757986) (.n 13
 536870912 (.l 235601949 1610628898) (.n 13 268435456 (.l 1846214685 268451618) (.n 24 224 (.l 234930197
 301940714) (.n 1 131088 (.l 2147090188 393267) (.n 1 262144 (.l 2147090188 393267) (.n 7 16 (.l 536461326
 1074135281) (.n 15 1 .r .r))))))))))))) (.n 1 67108864 (.l 41156509 2080374818) (.n 1 134217728 (.l 41156509
 2013265954) (.n 1 33554432 (.l 7602077 2113929250) .r)))))))))))))))))))))))))) (.n 0 32768 (.n 18 1 .r (.n 18
 16777216 .r (.n 18 8388608 .r (.n 18 33554432 (.l 34062469 2084060986) (.n 18 4194304 .r (.n 18 536870912 (.l
 805826693 1177030458) (.n 18 1073741824 (.l 1879568517 103288634) (.n 18 268435456 (.l 805826693 1177030458)
 (.n 18 134217728 (.l 134738053 1982336826) (.n 18 2097152 (.l 947384453 1174409018) (.n 18 1048576 (.l
 941092869 1174409018) (.n 18 524288 (.l 941617157 1174409018) (.n 1 67108864 (.l 2047065117 67108898) (.n 1
 33554432 (.l 2013510685 100663330) (.n 1 134217728 (.l 1644411933 402653218) (.n 1 16 (.l 2014951437
 100663346) (.n 1 131072 (.l 7991437 1711669298) (.n 1 524288 (.l 2014427149 101187634) (.n 13 67575778 (.l
 2049998877 67583970) (.n 13 1073741824 (.l 1043562525 1073757986) (.n 13 536870912 (.l 238256157 1610628898)
 (.n 13 268435456 (.l 1848868893 268451618) (.n 13 134217728 (.l 1647542301 402669346) (.n 13 33554432 (.l
 2016641053 100679458) (.n 13 16 (.l 2014937101 100679474) (.n 19 201326816 (.l 1647570965 470290410) (.n 19
 33554432 .r (.n 20 201326816 (.l 180245 505218026) (.n 24 234881248 (.l 180245 536675306) (.n 7 67108864 .r
 (.n 25 32 (.l 2113879823 33603824) .r))))))))))))))))))))))))))))))) (.n 7 33554432 .r (.n 19 33554432 .r (.n
 20 33554432 (.n 7 67108864 (.l 31980567 2115503080) (.l 504954894 31899889)) (.n 22 33554432 (.n 7 67108864
 (.l 25689111 2121794536) (.l 511246350 25608433)) (.n 23 33554432 (.n 7 67108864 (.l 17300503 2130183144) (.l
 519634958 17219825)) (.n 24 33554432 .r (.n 21 33554432 (.n 7 67108864 .r (.l 507052046 29802737)) (.n 7
 67108880 .r (.n 20 201326592 (.l 2082013966 62963953) (.n 21 134217728 (.l 2017002254 62963953) (.n 21
 67108864 (.l 2084111118 58769649) (.n 22 134217728 (.l 2121794318 25411825) (.n 22 67108864 (.l 2121794318
 25411825) (.n 23 134217728 (.l 2130182926 17023217) (.n 23 67108864 (.l 2130182926 17023217) (.n 24 134217728
 .r (.n 24 67108864 .r (.n 19 67108864 (.l 470352654 58769649) (.n 25 32 (.l 806879503 35700976) (.n 4 32 (.l
 806879503 2146544) (.n 19 134217728 (.l 2013856526 58769649) (.n 15 29360161 (.l 369099038 167297249) (.n 18
 31457312 (.l 2114454302 31965409) (.n 18 1 .r (.n 15 536870912 (.l 1178075934 541114593) (.n 15 1073741824 (.l
 103809822 1103151329) (.n 15 134217728 (.l 1983382302 138461409) (.n 15 268435456 (.l 1178075934 809550049)
 (.n 15 33554432 (.l 2083521310 33603809) (.n 18 1048576 (.l 503317278 8372449) (.n 18 524288 (.l 503317278
 8372449) (.n 18 33554432 (.l 2083521310 34062561) (.n 18 134217728 (.l 1983382302 138920161) (.n 18 536870912
 (.l 1178075934 541573345) (.n 18 268435456 (.l 1178075934 810008801) (.n 18 1073741824 (.l 103809822
 1103610081) .r)))))))))))))))))))))))))))))))))))))))))) (.n 0 32768 (.n 18 134217729 (.l 940044421
 1177030458) (.n 18 536870912 (.l 805826693 1177030458) (.n 18 1073741824 (.l 1879568517 103288634) (.n 18
 268435456 (.l 805826693 1177030458) (.n 18 4194304 .r (.n 18 16777216 .r (.n 18 8388608 .r (.n 18 1048576 (.l
 941092869 1174409018) (.n 18 2097152 (.l 947384453 1174409018) (.n 18 524288 (.l 941617157 1174409018) (.n 18
 33554432 (.l 34062341 2113421306) (.n 3 224 .r (.n 3 134217728 .r (.n 3 100663296 .r (.n 24 201326816 (.l
 33603605 2113880042) (.n 7 16 (.l 133808910 134349041) (.n 24 33554432 .r (.n 13 1979719650 (.l 33144844
 2113945571) (.n 13 136183825 (.l 31571980 2115911475) (.n 13 8388608 (.l 1671181 2124562226) (.n 13 4194304
 (.l 1671181 2128756530) (.n 13 16777216 (.l 1671181 2132950834) .r)))))))))))))))))))))) (.n 14 524288 (.n 19
 16384 (.l 553092 1617956667) (.n 19 64 (.l 553028 2120519611) (.n 19 128 (.l 553092 2120519483) (.n 20 16384
 (.l 1601668 1617170235) (.n 20 64 (.l 1601732 2015760187) (.n 20 128 (.l 1601668 2015760187) (.n 21 16384 (.l
 3698820 1615073083) (.n 21 64 (.l 3698884 2013663035) (.n 21 128 (.l 3698820 2013663035) (.n 22 64 (.l 7893188
 2013663035) (.n 22 128 (.l 7893124 2013663035) (.n 23 16384 (.l 16281732 1610878779) (.n 24 16384 (.l 33058948
 1610878779) (.n 24 64 (.l 33059012 2013663035) (.n 24 128 (.l 33058948 2013663035) (.n 7 16384 (.l 100678430
 7880929) (.n 3 16384 (.l 28686 239108337) (.n 4 524288 (.l 540692 1341636587) (.n 30 776 (.l 33061895
 2114421752) (.n 3 4194304 (.l 2117648532 29835051) (.n 3 16777216 (.l 2117648532 29835051) (.n 3 8388608 (.l
 2117648532 29835051) (.n 21 134217728 (.l 2117628036 29364027) (.n 21 67108864 (.l 2084073476 36859) (.n 21
 33554432 (.l 2117627908 36859) (.n 23 134217728 (.l 2130210948 16781115) (.n 23 67108864 (.l 2096656388 36859)
 (.n 23 33554432 (.l 2130210820 36859) (.n 24 134217728 .r (.n 24 67108864 (.l 2113433604 36859) (.n 24
 33554432 (.l 2146988036 36859) (.n 3 224 (.l 2117660692 29429739) (.n 3 32768 (.l 2117627924 102378) (.n 13
 7971 (.l 2117648404 25182179) (.n 0 67108864 (.n 3 2097152 (.l 202928133 31949610) .r) (.n 1 67108864 (.l
 2021258125 125829170) (.n 1 134217728 (.l 1618604941 528482354) (.n 1 33554432 (.l 2021258125 125829170) (.n 1
 16 (.l 2014966669 125829170) (.n 1 262144 (.l 2014966669 126091314) (.n 1 131072 (.l 2014933901 125960242) (.n
 1 32768 (.l 2014933901 125861938) (.n 1 16384 (.l 2014917517 125878322) (.n 0 256 (.n 1 1117704 (.l 553237
 535924266) .r) (.n 4 1879048192 (.n 3 67108864 .r (.n 3 134217728 .r (.n 3 33554432 .r (.n 7 32768 (.l
 1577612822 7440617) (.n 24 32768 (.l 33157132 235274481) (.n 0 65536 (.l 245781 2147225578) .r)))))) (.n 4
 1048576 (.n 19 32 (.l 3207188 1980239658) (.n 19 234881024 (.l 3207188 2114457386) (.n 19 1 (.l 3207188
 2009599787) (.n 19 16777216 (.l 3207188 2009599787) (.n 19 4194304 (.l 3207188 1984433963) (.n 19 8388608 (.l
 3207188 2009599787) (.n 3 134217728 .r (.n 20 32784 (.l 1634324 1986006827) (.n 20 16777216 (.l 17875092
 107036459) (.n 3 67108864 .r (.n 20 8388608 (.l 9486484 56704811) (.n 3 33554432 .r (.n 30 524288 (.l
 2114515092 32509739) (.n 21 16777216 (.l 19365647 2128118000) (.n 7 32768 (.l 101217814 6392041) (.n 19 32768
 (.l 653836 267387121) (.n 21 32768 (.l 3799564 264241393) (.n 23 32768 (.l 16382476 251658481)
 .r)))))))))))))))))) (.n 0 65536 (.n 18 4194305 .r (.n 18 16777216 .r (.n 18 8388608 .r (.n 18 536870912 .r
 (.n 18 1073741824 .r (.n 18 268435456 (.l 807399557 1176506170) (.n 18 134217728 (.l 136310917 1981812538) (.n
 18 33554432 (.l 34062469 486031162) (.n 18 2097152 .r (.n 18 1572864 (.l 8384645 1979715386) (.n 13 2116026384
 (.l 1654797 2128920562) (.n 3 67108864 .r (.n 24 32 (.l 245781 536625130) (.n 3 134217728 .r (.n 3 33554432 .r
 .r))))))))))))))) .r))))))))))))))))))))))))))))))))))))))))))))))) (.n 15 2097152 .r (.n 15 4194304 .r (.n 15
 8388608 .r (.n 15 16777216 .r (.n 18 524288 .r (.n 18 1048576 .r (.n 18 2097152 .r (.n 18 4194304 .r (.n 18
 8388608 .r (.n 18 16777216 .r .r)))))))))))))

set_option maxRecDepth 100000 in
theorem c108 : chk [D2, D109, D110, D116, D118, D121, D89, D63, D30, D24, D29, D117, D111, D122, D119, D124, D125, D49, D1, D33, D126, D74, D127, D166, D32, D3, D86, D162, D7, D180, D70, D69, D185, D44, D189, D251, D114, D80, D288, D290] D108 t108 = true := by decide +kernel

theorem g108 : Good D108 := fun a ha => chk_sound a [D2, D109, D110, D116, D118, D121, D89, D63, D30, D24, D29, D117, D111, D122, D119, D124, D125, D49, D1, D33, D126, D74, D127, D166, D32, D3, D86, D162, D7, D180, D70, D69, D185, D44, D189, D251, D114, D80, D288, D290] (refs_cons g2 (refs_cons g109 (refs_cons g110 (refs_cons g116 (refs_cons g118 (refs_cons g121 (refs_cons g89 (refs_cons g63 (refs_cons g30 (refs_cons g24 (refs_cons g29 (refs_cons g117 (refs_cons g111 (refs_cons g122 (refs_cons g119 (refs_cons g124 (refs_cons g125 (refs_cons g49 (refs_cons g1 (refs_cons g33 (refs_cons g126 (refs_cons g74 (refs_cons g127 (refs_cons g166 (refs_cons g32 (refs_cons g3 (refs_cons g86 (refs_cons g162 (refs_cons g7 (refs_cons g180 (refs_cons g70 (refs_cons g69 (refs_cons g185 (refs_cons g44 (refs_cons g189 (refs_cons g251 (refs_cons g114 (refs_cons g80 (refs_cons g288 (refs_cons g290 refs_nil)))))))))))))))))))))))))))))))))))))))) t108 D108 c108 (by decide) ha

def D62 : List ℕ := [1178190605, 1849687610, F, 267436265, 2081948474, F, 130204531, 100712688, 2147483131, 2147482615, 2147481595, 2147479543, 2147475451, 2147483635, 2147435507, 2147418091, F, F, 2147222307, 266911969, 265339120, 262193377, 256950512, 245416161, 251707616, 2048394042, 1981285149, F, F, F, 1075315464]

set_option maxRecDepth 100000 in
def t62 : Nd :=
  (.n 0 1073741824 (.n 1 100663296 (.l 2013526037 100663330) (.n 18 4194304 .r (.n 18 2097152 (.l 1885859973
 109580090) (.n 18 16777216 .r (.n 18 8388608 .r (.n 18 1048576 (.l 2014834693 115871546) (.n 18 524288 (.l
 2015358981 115347258) (.n 1 134217728 (.l 1644903453 402653218) (.n 1 16 (.l 2014967821 115343410) (.n 1
 2097152 (.l 1209662349 383778866) (.n 1 32768 (.l 1880651789 101155058) (.n 1 16384 (.l 1215838349 369344562)
 (.n 3 32 (.l 2115760149 3882) (.n 3 234881216 (.l 1612446741 503579626) (.n 19 224 (.l 2115235861 528362) (.n
 19 67108864 .r (.n 19 33554432 .r (.n 19 134217728 .r (.n 13 535273458 (.l 1075314701 535298034) (.n 8
 268435456 (.l 1847279133 268435746) (.n 8 134217728 (.l 1645952541 402653474) (.n 8 67108864 (.l 2048605725
 67109154) (.n 8 33554432 (.l 2015051293 100663586) (.n 8 16 (.l 1081671693 528925170) (.n 8 131072 (.l
 1081671693 528925170) (.n 8 262144 (.l 1081671693 528925170) (.n 8 8388608 (.l 1081671693 528925170) (.n 8
 16777216 (.l 1081671693 528925170) (.n 13 524288 (.l 1106362381 504250354) (.n 4 524288 (.l 2621468
 2140667875) (.n 13 16384 (.l 1075314701 511967218) (.n 3 32768 .r (.n 3 16384 .r (.n 30 524288 (.l 2114515092
 32968491) (.n 24 224 (.l 1308803093 301809642) (.n 24 67108864 (.l 1107476501 503136234) (.n 24 33554432 (.l
 1073922069 536690666) (.n 24 134217728 .r (.n 1 1610612736 (.l 33159308 1610612770) (.n 19 32768 (.l 638988
 2081439715) (.n 19 16384 (.l 540684 2081439715) (.n 19 16777216 (.l 17416204 2081439715) (.n 19 8388608 (.l
 25804812 2081439715) (.n 19 4194304 (.l 29999116 2081439715) (.n 19 2097152 (.l 32096268 2081439715) (.n 8
 1097728 (.l 2030647821 116441394) (.n 8 1073741824 (.l 33144844 1577452019) (.n 8 536870912 (.l 33144844
 1040581107) (.n 30 1048576 (.l 2129707028 987115) (.n 30 256 (.l 2113978772 2047531) (.n 13 1610612737 (.l
 33144844 2114338611) .r))))))))))))))))))))))))))))))))))))))))))))))))))) (.n 1 1073741824 (.l 238682013
 1073741858) (.n 1 536870912 (.l 238682013 1610612770) (.n 0 1048576 (.n 18 1048577 (.l 1568901 1713901370) (.n
 18 4194304 .r (.n 18 16777216 .r (.n 18 8388608 .r (.n 18 2097152 (.l 8384517 520097786) (.n 18 524288 (.l
 2093189 1713377082) (.n 3 234881248 (.l 1830933 2114195434) (.n 1 67108864 (.l 2054814861 67108898) (.n 1
 33554432 (.l 2021260429 100663330) (.n 1 134217728 (.l 571537557 1476395042) (.n 1 2097168 (.l 5896333
 1713373234) (.n 19 100663296 .r (.n 19 134217728 .r (.n 8 101581042 (.l 32634893 1712194034) (.n 8 268435456
 (.l 1703053 1982071090) (.n 8 1073741824 (.l 1703053 1713635634) (.n 8 536870912 (.l 1703053 1713635634) (.n 8
 134217728 (.l 1703053 2116288818) (.n 8 8388608 (.l 1703053 1726218546) (.n 8 4194304 (.l 1703053 1726218546)
 (.n 8 16777216 (.l 1703053 1730412850) (.n 8 2097152 (.l 1703053 1713635634) (.n 8 65536 (.l 1604749
 1713832242) (.n 8 32768 (.l 1670285 1713668402) (.n 8 16384 (.l 1587341 1713619250) (.n 1 49152 (.l 1587341
 1713618994) (.n 30 256 (.l 2113978644 33505003) (.n 13 1879056354 (.l 8110101 1879064546) (.n 13 67108864 (.l
 7979149 1677737762) (.n 13 33554432 (.l 7979149 1711292194) (.n 13 262144 (.l 1687565 528760818) (.n 13 131072
 (.l 1687565 528891890) (.n 13 65536 (.l 1589261 528695282) (.n 13 32768 (.l 1589261 511950834) (.n 13 16384
 (.l 1572877 511967218) (.n 3 49152 .r (.n 30 524288 (.l 2114515092 32968491) (.n 13 134217728 .r (.n 13
 16777216 .r (.n 13 8388608 .r (.n 13 4194304 .r (.n 13 2097152 .r (.n 13 524304 (.l 32620685 1711816498) (.n
 19 49152 (.l 638988 300957667) (.n 30 8 .r (.n 19 2097152 (.n 24 32768 (.l 32096268 403718115) (.n 24 16384
 (.l 32096268 403718115) (.l 1097749 535773162))) .r)))))))))))))))))))))))))))))))))))))))))))))) (.n 0 524288
 (.n 18 1572865 (.l 2093189 1713377082) (.n 18 536870912 (.l 538963973 532680698) (.n 18 1073741824 (.l
 1075834885 532680698) (.n 18 4194304 .r (.n 18 2097152 (.l 8384517 520097786) (.n 18 16777216 .r (.n 18
 8388608 .r (.n 3 67109088 (.l 1830933 1677987818) (.n 1 67108864 (.l 2054814861 67108898) (.n 1 134217728 (.l
 571209877 1476395042) (.n 1 33554432 (.l 2021260429 100663330) (.n 1 2097168 (.l 5896333 1713373234) (.n 3
 33554432 (.l 1831061 1711542058) (.n 3 134217728 (.l 1831061 2013531946) (.n 13 100671458 (.l 1818645
 1711292386) (.n 13 49168 (.l 1638541 1713700658) (.n 3 16384 .r (.n 1 32768 (.l 7895181 2139324466) (.n 13
 2015756288 (.l 1687693 2116435762) (.n 13 8388608 (.l 1687693 1726234418) (.n 13 4194304 (.l 1687693
 1726234418) (.n 13 16777216 (.l 1687693 1730428722) (.n 13 65536 (.l 1589389 1713848114) (.n 3 32768 .r (.n 8
 503316706 (.l 1830933 2113929698) (.n 8 1073741824 (.l 1703053 1713635634) (.n 8 536870912 (.l 1703053
 1713635634) (.n 8 16 (.l 1703053 1713635634) (.n 8 32768 (.l 1670285 1713668402) (.n 8 131072 (.l 1703053
 1713766706) (.n 8 262144 (.l 1703053 1713635634) (.n 8 8388608 (.l 1703053 1726218546) (.n 8 16777216 (.l
 1703053 1730412850) (.n 8 16384 (.l 1585293 1713619250) (.n 1 16384 (.l 1587341 1713618994) (.n 30 8 (.l
 2116534300 30949347) (.n 30 256 (.l 2113978644 33505003) (.n 30 524288 (.l 2114973844 32509739) (.n 13 1048576
 (.l 524317 536346594) (.n 30 512 .r .r)))))))))))))))))))))))))))))))))))))))) (.n 0 2097152 (.n 18 6291457
 (.l 813690885 100667386) (.n 18 536870912 (.l 544733189 101188410) (.n 18 1073741824 (.l 1885859845 101191674)
 (.n 18 268435456 (.l 813168645 101188602) (.n 18 134217728 (.l 141029509 369626938) (.n 18 1048576 (.l 7860357
 100667194) (.n 18 524288 (.l 8384517 503320570) (.n 18 16777216 .r (.n 18 8388608 .r (.n 19 100663520 (.l
 946073621 1174933482) (.n 19 134217728 .r (.n 3 100663520 (.l 946073621 1174409194) (.n 3 134217728 (.l
 576974997 1476398890) (.n 1 100712464 (.l 142162061 1979760690) (.n 20 224 (.l 35700757 2082422762) (.n 13
 369106914 (.l 6291485 2113945570) (.n 13 1073741824 (.l 1046724757 1073757986) (.n 13 536870912 (.l 241418389
 1610628898) (.n 13 262144 (.l 7880717 2122792946) (.n 13 131072 (.l 7880717 2114404338) (.n 13 65536 (.l
 7880717 2114142194) (.n 13 134217728 (.l 1650704533 402669346) (.n 13 32768 (.l 7880717 2114174962) (.n 13 16
 (.l 2021245069 100679474) (.n 20 234881024 (.l 2146325 2115977194) (.n 13 16384 (.l 7864333 2122579954) (.n 3
 32768 .r (.n 3 16384 .r (.n 13 524288 (.l 32505869 2114977778) (.n 8 394772722 (.l 7864333 528990706) (.n 30
 524288 (.l 2114502804 32980779) (.n 8 1610612736 (.l 241433749 1610613026) (.n 8 134217728 (.l 1650719893
 402653474) (.n 1 134217728 (.l 7993485 2013265954) (.n 19 32768 (.l 622604 535838707) (.n 19 16384 (.l 606220
 535871475) (.n 30 8 (.l 2114175132 33046307) (.n 13 16777216 .r (.n 13 8388608 .r (.n 13 4194304 .r (.n 30 256
 (.l 2113978772 8338987) (.n 8 4194304 (.l 2117679644 4194787) (.n 19 8388608 .r (.n 19 16777216 (.n 30 1048576
 (.l 2117124116 17776619) .r) (.n 20 49168 (.n 30 1048576 (.l 2115026964 7290859) .r) (.n 24 224 (.l 35897365
 433864682) (.n 24 67108864 (.l 35700757 501170154) (.n 24 33554432 (.l 2146325 534724586) (.n 24 134217728 .r
 (.n 13 1048576 (.l 2621469 131596258) (.l 31047692 2244595)))))))))))))))))))))))))))))))))))))))))))))))))))
 (.n 0 33554432 (.n 1 134217728 (.l 35256461 402653218) (.n 3 32 .r (.n 13 67117026 (.l 840548365 67125218) (.n
 3 64 .r (.n 3 128 .r (.n 1 67108864 (.l 840563725 67109090) (.n 13 402653184 (.l 572112909 469778402) (.n 13
 1073741824 (.l 840548365 1140867042) (.n 13 536870912 (.l 35241997 1677737954) (.n 18 33554433 (.l 34062469
 2113421114) (.n 3 201326592 .r (.n 19 201326816 (.l 571731989 470290410) (.n 18 16777216 .r (.n 18 8388608 .r
 (.n 18 4194304 .r (.n 20 201326816 (.l 33603605 471810026) (.n 24 201326816 (.l 33603605 503267306) (.n 7 16
 (.l 536461326 393457) (.n 1 131088 (.l 2147087244 131123) (.n 1 262144 (.l 2147087244 262195) (.n 4 524296 (.n
 18 134217728 .r (.n 18 536870912 (.l 772259973 283655994) (.n 18 268435456 (.l 839368837 15220538) (.n 18
 1073741824 (.l 1309130885 283655994) (.n 18 67108864 (.l 235389061 1614298938) (.n 13 4194305 (.l 9158812
 1081098019) (.n 13 33554432 .r (.n 24 33554432 .r (.n 13 16 (.l 33144844 147443) (.l 33554461
 33554402)))))))))) (.n 3 1048577 (.n 25 524288 (.l 59424916 1081163563) (.n 30 524288 (.l 2139799700 7421739)
 (.n 1 33652736 (.n 24 16384 (.l 33061004 1107525683) (.n 4 335544354 (.n 1 65536 (.l 1645772557 469991666) (.n
 1 32768 .r .r)) (.n 1 33554432 .r (.n 7 33554432 .r (.n 4 134217728 (.l 572030477 469991666) (.n 7 67108864 .r
 (.n 18 67108864 (.l 235401349 1882719034) (.n 18 2 (.l 35143693 2080866530) (.n 13 33538048 (.l 100663326
 2046820321) .r))))))))) (.n 18 3145728 .r (.n 18 524288 .r (.n 13 262144 (.l 33603605 2080653282) (.n 13
 131072 (.l 33603605 2080784354) (.n 13 65536 (.l 33603605 2080849890) (.n 13 32768 (.l 33570845 2080882658)
 (.n 13 16384 (.l 33554461 2080899042) (.n 1 2097152 .r (.n 1 1048576 .r (.n 1 524288 (.n 3 1048576 (.l
 2146562956 524339) .r) (.n 1 8 .r (.n 1 2048 .r (.n 1 1024 .r (.n 1 8192 .r (.n 1 4096 .r (.n 1 512 .r
 .r))))))))))))))))))) (.n 8 65519632 (.n 30 256 (.l 1588751 2145894896) (.n 4 512 (.n 18 134217728 .r (.n 18
 536870912 .r (.n 18 268435456 (.l 839381125 1106775866) (.n 18 1073741824 .r (.n 18 2097152 .r (.n 18 1048576
 .r (.n 18 524288 .r (.n 13 25559056 (.l 35127309 99090418) (.n 13 114688 (.l 34078749 67633122) .r)))))))))
 .r)) (.n 4 512 (.n 8 1587209 (.l 8636052 8141099) (.n 7 67108864 .r (.n 7 33554432 .r .r)))
 .r)))))))))))))))))))))))) (.n 0 16384 (.n 18 1 .r (.n 18 16777216 .r (.n 18 8388608 .r (.n 18 4194304 .r (.n
 18 33554432 (.l 34062341 2113421306) (.n 18 536870912 (.l 805826693 1178079034) (.n 18 1073741824 (.l
 1879568517 104337210) (.n 18 2097152 (.l 947384453 1174409018) (.n 18 1048576 (.l 941092869 1174409018) (.n 18
 524288 (.l 941617157 1174409018) (.n 18 268435456 (.l 805826693 1178079034) (.n 18 134217728 (.l 134738053
 1983385402) (.n 3 201326816 .r (.n 19 100663520 (.l 2014572565 101191658) (.n 19 134217728 .r (.n 20 201326816
 (.l 49173 2115977194) (.n 24 201326816 (.l 49173 2147434474) (.n 24 33554432 (.l 49173 2147434474) (.n 3
 33554432 .r (.n 1 67108864 (.l 33160204 2114322483) (.n 1 33554432 (.l 33160204 2114322483) (.n 1 134217728
 (.l 33160204 2114322483) (.n 1 16 (.l 33160204 2114322483) (.n 1 131072 (.l 33160204 2114322483) (.n 1 65536
 (.l 142375053 1711472690) (.n 8 226 .r (.n 8 1073741824 (.l 33160204 2114322739) (.n 8 33554432 .r (.n 8
 268435456 (.l 33160204 2114322739) (.n 8 134217728 (.l 33160204 2114322739) (.n 8 536870912 (.l 33160204
 2114322739) (.n 8 16 .r (.n 13 102965234 (.l 2044215309 103006194) (.n 7 33554432 .r (.n 13 262144 (.l
 33144844 2080784179) (.n 7 67108880 (.l 33144846 235274481) (.n 13 1879048192 (.l 33144844 2013413363) (.n 13
 134217728 .r (.n 13 16777216 (.l 7880717 117489650) (.n 13 8388608 (.l 806895629 109101042) (.n 13 4194304 (.l
 18464781 381698034) (.n 13 524288 (.l 2045886477 101335026) (.n 4 524288 (.l 524444 1954021155) (.n 25 524288
 (.l 34078876 1954021155) (.n 13 1 .r (.n 18 768 (.l 503316510 1619001313) (.n 25 32 (.l 270020623 33800432)
 (.n 3 32768 .r (.n 3 16385 (.n 13 1048576 (.l 138428429 104054770) .r) (.n 30 524288 (.l 2114633748 32587755)
 (.n 18 67108864 (.n 30 1048576 .r (.n 25 256 (.l 33554716 208126177) (.n 25 1879048704 (.l 1912603166
 209174753) (.n 25 1048576 (.l 36700188 206029025) (.n 25 2 (.l 33554462 208126177) (.n 30 512 .r (.n 30 256
 (.l 34078751 2113404896) .r))))))) (.n 1 16384 (.l 2117614364 29868259)
 .r)))))))))))))))))))))))))))))))))))))))))))))))))))) .r))))))))

set_option maxRecDepth 100000 in
theorem c62 : chk [D2, D32, D49, D14, D1, D63, D13, D64, D28, D30, D23, D65, D50, D52, D67, D55, D56, D68, D70, D71, D69, D9, D5, D7, D72, D75, D3, D6, D76, D78, D98, D80, D79, D99, D106, D107, D15, D19, D91, D11, D90, D95, D108] D62 t62 = true := by decide +kernel

theorem g62 : Good D62 := fun a ha => chk_sound a [D2, D32, D49, D14, D1, D63, D13, D64, D28, D30, D23, D65, D50, D52, D67, D55, D56, D68, D70, D71, D69, D9, D5, D7, D72, D75, D3, D6, D76, D78, D98, D80, D79, D99, D106, D107, D15, D19, D91, D11, D90, D95, D108] (refs_cons g2 (refs_cons g32 (refs_cons g49 (refs_cons g14 (refs_cons g1 (refs_cons g63 (refs_cons g13 (refs_cons g64 (refs_cons g28 (refs_cons g30 (refs_cons g23 (refs_cons g65 (refs_cons g50 (refs_cons g52 (refs_cons g67 (refs_cons g55 (refs_cons g56 (refs_cons g68 (refs_cons g70 (refs_cons g71 (refs_cons g69 (refs_cons g9 (refs_cons g5 (refs_cons g7 (refs_cons g72 (refs_cons g75 (refs_cons g3 (refs_cons g6 (refs_cons g76 (refs_cons g78 (refs_cons g98 (refs_cons g80 (refs_cons g79 (refs_cons g99 (refs_cons g106 (refs_cons g107 (refs_cons g15 (refs_cons g19 (refs_cons g91 (refs_cons g11 (refs_cons g90 (refs_cons g95 (refs_cons g108 refs_nil))))))))))))))))))))))))))))))))))))))))))) t62 D62 c62 (by decide) ha

def D43 : List ℕ := [2147337165, 2118123066, F, 267436265, 2081948474, F, 130204531, 100712688, 2147483131, 2147482615, 2147481595, 2147479543, 2147475451, 2147483635, 2147435507, 2147418091, F, F, 2147222307, 266911969, 265339120, 262193377, 255901936, 245416161, 251707616, 2048394042, 1981285149, F, F, F, 1075315464]

set_option maxRecDepth 100000 in
def t43 : Nd :=
  (.n 0 262144 (.n 18 33554432 (.l 34062341 2113421306) (.n 18 16777216 .r (.n 18 8388608 .r (.n 18 4194304 .r
 (.n 18 2097152 (.l 812118149 1183321914) (.n 18 536870912 (.l 671608965 104337210) (.n 18 1073741824 (.l
 1208479877 104337210) (.n 18 268435456 (.l 940044421 104337210) (.n 18 134217728 (.l 134738053 104337210) (.n
 18 1048576 (.l 941092869 1189613370) (.n 18 524288 (.l 941617157 1189089082) (.n 3 201326816 (.l 1646260245
 469766122) (.n 1 2080374784 (.l 34076693 2080374818) (.n 1 33554432 (.l 2013788181 100663330) (.n 1 32784 (.l
 2015328269 115376178) (.n 1 131072 (.l 2015229965 115474482) (.n 1 65536 (.l 1880915469 115540210) (.n 1 16384
 (.l 8140941 1711325234) (.n 30 256 (.l 2114175380 8142379) (.n 3 33554432 .r (.n 19 100663520 (.l 2016931861
 101191658) (.n 19 134217728 .r (.n 24 201326816 (.l 311317 2147041258) (.n 24 33554432 (.l 311317 2147041258)
 (.n 13 1174413282 (.l 311317 2113945570) (.n 13 268435456 .r (.n 13 134217728 .r (.n 13 536870912 .r (.n 13
 262144 (.l 33144844 2114338803) (.n 13 131072 .r (.n 13 1 .r (.n 3 1 (.l 2013528077 133955378) (.n 13 31571984
 (.l 2015100941 132382514) .r))))))))))))))))))))))))))))))))) (.n 0 150994944 (.n 18 150994945 (.l 155709573
 104337210) (.n 18 4194304 .r (.n 18 2097152 (.l 964161669 1174409018) (.n 18 8388608 .r (.n 18 1048576 (.l
 957870085 1174409018) (.n 18 524288 (.l 958394373 1174409018) (.n 20 224 (.l 151044117 1981759466) (.n 22 224
 (.l 151044117 1988050922) (.n 21 100663296 (.l 151044117 1983856618) (.n 23 67108864 (.l 151044117 1996439530)
 (.n 23 33554432 (.l 151044117 1996439530) (.n 3 224 (.l 2132537365 4074) (.n 3 67108864 (.l 2031877141
 100926442) (.n 3 33554432 (.l 2031877141 100926442) (.n 1 369147920 (.l 1763260429 369147954) (.n 19 224 (.l
 2132013077 528362) (.n 19 67108864 .r (.n 19 33554432 .r (.n 13 101179362 (.l 158859277 1988624370) (.n 3
 16384 .r (.n 3 32768 .r (.n 13 1881145360 (.l 152633357 1981824818) (.n 13 8388608 (.l 2031681549 109068082)
 (.n 13 4194304 (.l 2031681549 113262386) (.n 13 524288 (.l 2045837325 101203762) (.n 19 32768 (.l 622604
 2138455859) (.n 19 16384 (.l 606220 2138488627) (.n 1 1073741824 (.l 264501397 1073741858) (.n 8 1979711522
 (.l 151731229 1979711778) (.n 8 16 (.l 2031695885 100663602) (.n 8 131072 (.l 2031696909 100794674) (.n 8
 262144 (.l 2031696909 100925746) (.n 8 65536 (.l 2031631373 100860210) (.n 8 32768 (.l 2031696909 100696370)
 (.n 8 8388608 (.l 2031695885 109052210) (.n 8 4194304 (.l 2031695885 113246514) (.n 8 16384 (.l 2031696909
 100712754) (.n 1 536870912 (.l 152696973 1610612770) (.n 1 2097152 (.l 2040131597 102760498) (.n 0 16777216
 (.n 13 134217728 (.l 1661665309 402669346) (.n 8 134217728 (.l 1661680669 402653474) (.n 30 524288 (.l
 2114502804 32522019) (.n 30 8 (.l 2116747292 17842147) (.n 21 134217728 (.l 50577429 473448426) (.n 23
 134217728 (.l 50577429 486031338) (.n 19 134217728 .r (.n 3 134217728 (.l 1662238741 402669354) (.n 1
 134217728 (.l 59374749 402653218) (.n 30 256 (.l 2130755988 2047531) (.n 8 16777216 (.l 2126117532 16777507)
 (.n 19 4194304 .r (.n 3 16777217 (.n 30 1048576 (.l 2117136532 25628459) .r) (.n 19 2097152 (.n 21 32768 (.l
 2736140 529547235) (.n 21 16384 (.l 2736140 529547235) (.n 23 32768 .r (.n 23 16384 .r (.n 20 16777216 .r (.n
 20 8388608 .r (.n 21 8388609 (.n 30 1048576 (.l 2136129556 11079659) .r) (.n 30 1048576 (.l 2127609876
 19468267) .r)))))))) .r)))))))))))))) (.n 24 100663520 (.l 134266901 402145258) (.n 13 16777216 (.l 2014904333
 117899058) .r)))))))))))))))))))))))))))))))))))))))))) (.n 0 64 (.n 18 4194304 .r (.n 18 2097152 (.l
 947384517 1174409018) (.n 18 16777216 .r (.n 18 8388608 .r (.n 18 1048576 (.l 941092933 1174409018) (.n 18
 524288 (.l 941617221 1174409018) (.n 1 469762048 (.l 1645952093 469762082) (.n 1 33554432 (.l 2015050845
 100663330) (.n 1 1073741824 (.l 33618005 1476395170) (.n 1 536870912 (.l 1702093 1610612770) (.n 1 2097168 (.l
 2014918733 102760498) (.n 3 100663456 (.l 2017194069 100667306) (.n 1 917504 (.l 2045900877 101580850) (.n 1
 49152 (.l 1585229 1982054578) (.n 3 134217728 (.l 1614540885 503320490) (.n 13 100671266 (.l 2017132637
 100679458) (.n 30 256 (.l 2114109908 7945771) (.n 13 16 (.l 2014904397 100679474) (.n 19 100663456 (.l
 2014575701 101450666) (.n 19 134217728 .r (.n 24 160 (.l 33603669 2113867690) (.n 24 134217728 .r (.n 24
 33554432 (.l 49237 2147422122) (.n 24 67108864 (.l 33603669 2113867690) (.n 13 405143680 (.l 1641611341
 505872306) (.n 13 16777216 (.l 1589325 2011643826) (.n 13 8388608 (.l 1589325 2011381682) (.n 13 4194304 (.l
 1589325 1994604466) (.n 13 65536 (.l 7880781 1988313010) (.n 13 32768 (.l 1589325 1992343474) (.n 13 16384 (.l
 1572941 1979776946) (.n 3 16384 .r (.n 3 32768 .r (.n 30 524288 (.l 2114714644 32506859) (.n 13 1610612736 (.l
 33144908 2114338739) (.n 30 8 (.l 2139340828 1589219) (.n 13 524288 (.l 32522317 2114928562)
 .r))))))))))))))))))))))))))))))))))))) (.n 0 128 (.n 18 4194304 .r (.n 18 2097152 (.l 947384453 1174409018)
 (.n 18 16777216 .r (.n 18 8388608 .r (.n 18 1048576 (.l 941092997 1174409018) (.n 18 524288 (.l 941617285
 1174409018) (.n 3 100663328 (.l 2017194133 100667178) (.n 3 134217728 (.l 1614540949 503320362) (.n 19
 234881056 (.l 1614016661 503844650) (.n 24 32 (.l 49301 2147434282) (.n 24 234881024 (.l 49301 2147434282) (.n
 13 100671266 (.l 33145036 2114338611) (.n 13 268435456 (.l 33145036 2114338611) (.n 13 1073741824 (.l 33145036
 2114338611) (.n 13 536870912 (.l 33145036 2114338611) (.n 13 262144 (.l 33145036 2114338611) (.n 13 131072 (.l
 33145036 2114338611) (.n 13 65536 (.l 1589389 377700146) (.n 13 134217728 (.l 33145036 2114338611) (.n 13
 32768 (.l 1589389 377732914) (.n 13 16384 (.l 1573005 377749298) (.n 3 16384 .r (.n 3 32768 .r (.n 30 524288
 (.l 2114713620 32506859) (.n 13 16 (.l 33145036 2114338611) (.n 30 8 (.l 2113978396 33046499) (.n 13 524288
 (.l 32522445 504315698) (.n 13 18874368 (.l 136249485 1730215730) (.n 13 8388608 .r
 .r))))))))))))))))))))))))))))) (.n 0 8388608 (.n 18 25165825 .r (.n 18 4194304 .r (.n 18 2097152 (.l
 972550277 1174409018) (.n 18 1048576 (.l 966258693 1174409018) (.n 18 524288 (.l 832565253 100667386) (.n 1
 268435456 (.l 563738765 1342177314) (.n 1 1073741824 (.l 260110485 1342177314) (.n 1 536870912 (.l 26867853
 1610612770) (.n 1 134217728 (.l 1653292061 402653218) (.n 1 67108864 (.l 2056993821 67108898) (.n 1 33554432
 (.l 2023439389 100663330) (.n 1 2097168 (.l 2040084493 102760498) (.n 1 49152 (.l 26753165 503562290) (.n 30
 256 (.l 2113978772 33504811) (.n 13 503373810 (.l 1637416973 503382002) (.n 3 64 (.l 266399765 1879052266) (.n
 3 16384 .r (.n 3 128 (.l 266399765 1879052202) (.n 3 201326624 (.l 1656483861 469765930) (.n 3 33554432 .r (.n
 19 234881248 (.l 1622405141 503844842) (.n 20 100663520 (.l 8437781 2115977194) (.n 21 100663520 (.l 8437781
 2118074346) (.n 21 134217728 (.l 8437781 2118074346) (.n 22 100663520 (.l 8437781 2122268650) (.n 22 134217728
 (.l 8437781 2122268650) (.n 8 16777216 (.l 2117811740 20971811) (.n 8 8388608 (.l 2117614108 29360611) (.n 8
 268435456 (.l 26753037 503366130) (.n 8 1073741824 (.l 26753037 1577107954) (.n 8 536870912 (.l 26753037
 2113978866) (.n 8 67108864 (.l 26753037 503366130) (.n 8 134217728 (.l 26753037 503366130) (.n 8 33554432 (.l
 26753037 503366130) (.n 8 16 (.l 2040084493 100663602) (.n 8 131072 (.l 26753037 503497202) (.n 8 262144 (.l
 26753037 503628274) (.n 8 49152 (.l 26753037 503366130) (.n 13 1073741824 (.l 1050345501 1073757986) (.n 13
 536870912 (.l 245039133 1610628898) (.n 13 262144 (.l 26853389 505692146) (.n 13 131072 (.l 26853389
 505561074) (.n 13 65536 (.l 26755085 505626610) (.n 3 32768 .r (.n 30 524288 (.l 2114515092 32509739) (.n 30 8
 (.l 2113978396 33046499) (.n 13 2097152 (.l 161021965 371654450) (.n 13 524288 (.l 32522253 503857138) (.n 19
 49152 (.l 638988 535838691) (.n 13 16777216 .r (.n 19 2097152 (.n 21 16384 (.l 2736140 533741539) (.n 21 32768
 (.l 2736140 533741539) (.n 20 25165824 .r (.n 22 49168 (.n 30 1048576 (.l 2119417876 27791339) .r) (.n 24
 67108896 (.l 8634389 527962090) (.n 24 33554624 (.l 8634389 527962090) (.n 13 4194304 .r (.n 24 32768 (.l
 23707660 513163251) (.n 24 16384 (.l 23707660 513032179) .r)))))))))
 .r))))))))))))))))))))))))))))))))))))))))))))))))))) (.n 0 4194304 (.n 18 4194305 .r (.n 18 16777216 .r (.n
 18 8388608 .r (.n 18 536870912 (.l 675803269 112725818) (.n 18 268435456 (.l 944238725 112725818) (.n 18
 1073741824 (.l 1212674181 112725818) (.n 18 134217728 (.l 138932357 112725818) (.n 18 2097152 (.l 6811781
 2114457402) (.n 18 1048576 (.l 5763205 2116554554) (.n 18 524288 (.l 8384517 503320570) (.n 18 33554432 (.l
 38256645 2109227002) (.n 3 234881248 (.l 541323285 1577324522) (.n 1 268435456 (.l 5897101 1342177314) (.n 1
 1073741824 (.l 239138965 1342177314) (.n 1 536870912 (.l 5896333 1610612770) (.n 1 67108864 (.l 977534101
 1140850722) (.n 1 33554432 (.l 945420429 1174405154) (.n 1 134217728 (.l 5896333 2013265954) (.n 1 16 (.l
 167377037 369098802) (.n 1 32768 (.l 945320077 1176731698) (.n 1 16384 (.l 945305741 1176748082) (.n 30 256
 (.l 2122367380 8338987) (.n 13 8162 (.l 242991133 16354) (.n 13 1073741824 (.l 242991261 1073757986) (.n 13
 268435456 (.l 242991261 268451618) (.n 13 536870912 (.l 242991261 1610628898) (.n 13 134217728 (.l 41664669
 402669346) (.n 13 67108864 (.l 175882397 67125026) (.n 13 262144 (.l 5767181 2141716466) (.n 13 131072 .r (.n
 13 65536 .r (.n 13 32768 .r (.n 8 16777216 (.l 7944205 528925170) (.n 8 8388608 (.l 7944205 528925170) (.n 8
 1073741824 (.l 7944205 1602666994) (.n 8 268435456 (.l 7944205 528925170) (.n 8 536870912 (.l 7944205
 2139537906) (.n 8 134217728 (.l 7944205 528925170) (.n 8 67108864 (.l 7944205 528925170) (.n 8 33554432 (.l
 140769429 1979711778) (.n 8 16 (.l 7944205 528925170) (.n 8 131072 (.l 7944205 528925170) (.n 8 262144 (.l
 7944205 528925170) (.n 8 32768 (.l 7944205 528925170) (.n 8 16384 (.l 7944205 528925170) (.n 19 234881248 (.l
 7598101 2114457578) (.n 20 234881248 (.l 4243477 505352170) (.n 21 234881248 (.l 4243477 507449322) (.n 13
 33554448 (.l 140099725 1981955890) (.n 13 2097152 (.l 5881997 2116173618) (.n 13 8388608 (.l 5881997
 2124562226) (.n 13 16777216 (.l 5881997 2132950834) (.n 13 16384 .r (.n 3 16384 .r (.n 3 32768 .r (.n 30
 524288 (.l 2114515092 32968491) (.n 30 8 (.l 2114175132 5783331) (.n 13 524288 (.l 166838413 369770290) (.n 19
 49152 (.l 638988 535838691) (.n 19 2097152 (.n 21 32768 (.l 2736140 533741539) (.n 21 16384 (.l 2736140
 533741539) (.n 21 8388608 (.n 24 16384 (.l 27901964 508575715) (.n 24 32768 (.l 27901964 508575715) (.l
 4440085 532418538))) (.n 21 16777216 (.n 24 16384 (.l 19513356 508575715) (.n 24 32768 (.l 19513356 508575715)
 (.l 4243477 532615146))) (.n 30 1048576 (.l 2144583700 2899947) .r)))))
 .r)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.n 0 536870912 .r (.n 0 268435456 .r (.n 1
 268435456 (.l 1849294749 268435490) .r)))))))))

set_option maxRecDepth 100000 in
theorem c43 : chk [D2, D44, D46, D8, D39, D12, D32, D13, D49, D50, D52, D53, D54, D55, D59, D1, D60, D30, D28, D23, D61, D62] D43 t43 = true := by decide +kernel

theorem g43 : Good D43 := fun a ha => chk_sound a [D2, D44, D46, D8, D39, D12, D32, D13, D49, D50, D52, D53, D54, D55, D59, D1, D60, D30, D28, D23, D61, D62] (refs_cons g2 (refs_cons g44 (refs_cons g46 (refs_cons g8 (refs_cons g39 (refs_cons g12 (refs_cons g32 (refs_cons g13 (refs_cons g49 (refs_cons g50 (refs_cons g52 (refs_cons g53 (refs_cons g54 (refs_cons g55 (refs_cons g59 (refs_cons g1 (refs_cons g60 (refs_cons g30 (refs_cons g28 (refs_cons g23 (refs_cons g61 (refs_cons g62 refs_nil)))))))))))))))))))))) t43 D43 c43 (by decide) ha

set_option maxRecDepth 100000 in
def t_root : Nd :=
  (.n 3 4 (.l 12 2147483635) (.n 4 49156 (.l 49172 2147353387) (.n 4 4096 (.l 249876 2014839595) (.n 4 8192 (.l
 253972 2014839595) (.n 4 2048 (.l 251924 2015101739) (.n 4 1024 (.l 246804 2015103787) (.n 4 2097152 (.l
 2146324 2145256235) (.n 4 8388608 (.l 8437780 2138964779) (.n 4 4194304 (.l 12632084 2132673323) (.n 4
 16777216 (.l 16826388 2122187563) (.n 4 131072 (.l 442388 2147025707) (.n 4 65536 (.l 245780 2147225387) (.n 4
 262144 (.l 311316 2146963243) (.n 4 64 (.l 49236 2146963371) (.n 4 128 (.l 49300 2146963243) (.n 14 4 (.l
 31748 1019) (.n 14 4096 (.l 20484 545140523) (.n 14 8192 (.l 24580 545132331) (.n 14 2048 (.l 22532 813564715)
 (.n 14 1024 (.l 17412 947784491) (.n 15 16388 (.l 64516 1019) (.n 16 49156 (.l 130052 1019) (.n 18 245764 (.l
 523268 1019) (.n 18 4096 (.l 512196 1618489131) (.n 18 8192 (.l 520388 1618480939) (.n 18 64 (.l 516164
 1910509499) (.n 18 128 (.l 516292 1910509371) (.n 18 2048 (.l 523460 1618477867) (.n 18 1024 (.l 521412
 1618479915) (.n 25 507924 (.l 34074772 2113408811) (.n 25 64 (.l 33615956 2046365611) (.n 25 128 (.l 33616084
 2046365483) (.n 25 4096 (.l 33607828 947859243) (.n 25 8192 (.l 33616020 947851051) (.n 25 1024 (.l 33617044
 947456811) (.n 25 2048 (.l 33619092 947454763) (.n 25 2097152 (.l 35713044 970461163) (.n 25 8388608 (.l
 42004628 1903693611) (.n 25 4194304 (.l 46198804 957878251) (.n 25 16777216 (.l 50393236 1886916395) (.n 26
 34062356 (.l 101183508 1576939) (.n 26 64 (.l 100712532 1643646891) (.n 26 128 (.l 132640980 1612189483) (.n
 26 4096 (.l 100716564 1644113707) (.n 26 8192 (.l 100720660 1644105515) (.n 26 1024 (.l 100713492 1643711275)
 (.n 26 2048 (.l 100718612 1643709227) (.n 26 2097152 (.l 103020692 1616380715) (.n 26 8388608 (.l 109310100
 1635517227) (.n 26 4194304 (.l 113504404 1612186411) (.n 26 16777216 (.l 119791764 1616642859) (.n 30
 1040695316 (.l 2114449428 1576939) (.n 30 64 (.l 2113978452 33034155) (.n 30 128 (.l 2114175124 33293099) (.n
 30 4096 (.l 2113982484 33030955) (.n 30 8192 (.l 2113986580 33030955) (.n 30 2048 (.l 2113984532 33030955) (.n
 30 1024 (.l 2113979412 33030955) (.n 30 2097152 (.l 2116272276 30936875) (.n 30 8388608 (.l 2122576020
 24907563) (.n 30 4194304 (.l 2126561300 18419499) (.n 30 16777216 (.l 2130960532 8130347) (.n 6 134217728 (.l
 1744830366 134217825) (.n 6 536870912 (.l 1610612638 536871009) (.n 6 268435456 (.l 1207959454 805306465) (.n
 6 1073741824 (.l 536870814 1073741921) (.n 6 1048576 (.l 2140143518 7340129) (.n 6 2097152 (.l 2140143518
 6291553) (.n 6 524288 (.l 2139619230 7864417) (.n 6 3080 (.l 2145906838 1576809) (.n 6 8192 (.l 2145901718
 1581929) (.n 6 4096 (.l 2145895574 1586025) (.n 6 65536 (.l 2145713302 1639273) (.n 6 262144 (.l 2145647766
 1835881) (.n 7 1 (.l 2147483422 225) (.n 7 4194304 (.l 2118123294 29360353) (.n 7 16777216 (.l 2118123294
 16777441) (.n 7 8388608 (.l 2118123294 25166049) (.n 7 2097152 (.l 2140143390 6291681) (.n 7 1048576 (.l
 2140143390 7340257) (.n 7 524288 (.l 2143813406 1573089) (.n 7 134217728 (.l 1744830238 134217953) (.n 7
 536870912 (.l 1610612510 536871137) (.n 7 268435456 (.l 1207959326 805306593) (.n 7 1073741824 (.l 536870686
 1073742049) (.n 7 8 (.l 2145909782 1573865) (.n 7 2048 (.l 2139153430 7867369) (.n 7 1024 (.l 2139152406
 7868393) (.n 7 65536 (.l 2145713174 1639401) (.n 7 512 (.l 2139156502 7868393) (.n 7 256 (.l 2139156502
 7868393) (.n 7 8192 (.l 2145901590 1582057) (.n 7 4096 (.l 2145895446 1586153) (.n 3 268450818 (.l 268450830
 1875362033) (.n 3 256 (.l 268 2147467505) (.n 3 512 (.l 524 2147467505) (.n 3 1073741824 (.l 1073756174
 778486001) (.n 3 536870912 (.l 1610627086 241615089) (.n 3 65536 (.l 65548 2147401969) (.n 19 80908 (.l 605196
 2146877681) (.n 19 256 (.l 524556 2146943217) (.n 19 512 (.l 524812 2146943217) (.n 19 2 (.l 524302
 2143797489) (.n 19 1073741824 (.l 1074280462 778486001) (.n 19 536870912 (.l 1611151374 241615089) (.n 19
 268435456 (.l 268974094 1852227825) (.n 20 605196 (.l 1653772 2145829105) (.n 20 256 (.l 1573132 2145894641)
 (.n 20 512 (.l 1573388 2145894641) (.n 20 2 (.l 1572878 2139603185) (.n 20 1073741824 (.l 1075314702
 1070055665) (.n 20 536870912 (.l 1612185614 266846449) (.n 20 268435456 (.l 270008334 1877459185) (.n 21
 1638924 (.l 3736076 2143731953) (.n 21 1024 (.l 3671052 2143797489) (.n 21 2048 (.l 3672076 2143797489) (.n 21
 4096 (.l 3674124 2143797489) (.n 21 8192 (.l 3678220 2143797489) (.n 21 256 (.l 3670284 2143797489) (.n 21 2
 (.l 3670030 2143797489) (.n 21 1073741824 (.l 1077411854 1070055665) (.n 21 536870912 (.l 1614282766
 264749297) (.n 21 268435456 (.l 272105486 1875362033) (.n 22 3736076 (.l 7930380 2139537649) (.n 22 1024 (.l
 7865356 2139603185) (.n 22 2048 (.l 7866380 2139603185) (.n 22 4096 (.l 7868428 2139603185) (.n 22 8192 (.l
 7872524 2139603185) (.n 22 256 (.l 7864588 2139603185) (.n 22 2 (.l 1618558734 235323633) (.n 22 1073741824
 (.l 1081606158 1065861361) (.n 22 536870912 (.l 1618477070 260554993) (.n 22 268435456 (.l 276299790
 1871167729) (.n 23 7930380 (.l 16318988 2131149041) (.n 23 1024 (.l 16253964 2131214577) (.n 23 2048 (.l
 16254988 2131214577) (.n 23 4096 (.l 16257036 2131214577) (.n 23 8192 (.l 16261132 2131214577) (.n 23 256 (.l
 16253196 2131214577) (.n 23 2 (.l 16252942 2131214577) (.n 23 1073741824 (.l 1089994766 1057472753) (.n 23
 536870912 (.l 1626865678 252166385) (.n 23 268435456 (.l 284688398 1862779121) (.n 24 16318988 (.l 33104398
 235323633) (.n 24 1024 .r (.n 24 2048 .r (.n 24 4096 (.l 33034252 2114437361) (.n 24 8192 (.l 33038348
 2114437361) (.n 24 256 .r (.n 24 2 (.l 33030158 2114437361) (.n 24 1073741824 .r (.n 24 536870912 .r (.n 24
 268435456 .r (.n 26 32 (.l 2046377743 101105904) (.n 30 32 (.l 33111823 2114371824) (.n 1 192 (.l 2117680924
 4194531) (.n 1 1 (.l 2117861276 4194339) (.n 1 16777216 (.l 2117860252 20971555) (.n 1 8388608 (.l 2117860252
 29360163) (.n 1 4194304 (.l 2117861276 4194339) (.n 7 262144 (.l 100712470 2015313897) (.n 3 262144 (.l 262156
 2147205361) (.n 19 262144 (.l 786444 2146681073) (.n 20 262144 (.l 1835020 2145632497) (.n 21 262144 (.l
 3932172 2143535345) (.n 22 262144 (.l 8126476 2139341041) (.n 23 262144 (.l 16515084 2130952433) (.n 24 262144
 (.l 33292300 2114175217) (.n 7 131072 (.l 100712470 2015313897) (.n 3 131072 (.l 393228 2147008753) (.n 19
 131072 (.l 917516 2146484465) (.n 20 131072 (.l 1966092 2145435889) (.n 21 131072 (.l 4063244 2143338737) (.n
 22 131072 (.l 8257548 2139144433) (.n 23 131072 (.l 16646156 2130755825) (.n 24 131072 (.l 33423372
 2113978609) (.n 0 15380 (.n 3 224 (.l 2115763221 1002) (.n 3 67108864 (.l 2013527061 67371818) (.n 1
 1879048192 (.l 33684637 1879048226) (.n 1 67108864 (.l 2047081493 67108898) (.n 1 134217728 (.l 1644903453
 402653218) (.n 1 33554432 (.l 2013527061 100663330) (.n 3 167772160 (.l 1614543893 503579626) (.n 8 226 (.l
 2114190357 482) (.n 8 1073741824 (.l 1040923677 1073742114) (.n 8 536870912 (.l 235617309 1610613026) (.n 8
 268435456 (.l 1846230045 268435746) (.n 8 134217728 (.l 1644903453 402653474) (.n 8 33554432 (.l 2015050781
 100663586) (.n 19 234881248 (.l 1611922453 503841770) (.n 20 234881248 (.l 64533 505349098) (.n 24 167772384
 (.l 64533 2147419114) (.n 24 67108864 (.l 33618965 2113864682) (.n 18 16777216 .r (.n 18 8388608 .r (.n 18
 4194304 .r (.n 18 2097152 (.l 31977604 101191482) (.n 18 1048576 (.l 33553412 2113930043) (.n 18 524288 (.l
 33553412 2113930043) (.n 1 16 (.l 33160204 2114322483) (.n 1 131072 (.l 33160204 2114322483) (.n 1 262144 (.l
 33160204 2114322483) (.n 7 67108864 .r (.n 7 33554432 .r (.n 7 16 (.l 133823502 2013659377) (.n 25 32 (.l
 2081963023 48480496) (.n 8 131088 (.l 33160204 2013397491) (.n 13 100671458 (.l 33144844 2114076659) (.n 13
 131089 (.l 33144844 2013413363) (.n 13 402653184 .r (.n 13 1073741824 (.l 33144844 2013413363) (.n 13 262144
 (.l 33144844 2013675507) (.n 13 536870912 .r (.n 18 256 (.l 100663326 33554401) (.n 18 134217729 .r (.n 0 20
 (.l 134217757 2013265890) (.n 18 536870912 (.l 700972165 1445462842) (.n 18 268435456 (.l 969407621
 1177027386) (.n 18 1073741824 (.l 1237843077 371721018) (.n 18 33554432 (.l 34077829 2113405754) (.n 1 65536
 (.l 140016781 102957106) (.n 1 32768 (.l 140016781 102989874) (.n 1 16384 (.l 140000397 103006258) (.n 25 256
 (.l 33800596 1887190571) (.n 30 256 (.l 2114437396 7880427) (.n 18 67108864 (.n 30 1048576 (.l 2146955396
 528187) (.n 30 524288 (.l 2147479684 3899) (.n 25 514 (.l 34093598 234340577) (.n 25 1879572480 (.l 1913141278
 234340577) (.n 25 1048576 (.l 36700188 206029025) .r))))) (.n 30 8 (.l 2113929372 33554211) (.n 3 1 (.l 15
 2147483632) (.n 13 524288 .r (.n 30 524288 (.l 2114453532 33030115)
 .r)))))))))))))))))))))))))))))))))))))))))))))))))))))) (.n 0 131072 (.n 3 224 (.l 2115760149 4074) (.n 18
 134217729 (.l 159903877 372772666) (.n 18 536870912 (.l 671608965 104337210) (.n 18 1073741824 (.l 1208479877
 104337210) (.n 18 268435456 (.l 940044421 104337210) (.n 18 16777216 .r (.n 18 8388608 .r (.n 18 4194304 .r
 (.n 18 2097152 (.l 812118149 1183321914) (.n 18 1048576 (.l 941092869 1189613370) (.n 18 524288 (.l 973074437
 1174409018) (.n 18 33554432 (.l 34062469 2113421114) (.n 3 67108864 (.l 1880881173 100664298) (.n 3 33554432
 (.l 2013786133 100667178) (.n 1 1879048192 (.l 38006933 1879048226) (.n 1 67108864 (.l 2047080469 67108898)
 (.n 1 33603600 (.l 142553229 369147954) (.n 4 256 (.l 49428 2122268203) (.n 1 134217728 (.l 1644903453
 402653218) (.n 30 256 (.l 2113978772 8338987) (.n 19 224 (.l 2117333013 528362) (.n 19 67108864 .r (.n 19
 167772160 (.l 1614019605 504103914) (.n 24 134217952 (.l 180245 2147303402) (.n 7 16 (.l 536473614 241) (.n 24
 67108864 .r (.n 13 503324642 (.l 1611120661 503332834) (.n 13 262144 (.l 2048589853 67387170) (.n 13
 1073741824 (.l 1042219021 1073757986) (.n 13 536870912 (.l 236912653 1610628898) (.n 13 31506448 (.l
 2015297549 132185906) (.n 13 524288 (.l 167231501 369639410) (.n 24 33554432 .r (.n 16 16777216 (.l 25281668
 373044026) (.n 16 8388608 (.l 25281668 373044026) (.n 16 4194304 (.l 29475972 373044026) (.n 16 524288 (.l
 33157252 1879052091) (.n 7 67108864 .r (.n 7 33554432 .r (.n 4 32 (.l 108541967 25411824) (.n 13 131072 .r (.n
 13 1 .r (.n 16 33554465 (.l 2084045342 63029473) (.n 25 32 (.l 1572879 65519856) (.n 16 134217728 (.l
 104333342 163692769) (.n 16 536870912 (.l 104333342 566345953) (.n 16 268435456 (.l 104333342 834781409) (.n
 16 1073741824 (.l 506986526 1073856737) (.n 18 512 (.l 505413662 30932961) (.n 16 67371008 (.l 168427549
 100007714) (.n 19 29360129 (.l 30277645 103940082) (.n 13 65536 .r
 .r))))))))))))))))))))))))))))))))))))))))))))))))))))
 .r))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c_root : chk [D1, D2, D3, D5, D8, D9, D10, D12, D25, D32, D34, D37, D38, D39, D41, D18, D42, D43] D0 t_root = true := by decide +kernel

theorem g_root : Good D0 := fun a ha => chk_sound a [D1, D2, D3, D5, D8, D9, D10, D12, D25, D32, D34, D37, D38, D39, D41, D18, D42, D43] (refs_cons g1 (refs_cons g2 (refs_cons g3 (refs_cons g5 (refs_cons g8 (refs_cons g9 (refs_cons g10 (refs_cons g12 (refs_cons g25 (refs_cons g32 (refs_cons g34 (refs_cons g37 (refs_cons g38 (refs_cons g39 (refs_cons g41 (refs_cons g18 (refs_cons g42 (refs_cons g43 refs_nil)))))))))))))))))) t_root D0 c_root (by decide) ha

theorem main (M : List (List ℕ)) (hl : M.length = 31)
    (hM : ∀ v : ℕ, v < 31 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 31 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 5 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  classical
  have needy_lt : ∀ v ∈ needy, v < 31 := by decide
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
  have succ : ∀ S : ℕ, Works a S → ∀ v, v < 31 → S.testBit v = true →
      ∃ w ∈ M.getD v [], S.testBit w = true := by
    intro S hS v hv hvS
    rcases hS v hv hvS with ⟨w, hw, hwS⟩ | ⟨hn, haS⟩
    · exact ⟨w, (hM v hv).1 w hw, hwS⟩
    · exact ⟨a v, (ha_mem v hn).1, haS⟩
  let sP : ℕ → ℕ := fun v => if h : ∃ w ∈ M.getD v [], P.testBit w = true then h.choose else 0
  let sQ : ℕ → ℕ := fun v => if h : ∃ w ∈ M.getD v [], Q.testBit w = true then h.choose else 0
  let p : ℕ → ℕ := fun m => Nat.rec 2 (fun _ x => sP x) m
  let q : ℕ → ℕ := fun m => Nat.rec 5 (fun _ x => sQ x) m
  have hpP : ∀ m, p m < 31 ∧ P.testBit (p m) = true := by
    intro m
    induction m with
    | zero => exact ⟨(by decide : 2 < 31), h3⟩
    | succ m ih =>
      have h := succ P hP (p m) ih.1 ih.2
      show sP (p m) < 31 ∧ P.testBit (sP (p m)) = true
      simp only [sP, dif_pos h]
      exact ⟨((hM (p m) ih.1).2.1 _ h.choose_spec.1).1, h.choose_spec.2⟩
  have hqQ : ∀ m, q m < 31 ∧ Q.testBit (q m) = true := by
    intro m
    induction m with
    | zero => exact ⟨(by decide : 5 < 31), h7⟩
    | succ m ih =>
      have h := succ Q hQ (q m) ih.1 ih.2
      show sQ (q m) < 31 ∧ Q.testBit (sQ (q m)) = true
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

end PEqualNP.Outside.L_lib_31163

theorem PEqualNP.Outside.L_lib_31163 : (
  let N : List (List ℕ) := [[1, 5], [2, 8], [3, 14], [4, 19], [0, 25], [1, 6], [2, 7], [1, 2], [2, 9], [3, 10], [2, 11], [3, 12], [2, 13], [2, 3], [3, 15], [4, 16], [3, 17], [4, 18], [3, 4], [4, 20], [0, 21], [4, 22], [0, 23], [4, 24], [0, 4], [0, 26], [1, 27], [0, 28], [1, 29], [0, 30], [0, 1]]
  ∀ M : List (List ℕ), M.length = 31 →
    (∀ v : ℕ, v < 31 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 31 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 5 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hl hM
  exact PEqualNP.Outside.L_lib_31163.main M hl hM
