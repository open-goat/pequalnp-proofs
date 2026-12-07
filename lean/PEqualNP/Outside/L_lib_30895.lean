import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30895

def NN : List (List ℕ) := [[1, 9], [10, 11], [3, 12], [4, 13], [14, 15], [17, 18], [20, 21], [23, 24], [25, 26], [1, 2], [2, 3, 11], [2, 3], [3, 4], [4, 5], [5, 6, 15, 16], [5, 6, 16], [5, 6], [6, 7, 18, 19], [6, 7, 19], [6, 7], [7, 8, 21, 22], [7, 8, 22], [7, 8], [0, 8, 24], [0, 8], [0, 1, 26, 27], [0, 1, 27, 28], [0, 1, 28, 29], [0, 1, 29, 30], [0, 1, 30], [0, 1]]

def needy : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 19, 22, 24, 30]

inductive Nd where
  | l : ℕ → ℕ → Nd
  | n : ℕ → ℕ → Nd → Nd → Nd
  | r : Nd

def NNL : List (ℕ × List ℕ) := [(0, [1, 9]), (1, [10, 11]), (2, [3, 12]), (3, [4, 13]), (4, [14, 15]), (5, [17, 18]), (6, [20, 21]), (7, [23, 24]), (8, [25, 26]), (9, [1, 2]), (10, [2, 3, 11]), (11, [2, 3]), (12, [3, 4]), (13, [4, 5]), (14, [5, 6, 15, 16]), (15, [5, 6, 16]), (16, [5, 6]), (17, [6, 7, 18, 19]), (18, [6, 7, 19]), (19, [6, 7]), (20, [7, 8, 21, 22]), (21, [7, 8, 22]), (22, [7, 8]), (23, [0, 8, 24]), (24, [0, 8]), (25, [0, 1, 26, 27]), (26, [0, 1, 27, 28]), (27, [0, 1, 28, 29]), (28, [0, 1, 29, 30]), (29, [0, 1, 30]), (30, [0, 1])]

def D0 : List ℕ := [2147483132, 2147480573, 2147479539, 2147475431, 2147434479, 2147090399, 2144337855, 2122317695, 2046820095, 2147483129, 2147480563, 2147481587, 2147479527, 2147475407, 2147368863, 2147385247, 2147418015, 2146565951, 2146697023, 2146959167, 2140143231, 2141191807, 2143288959, 2122317566, 2130706174, 1912602620, 1677721596, 1207959548, 268435452, 536870908, 1073741820]

def F : ℕ := 2147483647

theorem NNL_mem : ∀ v, v < 31 → (v, NN.getD v []) ∈ NNL := by decide +kernel

def relOK (dom : List ℕ) (S : ℕ) : Bool :=
  NNL.all (fun c => !S.testBit c.1 || c.2.any (fun w => S.testBit w) ||
    (needy.contains c.1 && (dom.getD c.1 0 &&& S) == dom.getD c.1 0))

def leafOK (dom : List ℕ) (P Q : ℕ) : Bool :=
  relOK dom P && relOK dom Q && P.testBit 0 && Q.testBit 17 && (P &&& Q) == 0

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
      P.testBit 0 = true ∧ Q.testBit 17 = true ∧ (P &&& Q) = 0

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
      P.testBit 0 = true ∧ Q.testBit 17 = true ∧ (P &&& Q) = 0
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


set_option maxRecDepth 100000 in
def t_root : Nd :=
  (.n 2 513 (.l 1541 35125626) (.n 2 1073741824 (.l 1107296773 1021830570) (.n 2 134217728 (.l 167772677
 82306474) (.n 2 268435456 (.l 301990405 753395114) (.n 2 536870912 (.l 570425861 1558701482) (.n 2 16777216
 (.l 26215045 40363370) (.n 2 8388608 (.l 29640357 34834778) (.n 2 67108864 (.l 67109381 48752042) (.n 2
 1048704 (.l 9700005 40019290) (.n 2 270368 (.l 2112727717 34751834) (.n 2 2097152 (.l 10749605 34859354) (.n 2
 4194304 (.l 12846757 34859354) (.n 2 524288 (.l 8914565 35113306) (.n 2 2048 (.l 2565 43247018) (.n 2 32768
 (.l 8685221 34826586) (.n 2 65536 (.l 8717989 34761050) (.n 9 1 (.l 8651393 34858346) (.n 9 134217728 (.l
 134218241 115844522) (.n 9 268435456 (.l 268435969 786933162) (.n 9 536870912 (.l 536871425 1592239530) (.n 9
 1073741824 (.l 1087373953 1042785642) (.n 9 8388608 (.l 30737057 35820886) (.n 9 33554432 (.l 33554945
 82290090) (.n 9 67108864 (.l 67109377 48735658) (.n 9 16777216 (.l 16777729 48735658) (.n 9 128 (.l 12911265
 36345174) (.n 9 2097152 (.l 15008417 34772310) (.n 9 524288 (.l 13435553 34772310) (.n 9 262144 (.l 12845697
 34841962) (.n 9 4194304 (.l 13959841 35820886) (.n 9 32 (.l 9208481 40064342) (.n 9 16384 (.l 8667809
 34833758) (.n 9 32768 (.l 8749729 34751838) (.n 9 65536 (.l 8716961 34768222) (.n 9 8192 (.l 8659617 40076634)
 (.n 9 8 (.l 8659625 40097110) (.n 9 4096 (.l 9220777 34751830) (.n 9 1024 (.l 8677033 34838870) (.n 9 2048 (.l
 8678057 34837846) (.n 12 517 (.l 8395269 35120490) (.n 12 8388608 (.l 25449125 34833754) (.n 12 2048 (.l
 8395269 35104090) (.n 12 128 (.l 8663717 41059674) (.n 12 524288 (.l 9188005 34850138) (.n 12 262144 (.l
 8671909 40609114) (.n 12 16416 (.l 9196197 40076634) (.n 12 8192 (.l 9188005 40076634) (.n 9 16 (.l 9192113
 2138281286) (.n 16 21013 (.l 8477205 35038570) (.n 16 16777216 (.l 25252501 41330026) (.n 16 2048 (.l 8739477
 34776426) (.n 16 128 (.l 8737429 41067882) (.n 16 524288 (.l 8999573 35038570) (.n 16 262144 (.l 8737429
 2121969002) (.n 16 1048576 (.l 9523861 36087146) (.n 16 2097152 (.l 10572437 35038570) (.n 16 4194304 (.l
 12931733 36873578) (.n 22 1069653 (.l 5266005 42444202) (.n 22 8388608 (.l 13914709 52667818) (.n 22 33554432
 (.l 39080533 77833642) (.n 22 16777216 (.l 22303317 44279210) (.n 9 256 (.l 34603777 2087693418) (.n 22 65536
 (.l 43263915 6520896) (.n 16 256 (.l 34689813 2087627882) (.n 3 1048282434 (.l 8671925 1048282442) (.n 3
 16777216 (.l 13914805 52659530) (.n 3 1073741824 (.l 13914805 1109624138) (.n 3 16384 (.l 13939381 35865930)
 (.n 3 2048 (.l 13914805 35884362) (.n 11 34735426 (.l 12853933 36932930) (.n 11 67108864 (.l 13914805
 102993218) (.n 11 524288 (.l 8671925 35359042) (.n 11 16777216 (.l 8659629 51612994) (.n 11 65536 (.l 13902509
 2116259138) (.n 11 32768 (.l 13902509 2116259138) (.n 11 2097152 (.l 8659629 40078658) (.n 11 4096 (.l
 13902509 35887442) (.n 11 16 (.l 13902509 35883346) (.n 11 8192 (.l 13898413 35891538) (.n 11 134217728 (.l
 13914805 170102082) (.n 11 268435456 (.l 13914805 304319810) (.n 11 536870912 (.l 13914805 572755266) (.n 11
 1073741824 (.l 13914805 1109626178) (.n 13 34735434 (.l 8673973 34841930) (.n 13 67108864 (.l 13914805
 505652554) (.n 13 524288 (.l 8671925 35366218) (.n 13 16777216 (.l 8671925 51619146) (.n 13 2048 (.l 13914805
 35892554) (.n 13 2097152 (.l 8671925 41133386) (.n 13 65536 (.l 8671925 437495114) (.n 13 16384 (.l 8688309
 34825546) (.n 13 32768 (.l 8671925 437495114) (.n 11 32 (.l 2027172493 102993250) (.n 19 33563946 (.l 10771157
 35366186) (.n 19 8388608 (.l 18111189 42706218) (.n 19 16777216 (.l 9722581 51094826) (.n 19 2048 (.l 9720533
 665640) (.n 19 67108864 (.l 9722581 67773482) (.n 19 4194304 (.l 227824341 1917560106) (.n 19 16384 (.l
 9738965 746538) (.n 19 32768 (.l 9722581 762922) (.n 19 65536 (.l 9722581 762922) (.n 19 1048576 (.l 10771157
 35366186) (.n 19 2097152 (.l 9722581 36414762) (.n 19 134217728 (.l 9722581 436872234) (.n 19 268435456 (.l
 9722581 302654506) (.n 19 536870912 (.l 9722581 571089962) (.n 19 1073741824 (.l 9722581 1108059178) (.n 19
 262144 (.l 227562197 1880073258) (.n 19 16 (.l 13912771 753720) (.n 19 4100 (.l 13913795 667692) (.n 24 664746
 (.l 81025877 51094698) (.n 24 262144 (.l 2089834327 17277096) (.n 24 8388608 (.l 39083893 25297024) (.n 24
 33554432 (.l 2090095445 50570410) (.n 24 100352 (.l 2090096471 17017000) (.n 24 67108864 (.l 2056541013
 84124842) (.n 24 134217728 (.l 1955877717 151233706) (.n 24 268435456 (.l 1284789077 822322346) (.n 24
 536870912 (.l 1284789077 822322346) (.n 24 2097152 (.l 47472501 19005568) (.n 24 4194304 (.l 43278197
 21102720) (.n 24 1073741824 (.l 81025877 1124312234) (.n 19 1 (.l 2123113515 22270676) (.n 9 131072 (.l
 1972655287 655872) (.n 16 131072 (.l 2139366571 741908) (.n 24 4116 (.l 1955857217 17454262) (.l 2122425371
 18498240))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c_root : chk [] D0 t_root = true := by decide +kernel

theorem g_root : Good D0 := fun a ha => chk_sound a [] refs_nil t_root D0 c_root (by decide) ha

theorem main (M : List (List ℕ)) (hl : M.length = 31)
    (hM : ∀ v : ℕ, v < 31 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 31 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 17 ∧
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
  let p : ℕ → ℕ := fun m => Nat.rec 0 (fun _ x => sP x) m
  let q : ℕ → ℕ := fun m => Nat.rec 17 (fun _ x => sQ x) m
  have hpP : ∀ m, p m < 31 ∧ P.testBit (p m) = true := by
    intro m
    induction m with
    | zero => exact ⟨(by decide : 0 < 31), h3⟩
    | succ m ih =>
      have h := succ P hP (p m) ih.1 ih.2
      show sP (p m) < 31 ∧ P.testBit (sP (p m)) = true
      simp only [sP, dif_pos h]
      exact ⟨((hM (p m) ih.1).2.1 _ h.choose_spec.1).1, h.choose_spec.2⟩
  have hqQ : ∀ m, q m < 31 ∧ Q.testBit (q m) = true := by
    intro m
    induction m with
    | zero => exact ⟨(by decide : 17 < 31), h7⟩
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

end PEqualNP.Outside.L_lib_30895

theorem PEqualNP.Outside.L_lib_30895 : (
  let N : List (List ℕ) := [[1, 9], [10, 11], [3, 12], [4, 13], [14, 15], [17, 18], [20, 21], [23, 24], [25, 26], [1, 2], [2, 3, 11], [2, 3], [3, 4], [4, 5], [5, 6, 15, 16], [5, 6, 16], [5, 6], [6, 7, 18, 19], [6, 7, 19], [6, 7], [7, 8, 21, 22], [7, 8, 22], [7, 8], [0, 8, 24], [0, 8], [0, 1, 26, 27], [0, 1, 27, 28], [0, 1, 28, 29], [0, 1, 29, 30], [0, 1, 30], [0, 1]]
  ∀ M : List (List ℕ), M.length = 31 →
    (∀ v : ℕ, v < 31 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 31 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 17 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hl hM
  exact PEqualNP.Outside.L_lib_30895.main M hl hM
