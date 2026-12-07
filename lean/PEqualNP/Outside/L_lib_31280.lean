import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31280

def NN : List (List ℕ) := [[1, 3], [2, 7], [0, 27], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 23], [2, 24], [0, 25], [2, 26], [0, 2], [0, 28], [1, 29], [0, 30], [1, 31], [0, 32], [1, 33], [0, 34], [1, 35], [0, 36], [0, 1]]

def needy : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36]

inductive Nd where
  | l : ℕ → ℕ → Nd
  | n : ℕ → ℕ → Nd → Nd → Nd
  | r : Nd

def NNL : List (ℕ × List ℕ) := [(0, [1, 3]), (1, [2, 7]), (2, [0, 27]), (3, [1, 4]), (4, [2, 5]), (5, [1, 6]), (6, [1, 2]), (7, [2, 8]), (8, [0, 9]), (9, [2, 10]), (10, [0, 11]), (11, [2, 12]), (12, [0, 13]), (13, [2, 14]), (14, [0, 15]), (15, [2, 16]), (16, [0, 17]), (17, [2, 18]), (18, [0, 19]), (19, [2, 20]), (20, [0, 21]), (21, [2, 22]), (22, [0, 23]), (23, [2, 24]), (24, [0, 25]), (25, [2, 26]), (26, [0, 2]), (27, [0, 28]), (28, [1, 29]), (29, [0, 30]), (30, [1, 31]), (31, [0, 32]), (32, [1, 33]), (33, [0, 34]), (34, [1, 35]), (35, [0, 36]), (36, [0, 1])]

def D0 : List ℕ := [137438953460, 137438953337, 137304735738, 137438953445, 137438953419, 137438953373, 137438953401, 137438953083, 137438952702, 137438951931, 137438950398, 137438947323, 137438941182, 137438928891, 137438904318, 137438855163, 137438756862, 137438560251, 137438167038, 137437380603, 137435807742, 137432662011, 137426370558, 137413787643, 137388621822, 137338290171, 137371844602, 137036300286, 136633647101, 135828340734, 134217727997, 130996502526, 124554051581, 111669149694, 85899345917, 34359738366, 68719476732]

def F : ℕ := 137438953471

theorem NNL_mem : ∀ v, v < 37 → (v, NN.getD v []) ∈ NNL := by decide +kernel

def relOK (dom : List ℕ) (S : ℕ) : Bool :=
  NNL.all (fun c => !S.testBit c.1 || c.2.any (fun w => S.testBit w) ||
    (needy.contains c.1 && (dom.getD c.1 0 &&& S) == dom.getD c.1 0))

def leafOK (dom : List ℕ) (P Q : ℕ) : Bool :=
  relOK dom P && relOK dom Q && P.testBit 18 && Q.testBit 32 && (P &&& Q) == 0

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
  ∀ v, v < 37 → S.testBit v = true →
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

theorem needy_lt0 : ∀ v ∈ needy, v < 37 := by decide

def Good (dom : List ℕ) : Prop :=
  ∀ a : ℕ → ℕ, (∀ v ∈ needy, (dom.getD v 0).testBit (a v) = true) →
    ∃ P Q : ℕ, Works a P ∧ Works a Q ∧
      P.testBit 18 = true ∧ Q.testBit 32 = true ∧ (P &&& Q) = 0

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
    chk refs dom t = true → dom.length = 37 → (∀ v ∈ needy, (dom.getD v 0).testBit (a v) = true) →
    ∃ P Q : ℕ, Works a P ∧ Works a Q ∧
      P.testBit 18 = true ∧ Q.testBit 32 = true ∧ (P &&& Q) = 0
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

theorem D0spec : ∀ v, v < 37 → ∀ w, w < 37 →
    (D0.getD v 0).testBit w = (decide (w ≠ v) && !((NN.getD v []).contains w)) := by decide +kernel


set_option maxRecDepth 100000 in
def t_root : Nd :=
  (.n 0 262144 (.l 262145 137438691326) (.n 0 384 (.l 419168286 136902090625) (.n 0 1024 (.l 419168286
 136902090625) (.n 0 512 (.l 419168286 136902090625) (.n 0 4096 (.l 419168286 136902115201) (.n 0 2048 (.l
 419168286 136902115201) (.n 0 16384 (.l 419168286 136902115201) (.n 0 8192 (.l 419168286 136902115201) (.n 0
 65536 (.l 419168286 136902213505) (.n 0 32768 (.l 419168286 136918990721) (.n 0 131072 (.l 33423361
 34326249334) (.n 0 1048576 (.l 403439678 136909455233) (.n 0 524288 (.l 8126849 34233925246) (.n 0 6291456 (.l
 403439678 136934719361) (.n 0 25165824 (.l 403439646 136933670785) (.n 0 100663296 (.l 406585374 137032236929)
 (.n 0 3221225472 (.l 419168286 136902084481) (.n 0 8589934592 (.l 419168286 136902084481) (.n 0 51539607552
 (.l 419168286 136902084481) (.n 0 68719476736 (.l 419168286 136902084481) (.n 2 3932184 (.l 16515100
 68182613891) (.n 0 134217728 (.l 134479873 137303949310) (.n 2 3584 (.l 16518780 68585263491) (.n 2 8192 (.l
 16523388 68585277315) (.n 2 32768 (.l 16547868 33688651651) (.n 2 16384 (.l 16564252 33688650115) (.n 2 131072
 (.l 16646172 34225522627) (.n 2 65536 (.l 16711708 33688651651) (.n 2 4096 (.l 16527484 68585275779) (.n 2
 8388608 (.l 12320892 33822869379) (.n 2 4194304 (.l 16515196 34225528707) (.n 2 33554432 (.l 37486716
 33822869379) (.n 2 16777216 (.l 59506812 34225528707) (.n 2 67108864 (.l 71041044 16668295051) (.n 2 64 (.l
 16515140 67645736891) (.n 2 32 (.l 16515196 33688651651) (.n 6 8133689 (.l 8387705 34225521542) (.n 6 16384
 (.l 406585478 16668196473) (.n 6 8192 (.l 406585478 16668196473) (.n 6 65536 (.l 406585478 16768958073) (.n 6
 32768 (.l 406585478 16768958073) (.n 6 131072 (.l 8384633 34225524614) (.n 2 2 (.l 786438 137436987385) (.n 6
 512 (.l 406585350 16643006457) (.n 6 16777216 (.l 403439750 16674487929) (.n 6 8388608 (.l 403439750
 16674487929) (.n 6 67108864 (.l 403439750 16773152377) (.n 6 33554432 (.l 403439750 16773152377) (.n 6
 134217728 (.l 142344313 137170521990) (.n 6 34359738368 (.l 406585350 136902084601) (.n 6 68719476736 (.l
 406585350 136902084601) (.n 6 536870912 (.l 406585350 16643000313) (.n 6 256 (.l 406585350 136902090745) (.n 6
 128 (.l 406585350 136902090745) (.n 2 256 (.l 3932932 68585260153) (.n 6 2147483648 (.l 406585350 16643000313)
 (.n 6 1073741824 (.l 406585350 16643000313) (.n 6 17179869184 (.l 406585350 68182607865) (.n 6 8589934592 (.l
 406585350 68182607865) (.n 36 68585262708 (.l 134214027 137304739444) (.n 36 8388608 (.l 1966467 137436921468)
 (.n 36 33554432 (.l 1966467 137436921468) (.n 36 16777216 (.l 1966467 137436921468) (.n 36 67108864 (.l
 33554427 137405399044) (.n 36 8192 (.l 1966467 137436921468) (.n 36 4096 (.l 1966467 137436921468) (.n 36
 32768 (.l 1966467 137436921468) (.n 36 16384 (.l 1966467 137436921468) (.n 36 2097152 (.l 1966467
 137436921468) (.n 36 4194304 (.l 1966467 137436921468) (.n 36 524288 (.l 393611 137321004548) (.n 36 1048576
 (.l 393603 137437970044) (.n 36 8 (.l 1966467 137436921468) (.n 36 196608 (.l 133988347 137304965124) (.n 1
 33554432064 (.l 68785536925 34091303010) (.n 1 536870912 (.l 103146323869 34091303010) (.n 1 103079215104 (.l
 66060189 109790101538) (.n 36 128 (.l 268435259 137170518148) (.n 7 33554432066 (.l 103145275165 34091303106)
 (.n 7 103079215136 (.l 66060061 135559905506) (.n 7 536870912 (.l 103145275165 34091303042) (.n 7 134217728
 (.l 103145275165 32614908034) (.n 8 33554432194 (.l 103221820957 34091303394) (.n 8 32 (.l 103221820957
 33822867874) (.n 9 33554432450 (.l 103221820445 34091303906) (.n 9 32 (.l 103221820445 33822868386) (.n 9
 536870912 (.l 103221820445 33822868386) (.n 9 134217728 (.l 103087602717 34225521570) (.n 9 68719476736 (.l
 142605341 136902083490) (.n 9 34359738368 (.l 142605341 136902083490) (.n 10 33554432962 (.l 103221819421
 34091304930) (.n 10 32 (.l 103221819421 33822869410) (.n 11 33554433986 (.l 103221817373 34091306978) (.n 11
 32 (.l 103221817373 33822871458) (.n 11 536870912 (.l 103221817373 33822871458) (.n 11 134217728 (.l
 103087599645 34225524642) (.n 11 68719476736 (.l 142602269 136902086562) (.n 11 34359738368 (.l 142602269
 136902086562) (.n 12 33554436034 (.l 103221813277 34091311074) (.n 12 32 (.l 103221813277 33822875554) (.n 13
 33554440130 (.l 103221805085 34091319266) (.n 13 536870912 (.l 103221805085 33822883746) (.n 13 134217728 (.l
 103087587357 34225536930) (.n 13 68719476736 (.l 142589981 136902098850) (.n 13 34359738368 (.l 142589981
 136902098850) (.n 14 33554448322 (.l 103221788701 34091335650) (.n 14 32 (.l 103221788701 33822900130) (.n 15
 33554464706 (.l 103221755933 34091368418) (.n 15 536870912 (.l 103221755933 33822932898) (.n 15 134217728 (.l
 103087538205 34225586082) (.n 15 68719476736 (.l 142540829 136902148002) (.n 15 34359738368 (.l 142540829
 136902148002) (.n 16 33554497474 (.l 103221690397 34091433954) (.n 16 32 (.l 103221690397 33822998434) (.n 17
 33554563010 (.l 103221559325 34091565026) (.n 6 4294967296 (.l 406839430 16643006073) (.n 0 4294967296 (.l
 406839310 16106135425) (.n 27 33285997318 (.l 807141497 136629714822) (.n 8 8 (.l 104152956021 33285996938)
 (.n 9 8 (.l 104152956021 33285997450) (.n 10 8 (.l 104152954997 33285998474) (.n 11 8 (.l 104152952949
 33286000522) (.n 12 8 (.l 104152948853 33286004618) (.n 14 8 (.l 104152924277 33286029194) (.n 16 8 (.l
 104152825973 33286127498) (.n 17 8 (.l 104152694901 33286258570) (.n 7 8 (.l 104152956021 33285996682) (.n 27
 133955584 (.l 268427388 34091310979) (.n 27 103079476352 (.l 807141497 136631811974) (.n 26 335544258 (.l
 2147483618 15032385565) (.n 26 68719476736 (.l 69927436194 15971909661) (.n 26 34359738368 (.l 104287174562
 15971909661) (.n 26 17179869184 (.l 17314086818 17045651485) (.n 26 8589934592 (.l 128983236352 7918846086)
 (.n 26 8 (.l 103213432714 16911433845) (.n 26 1073741824 (.l 1207959458 13824426013) (.n 26 536870912 (.l
 1744830338 15166603293) (.n 26 134217728 (.l 536870818 15032385565) (.n 31 2014313988 (.l 4164943484
 30064771459) (.n 31 15728640 (.l 4177522812 30064772995) (.n 31 33554432 (.l 4198494332 30064772995) (.n 31
 16777216 (.l 4215271548 30064772995) (.n 31 67108864 (.l 4232048764 30064772995) (.n 31 16 (.l 4164939900
 30064772995) (.n 26 32 (.l 2013265826 15166603293) (.n 28 150994436 (.l 419430012 32212255107) (.n 27 64 (.l
 138403908 33286004611) (.n 27 32 (.l 138408036 32212256651) (.n 27 24 (.l 138408060 32212256643) (.n 30
 940572164 (.l 2017459780 32212255163) (.n 28 33554432 (.l 440393732 67645743035) (.n 28 16777216 (.l 457170948
 67645743035) (.n 28 67108864 (.l 473948164 67645743035) (.n 28 34359738368 (.l 1749020678 135559907321) (.n 28
 17179869184 (.l 1749020678 66840430585) (.n 28 8589934592 (.l 1749020678 66840430585) (.n 28 68719476736 (.l
 1749020678 135559907321) (.n 28 128 (.l 1879047686 15300821497) (.n 28 256 (.l 1749016582 135559913465) (.n 28
 2147483648 (.l 1749020678 15300823033) (.n 29 150994556 (.l 956300924 32212255107) (.n 29 33554432 (.l
 977268804 32212256699) (.n 29 16777216 (.l 994046020 32212256699) (.n 29 67108864 (.l 1010823236 32212256699)
 (.n 29 268435456 (.l 943714372 32212256699) (.n 29 128 (.l 805305990 16374563193) (.n 29 256 (.l 675275526
 136633654393) (.n 29 68719476736 (.l 69394755590 67914172409) (.n 29 34359738368 (.l 103751344134 16507740153)
 (.n 29 17179869184 (.l 17855148038 50734303225) (.n 29 2 (.l 675274758 16374571001) (.n 30 15728760 (.l
 2030039164 32212256643) (.n 30 33554432 (.l 2051010628 32212256699) (.n 30 16777216 (.l 2067787844
 32212256699) (.n 30 67108864 (.l 2084565060 32212256699) (.n 31 104 (.l 4164939900 30064772995) (.n 28
 4294967296 (.l 1745875462 66973599225) (.n 30 103079215361 (.l 104429764985 32883359366) (.n 29 12884901888
 (.l 3490181241 30869032838) (.n 30 17179869184 (.l 52890157177 75833032582) (.n 30 128 (.l 1350550009
 135962574342) (.n 31 128 (.l 2952789636 14227079545) (.n 31 256 (.l 2822759172 14227086457) (.n 31 2 (.l
 105901973510 14227087353) (.n 26 16 (.l 133009768304 4294967439) (.n 36 262144 (.l 133013958684 4294969219)
 (.n 7 8373249 (.l 8381691 137430567684) (.n 7 4096 (.l 495867 137370796804) (.n 7 2048 (.l 514299
 137370804996) (.n 7 8192 (.l 516347 137370796804) (.n 7 16777216 (.l 120393818397 8455192802) (.n 7 8388608
 (.l 120394342685 8454668514) (.n 7 67108864 (.l 121199124765 6576144610) (.n 7 33554432 (.l 120394342685
 8454668514) (.n 7 16 (.l 516347 137437905668) (.n 8 134215684 (.l 133143984412 4294969059) (.n 8 16 (.l
 268435087 137170518384) (.n 9 134213633 (.l 134214371 137304739100) (.n 9 16 (.l 268434575 137170518896) (.n
 10 67100692 (.l 133076870420 4294974187) (.n 10 67108864 (.l 135250045 34224473986) (.n 11 134201345 (.l
 134204155 137304749316) (.n 11 16 (.l 135249927 137170522096) (.n 12 134184980 (.l 133143958812 4294994627)
 (.n 13 134152193 (.l 134163195 137304790276) (.n 13 16 (.l 142573575 137170534384) (.n 14 134086676 (.l
 133143876884 4295076587) (.n 15 133955585 (.l 133999355 137304954116) (.n 16 130023424 (.l 134479997
 34225127298) (.n 16 16 (.l 142475271 137170649072) (.n 17 130023425 (.l 133013787908 4425165563) (.l 262287
 137438691184))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 100000 in
theorem c_root : chk [] D0 t_root = true := by decide +kernel

theorem g_root : Good D0 := fun a ha => chk_sound a [] refs_nil t_root D0 c_root (by decide) ha

theorem main (M : List (List ℕ)) (hl : M.length = 37)
    (hM : ∀ v : ℕ, v < 37 → (∀ w ∈ NN.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < 37 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) :
    ∃ p q : ℕ → ℕ, p 0 = 18 ∧ q 0 = 32 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  classical
  have needy_lt : ∀ v ∈ needy, v < 37 := by decide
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
  have succ : ∀ S : ℕ, Works a S → ∀ v, v < 37 → S.testBit v = true →
      ∃ w ∈ M.getD v [], S.testBit w = true := by
    intro S hS v hv hvS
    rcases hS v hv hvS with ⟨w, hw, hwS⟩ | ⟨hn, haS⟩
    · exact ⟨w, (hM v hv).1 w hw, hwS⟩
    · exact ⟨a v, (ha_mem v hn).1, haS⟩
  let sP : ℕ → ℕ := fun v => if h : ∃ w ∈ M.getD v [], P.testBit w = true then h.choose else 0
  let sQ : ℕ → ℕ := fun v => if h : ∃ w ∈ M.getD v [], Q.testBit w = true then h.choose else 0
  let p : ℕ → ℕ := fun m => Nat.rec 18 (fun _ x => sP x) m
  let q : ℕ → ℕ := fun m => Nat.rec 32 (fun _ x => sQ x) m
  have hpP : ∀ m, p m < 37 ∧ P.testBit (p m) = true := by
    intro m
    induction m with
    | zero => exact ⟨(by decide : 18 < 37), h3⟩
    | succ m ih =>
      have h := succ P hP (p m) ih.1 ih.2
      show sP (p m) < 37 ∧ P.testBit (sP (p m)) = true
      simp only [sP, dif_pos h]
      exact ⟨((hM (p m) ih.1).2.1 _ h.choose_spec.1).1, h.choose_spec.2⟩
  have hqQ : ∀ m, q m < 37 ∧ Q.testBit (q m) = true := by
    intro m
    induction m with
    | zero => exact ⟨(by decide : 32 < 37), h7⟩
    | succ m ih =>
      have h := succ Q hQ (q m) ih.1 ih.2
      show sQ (q m) < 37 ∧ Q.testBit (sQ (q m)) = true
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

end PEqualNP.Outside.L_lib_31280

theorem PEqualNP.Outside.L_lib_31280 : (
  let N : List (List ℕ) := [[1, 3], [2, 7], [0, 27], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [2, 10], [0, 11], [2, 12], [0, 13], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 23], [2, 24], [0, 25], [2, 26], [0, 2], [0, 28], [1, 29], [0, 30], [1, 31], [0, 32], [1, 33], [0, 34], [1, 35], [0, 36], [0, 1]]
  ∀ M : List (List ℕ), M.length = 37 →
    (∀ v : ℕ, v < 37 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 37 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 18 ∧ q 0 = 32 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M hl hM
  exact PEqualNP.Outside.L_lib_31280.main M hl hM
