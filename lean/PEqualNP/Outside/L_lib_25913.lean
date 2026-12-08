import PEqualNP.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.GetD

namespace PEqualNP.Outside.L_lib_25913_aux

abbrev Row := Fin 55
abbrev Slot := Fin 3
abbrev Occ := Fin 165

def baseCl : List (List ℕ) := [
  [0, 2, 4], [2, 6, 8], [4, 10, 12], [2, 14, 10], [0, 16, 18],
  [4, 20, 22], [0, 24, 26], [0, 12, 28], [2, 30, 32], [4, 8, 34],
  [2, 18, 36], [2, 38, 40], [4, 32, 42], [4, 40, 44], [46, 48, 18],
  [10, 50, 34], [46, 22, 52], [6, 38, 54], [46, 34, 56], [10, 32, 44],
  [6, 52, 50], [46, 44, 2], [6, 56, 4], [58, 20, 60], [48, 24, 62],
  [48, 60, 56], [14, 38, 64], [58, 66, 44], [16, 68, 28], [16, 42, 62],
  [26, 70, 36], [20, 54, 68], [20, 66, 24], [62, 70, 40], [68, 12, 56],
  [62, 18, 50], [62, 38, 4], [68, 34, 30], [62, 56, 72], [36, 64, 22],
  [54, 50, 44], [54, 66, 12], [54, 64, 48], [74, 30, 4], [24, 60, 6],
  [74, 38, 10], [24, 34, 18], [12, 22, 6], [30, 18, 10], [8, 72, 46],
  [8, 66, 22], [12, 34, 14], [30, 56, 20], [72, 64, 34], [60, 44, 62]
]

def tripleList : List (ℕ × ℕ × ℕ) := [
  (0, 1, 2), (1, 3, 4), (2, 5, 6), (1, 7, 5), (0, 8, 9), (2, 10, 11),
  (0, 12, 13), (0, 6, 14), (1, 15, 16), (2, 4, 17), (1, 9, 18), (1, 19, 20),
  (2, 16, 21), (2, 20, 22), (23, 24, 9), (5, 25, 17), (23, 11, 26), (3, 19, 27),
  (23, 17, 28), (5, 16, 22), (3, 26, 25), (23, 22, 1), (3, 28, 2), (29, 10, 30),
  (24, 12, 31), (24, 30, 28), (7, 19, 32), (29, 33, 22), (8, 34, 14), (8, 21, 31),
  (13, 35, 18), (10, 27, 34), (10, 33, 12), (31, 35, 20), (34, 6, 28), (31, 9, 25),
  (31, 19, 2), (34, 17, 15), (31, 28, 36), (18, 32, 11), (27, 25, 22), (27, 33, 6),
  (27, 32, 24), (37, 15, 2), (12, 30, 3), (37, 19, 5), (12, 17, 9), (6, 11, 3),
  (15, 9, 5), (4, 36, 23), (4, 33, 11), (6, 17, 7), (15, 28, 10), (36, 32, 17),
  (30, 22, 31)
]

def omitList : List ℕ := [
  162010331832, 144889308762, 249398259466, 162071083698, 7427127410,
  130013621766, 112865477958, 195329858452, 144864033106, 103201805654,
  216984938058, 40713623922, 7425014130, 40712575346, 144889313586,
  104092719698, 24638487220, 271964985990, 144897684850, 122048535174,
  24571378356, 105126681492, 104210279746, 145963052594, 177509918290,
  177526695506, 234098945578, 145426181682, 195329874836, 7427111282,
  112865486150, 103941708114, 145965083186, 78505747782, 193649448530,
  104109627682, 40713099634, 144897553778, 218439576198, 249196914506,
  104075925842, 154018145906, 130231589510, 128872771114, 144889308754,
  266311724586, 144891345458, 103136537930, 7452293746, 154018146850,
  154018146866, 162071083570, 103472207186, 238461019690, 145431359026
]

def forestList : List (ℕ × ℕ) := [
  (0, 0), (1, 0), (68, 162010331836), (9, 70776052134),
  (143, 120861792461), (147, 122046749077), (15, 266311724558), (7, 0),
  (153, 232020444873), (9, 0), (10, 0), (7, 6352114036),
  (12, 0), (87, 79548048714), (31, 79548048970), (15, 0),
  (96, 170499839161), (119, 162010568889), (0, 112865477959), (98, 112865482054),
  (20, 0), (12, 195329858453), (103, 195329858516), (23, 0),
  (9, 234099977899), (113, 234167370921), (26, 0), (68, 170600245933),
  (150, 170600245945), (55, 170600377001), (9, 40711018934), (145, 40711019444),
  (117, 40713886065), (30, 234164283022), (34, 0), (35, 0),
  (6, 7425014134), (26, 79546000714), (38, 0), (6, 40712575350),
  (35, 40713623922), (41, 0), (54, 144897684850), (72, 3178682545),
  (140, 144889296754), (11, 259247856294), (107, 162101557910), (139, 104092850770),
  (63, 111735113035), (142, 111726726475), (50, 0), (51, 0),
  (79, 271965510278), (120, 272099203718), (54, 0), (112, 129980099212),
  (157, 103472223956), (7, 104866552166), (26, 121929046342), (59, 0),
  (66, 24571378364), (50, 24638487220), (107, 24604932788), (54, 140619760825),
  (59, 140615566521), (9, 24630098614), (143, 241680723786), (157, 103472338258),
  (15, 103136533830), (69, 0), (96, 128914855053), (133, 129988595853),
  (72, 0), (98, 134260275014), (105, 239487494092), (72, 32809193645),
  (133, 33866158253), (157, 144730068441), (10, 234166289579), (79, 0),
  (80, 0), (69, 145636132217), (82, 0), (83, 0),
  (87, 6534104441), (111, 23713973369), (23, 2238628985), (87, 0),
  (38, 195331971732), (105, 163117628052), (20, 162010315449), (91, 0),
  (117, 162010569401), (96, 112865482054), (120, 104076188113), (111, 130045350214),
  (96, 0), (124, 112968002118), (98, 0), (99, 0),
  (91, 112865486150), (101, 0), (111, 28615100585), (153, 140284200441),
  (157, 11097523385), (105, 0), (145, 104109759153), (107, 0),
  (89, 8500853106), (34, 40713623922), (6, 40713099638), (111, 0),
  (112, 0), (113, 0), (74, 58047894649), (157, 38988977529),
  (148, 107440018809), (117, 0), (160, 117160191302), (119, 0),
  (120, 0), (107, 170768164492), (59, 165387109545), (120, 121255811732),
  (82, 129451726989), (103, 121121839345), (120, 130365807238), (80, 134526556806),
  (75, 130248366726), (129, 0), (113, 96727893035), (15, 128872771118),
  (138, 176452957778), (133, 0), (143, 240877465162), (129, 143790543316),
  (79, 6352114132), (7, 6351589876), (98, 169962968249), (112, 95623807373),
  (145, 33429947053), (8, 6351540724), (119, 25410443445), (143, 0),
  (113, 95623808397), (145, 0), (137, 234166813803), (147, 0),
  (148, 0), (54, 153422555690), (147, 120861790429), (82, 129451725005),
  (17, 103201807686), (153, 0), (139, 162071214642), (10, 105135004070),
  (113, 166054037673), (157, 0), (96, 134260266822), (148, 70776623572),
  (80, 6352114132), (55, 157715732665), (133, 96162058413), (83, 129451724973),
  (74, 97235800237)
]

def rootList : List ℕ := [
  0, 1, 7, 9, 10, 12, 15, 20, 23, 26, 34, 35,
  38, 41, 50, 51, 54, 59, 69, 72, 79, 80, 82, 83,
  87, 91, 96, 98, 99, 101, 105, 107, 111, 112, 113, 117,
  119, 120, 129, 133, 143, 145, 147, 148, 153, 157
]

def mkOcc (c : Row) (p : Slot) : Occ := ⟨3 * c.val + p.val, by omega⟩
def occRow (x : Occ) : Row := ⟨x.val / 3, by omega⟩
def occSlot (x : Occ) : Slot := ⟨x.val % 3, by omega⟩

def clauseLit (c : Row) (p : Slot) : ℕ := (baseCl.getD c.val []).getD p.val 0
def occLit (x : Occ) : ℕ := clauseLit (occRow x) (occSlot x)
def occVar (x : Occ) : ℕ := occLit x / 2

def litVal (a : ℕ → Bool) (l : ℕ) : Bool := a (l / 2) != (l % 2 == 1)

def imgLit (f : ℕ → ℕ) (l : ℕ) : ℕ :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

def pullAssign (f : ℕ → ℕ) (m : ℕ) (t : ℕ → Bool) (v : ℕ) : Bool :=
  (m.testBit (f v / 2) != (f v % 2 == 1)) != t v

def parentOf (x : Occ) : Occ := ⟨(forestList.getD x.val (0, 0)).1 % 165, by omega⟩
def modelOf (x : Occ) : ℕ := (forestList.getD x.val (0, 0)).2
def rootOf (k : Fin 46) : Occ := ⟨rootList.getD k.val 0 % 165, by omega⟩
def omitMask (c : Row) : ℕ := omitList.getD c.val 0

def tripleMixed (m : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  let b0 := m.testBit t.1
  let b1 := m.testBit t.2.1
  let b2 := m.testBit t.2.2
  (b0 != b1) || (b0 != b2)

def tripleMixedFlip (m v : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  let b0 := m.testBit t.1 != (t.1 == v)
  let b1 := m.testBit t.2.1 != (t.2.1 == v)
  let b2 := m.testBit t.2.2 != (t.2.2 == v)
  (b0 != b1) || (b0 != b2)

def allExcept : ℕ → List (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ → Bool) → ℕ → Bool
  | _, [], _, _ => true
  | skip, t :: ts, pred, idx =>
    (idx == skip || pred t) && allExcept skip ts pred (idx + 1)

def checkOmitAll : List ℕ → ℕ → Bool
  | [], _ => true
  | m :: ms, idx => allExcept idx tripleList (tripleMixed m) 0 && checkOmitAll ms (idx + 1)

def varAtIdx (x : ℕ) : ℕ :=
  let t := tripleList.getD (x / 3) (0, 0, 0)
  match x % 3 with
  | 0 => t.1
  | 1 => t.2.1
  | _ => t.2.2

def checkForestAll : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => true
  | (p, m) :: rest, x =>
    let ok :=
      if p == x then true
      else
        let vx := varAtIdx x
        let vp := varAtIdx p
        (p < 165) && (vx == vp) &&
        allExcept (p / 3) tripleList (tripleMixed m) 0 &&
        allExcept (x / 3) tripleList (tripleMixedFlip m vp) 0
    ok && checkForestAll rest (x + 1)

def naeAt (F : List (List ℕ)) (a : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
    litVal a ((F.getD c []).getD p 0) ≠ litVal a ((F.getD c []).getD q 0)

def Mixed3 (s : Slot → Bool) : Prop := s 0 ≠ s 1 ∨ s 0 ≠ s 2

def Obstructed (who : Occ → ℕ) : Prop :=
  ∀ (m : ℕ) (t : ℕ → Bool),
    (∀ c : Row, Mixed3 (fun p => m.testBit (occVar (mkOcc c p)) != t (who (mkOcc c p)))) → False

lemma occRow_mkOcc (c : Row) (p : Slot) : occRow (mkOcc c p) = c := by
  apply Fin.ext
  change (3 * c.val + p.val) / 3 = c.val
  omega

lemma occSlot_mkOcc (c : Row) (p : Slot) : occSlot (mkOcc c p) = p := by
  apply Fin.ext
  change (3 * c.val + p.val) % 3 = p.val
  omega

lemma mkOcc_eta (x : Occ) : mkOcc (occRow x) (occSlot x) = x := by
  apply Fin.ext
  change 3 * (x.val / 3) + x.val % 3 = x.val
  omega

lemma base_len : baseCl.length = 55 := by decide +kernel
lemma tripleList_len : tripleList.length = 55 := by decide +kernel
lemma omitList_len : omitList.length = 55 := by decide +kernel
lemma forestList_len : forestList.length = 165 := by decide +kernel

lemma clause_len : ∀ c : Row, (baseCl.getD c.val []).length = 3 := by
  decide +kernel

lemma clause_distinct : ∀ (c : Row) (p q : Slot),
    occVar (mkOcc c p) = occVar (mkOcc c q) → p = q := by
  decide +kernel

lemma occLit_even : ∀ x : Occ, occLit x % 2 = 0 := by
  decide +kernel

lemma occVar_eq_varAtIdx : ∀ x : Occ, occVar x = varAtIdx x.val := by
  decide +kernel

lemma triple_slot (c : Row) :
    let t := tripleList.getD c.val (0, 0, 0)
    occVar (mkOcc c 0) = t.1 ∧ occVar (mkOcc c 1) = t.2.1 ∧ occVar (mkOcc c 2) = t.2.2 := by
  have h : ∀ i : Row,
      occVar (mkOcc i 0) = (tripleList.getD i.val (0, 0, 0)).1 ∧
      occVar (mkOcc i 1) = (tripleList.getD i.val (0, 0, 0)).2.1 ∧
      occVar (mkOcc i 2) = (tripleList.getD i.val (0, 0, 0)).2.2 := by
    decide +kernel
  exact h c

lemma checkOmitAll_ok : checkOmitAll omitList 0 = true := by decide +kernel

lemma checkForestAll_ok : checkForestAll forestList 0 = true := by decide +kernel

lemma root_cover : ∀ x : Occ, ∃ k : Fin 46, parentOf (parentOf x) = rootOf k := by
  decide +kernel

lemma allExcept_spec (skip : ℕ) (pred : ℕ × ℕ × ℕ → Bool) :
    ∀ (L : List (ℕ × ℕ × ℕ)) (idx j : ℕ),
      allExcept skip L pred idx = true → j < L.length → idx + j ≠ skip →
      pred (L.getD j (0, 0, 0)) = true := by
  intro L
  induction L with
  | nil => intro idx j _ hj; cases hj
  | cons t ts ih =>
    intro idx j hall hj hne
    simp only [allExcept, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hall
    cases j with
    | zero =>
      simp only [Nat.add_zero] at hne
      rcases hall.1 with heq | hpred
      · exact False.elim (hne heq)
      · exact hpred
    | succ j' =>
      have hj' : j' < ts.length := Nat.lt_of_succ_lt_succ hj
      have hne' : idx + 1 + j' ≠ skip := by omega
      exact ih (idx + 1) j' hall.2 hj' hne'

lemma checkOmitAll_spec :
    ∀ (ms : List ℕ) (idx j : ℕ),
      checkOmitAll ms idx = true → j < ms.length →
      allExcept (idx + j) tripleList (tripleMixed (ms.getD j 0)) 0 = true := by
  intro ms
  induction ms with
  | nil => intro idx j _ hj; cases hj
  | cons m rest ih =>
    intro idx j hok hj
    simp only [checkOmitAll, Bool.and_eq_true] at hok
    cases j with
    | zero =>
      simpa only [Nat.add_zero, List.getD_cons_zero] using hok.1
    | succ j' =>
      have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
      have hrec := ih (idx + 1) j' hok.2 hj'
      have hidx : idx + 1 + j' = idx + (j' + 1) := by omega
      simpa only [hidx, List.getD_cons_succ] using hrec

lemma checkForestAll_spec :
    ∀ (fs : List (ℕ × ℕ)) (idx j : ℕ),
      checkForestAll fs idx = true → j < fs.length →
      (fs.getD j (0, 0)).1 ≠ idx + j →
      (fs.getD j (0, 0)).1 < 165 ∧
      varAtIdx (idx + j) = varAtIdx (fs.getD j (0, 0)).1 ∧
      allExcept ((fs.getD j (0, 0)).1 / 3) tripleList (tripleMixed (fs.getD j (0, 0)).2) 0 = true ∧
      allExcept ((idx + j) / 3) tripleList (tripleMixedFlip (fs.getD j (0, 0)).2 (varAtIdx (fs.getD j (0, 0)).1)) 0 = true := by
  intro fs
  induction fs with
  | nil => intro idx j _ hj; cases hj
  | cons pm rest ih =>
    rcases pm with ⟨p, m⟩
    intro idx j hok hj hne
    simp only [checkForestAll, Bool.and_eq_true] at hok
    cases j with
    | zero =>
      simp only [Nat.add_zero, List.getD_cons_zero] at hne ⊢
      have hbeq : (p == idx) = false := beq_false_of_ne hne
      have h1 := hok.1
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at h1
      exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩
    | succ j' =>
      have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
      have hidx : idx + 1 + j' = idx + (j' + 1) := by omega
      simp only [List.getD_cons_succ] at hne ⊢
      have hne' : (rest.getD j' (0, 0)).1 ≠ idx + 1 + j' := by omega
      simpa only [hidx] using ih (idx + 1) j' hok.2 hj' hne'

lemma omit_mixed (k c : Row) (hne : c ≠ k) :
    Mixed3 (fun p => (omitMask k).testBit (occVar (mkOcc c p))) := by
  have hk : k.val < omitList.length := by rw [omitList_len]; exact k.isLt
  have hall := checkOmitAll_spec omitList 0 k.val checkOmitAll_ok hk
  simp only [Nat.zero_add] at hall
  have hc : c.val < tripleList.length := by rw [tripleList_len]; exact c.isLt
  have hne' : 0 + c.val ≠ k.val := by
    intro heq
    apply hne
    exact Fin.ext (by omega)
  have hpred := allExcept_spec k.val (tripleMixed (omitList.getD k.val 0)) tripleList 0 c.val hall hc hne'
  obtain ⟨h0, h1, h2⟩ := triple_slot c
  simp only [tripleMixed, Bool.or_eq_true, bne_iff_ne] at hpred
  change (omitList.getD k.val 0).testBit (occVar (mkOcc c 0)) ≠
      (omitList.getD k.val 0).testBit (occVar (mkOcc c 1)) ∨
    (omitList.getD k.val 0).testBit (occVar (mkOcc c 0)) ≠
      (omitList.getD k.val 0).testBit (occVar (mkOcc c 2))
  rw [h0, h1, h2]
  exact hpred

lemma edge_good (x : Occ) (hne : x ≠ parentOf x) :
    occVar x = occVar (parentOf x) ∧
    ∀ c : Row,
      (c ≠ occRow (parentOf x) →
        Mixed3 (fun p => (modelOf x).testBit (occVar (mkOcc c p)))) ∧
      (c ≠ occRow x →
        Mixed3 (fun p => (modelOf x).testBit (occVar (mkOcc c p)) !=
          (occVar (mkOcc c p) == occVar (parentOf x)))) := by
  have hx : x.val < forestList.length := by rw [forestList_len]; exact x.isLt
  have hne1 : (forestList.getD x.val (0, 0)).1 ≠ 0 + x.val := by
    intro heq
    apply hne
    apply Fin.ext
    change x.val = (forestList.getD x.val (0, 0)).1 % 165
    rw [heq, Nat.zero_add, Nat.mod_eq_of_lt x.isLt]
  obtain ⟨hlt, hv, hbase, hflip⟩ := checkForestAll_spec forestList 0 x.val checkForestAll_ok hx hne1
  simp only [Nat.zero_add] at hv hbase hflip
  have hpval : (parentOf x).val = (forestList.getD x.val (0, 0)).1 := by
    change (forestList.getD x.val (0, 0)).1 % 165 = _
    exact Nat.mod_eq_of_lt hlt
  have hvp : occVar (parentOf x) = varAtIdx (forestList.getD x.val (0, 0)).1 := by
    rw [occVar_eq_varAtIdx, hpval]
  refine ⟨?_, ?_⟩
  · rw [occVar_eq_varAtIdx, hvp]
    exact hv
  · intro c
    have hc : c.val < tripleList.length := by rw [tripleList_len]; exact c.isLt
    obtain ⟨h0, h1, h2⟩ := triple_slot c
    refine ⟨?_, ?_⟩
    · intro hnc
      have hne' : 0 + c.val ≠ (forestList.getD x.val (0, 0)).1 / 3 := by
        intro heq
        apply hnc
        apply Fin.ext
        change c.val = (parentOf x).val / 3
        rw [hpval]
        omega
      have hpred := allExcept_spec _ _ tripleList 0 c.val hbase hc hne'
      simp only [tripleMixed, Bool.or_eq_true, bne_iff_ne] at hpred
      change (modelOf x).testBit (occVar (mkOcc c 0)) ≠
          (modelOf x).testBit (occVar (mkOcc c 1)) ∨
        (modelOf x).testBit (occVar (mkOcc c 0)) ≠
          (modelOf x).testBit (occVar (mkOcc c 2))
      rw [h0, h1, h2]
      exact hpred
    · intro hnc
      have hne' : 0 + c.val ≠ x.val / 3 := by
        intro heq
        apply hnc
        apply Fin.ext
        change c.val = x.val / 3
        omega
      have hpred := allExcept_spec _ _ tripleList 0 c.val hflip hc hne'
      simp only [tripleMixedFlip, Bool.or_eq_true, bne_iff_ne] at hpred
      change ((modelOf x).testBit (occVar (mkOcc c 0)) !=
          (occVar (mkOcc c 0) == occVar (parentOf x))) ≠
        ((modelOf x).testBit (occVar (mkOcc c 1)) !=
          (occVar (mkOcc c 1) == occVar (parentOf x))) ∨
        ((modelOf x).testBit (occVar (mkOcc c 0)) !=
          (occVar (mkOcc c 0) == occVar (parentOf x))) ≠
        ((modelOf x).testBit (occVar (mkOcc c 2)) !=
          (occVar (mkOcc c 2) == occVar (parentOf x)))
      rw [h0, h1, h2, hvp]
      exact hpred

lemma force_parent (who : Occ → ℕ)
    (consistent : ∀ i j : Occ, who i = who j → occVar i = occVar j)
    (bad : Obstructed who) (x : Occ) : who x = who (parentOf x) := by
  by_contra hne
  have hxne : x ≠ parentOf x := fun eq => hne (congrArg who eq)
  obtain ⟨hsame, hcheck⟩ := edge_good x hxne
  let t : ℕ → Bool := fun v => v == who (parentOf x)
  apply bad (modelOf x) t
  intro c
  by_cases hhit : ∃ p : Slot, who (mkOcc c p) = who (parentOf x)
  · obtain ⟨p, hp⟩ := hhit
    have huniq (q : Slot) (hv : occVar (mkOcc c q) = occVar (parentOf x)) : q = p :=
      clause_distinct c q p (hv.trans (consistent _ _ hp).symm)
    have haway : c ≠ occRow x := by
      rintro rfl
      have hq := huniq (occSlot x) (by simpa only [mkOcc_eta] using hsame)
      rw [← hq, mkOcc_eta] at hp
      exact hne hp
    have hagree (q : Slot) : t (who (mkOcc c q)) = (occVar (mkOcc c q) == occVar (parentOf x)) := by
      by_cases hv : occVar (mkOcc c q) = occVar (parentOf x)
      · have hw : who (mkOcc c q) = who (parentOf x) := (huniq q hv) ▸ hp
        simp [t, hw, hv]
      · have hw : who (mkOcc c q) ≠ who (parentOf x) := fun eq => hv (consistent _ _ eq)
        simp [t, hw, hv]
    simpa only [hagree] using (hcheck c).2 haway
  · have hmiss (p : Slot) : who (mkOcc c p) ≠ who (parentOf x) := fun eq => hhit ⟨p, eq⟩
    have haway : c ≠ occRow (parentOf x) := by
      rintro rfl
      exact hmiss (occSlot (parentOf x)) (congrArg who (mkOcc_eta _))
    have hoff (p : Slot) : t (who (mkOcc c p)) = false := beq_false_of_ne (hmiss p)
    simpa only [hoff, Bool.bne_false] using (hcheck c).1 haway

lemma imgLit_div (f : ℕ → ℕ) (l : ℕ) : imgLit f l / 2 = f (l / 2) / 2 := by
  unfold imgLit
  omega

lemma pullAssign_val (f : ℕ → ℕ) (m : ℕ) (t : ℕ → Bool) (l : ℕ) :
    litVal (pullAssign f m t) l = (litVal m.testBit (imgLit f l) != t (l / 2)) := by
  have hsign : (imgLit f l % 2 == 1) = ((f (l / 2) % 2 == 1) != (l % 2 == 1)) := by
    have hrem : imgLit f l % 2 = (f (l / 2) % 2 + l % 2) % 2 := by unfold imgLit; omega
    have ha : f (l / 2) % 2 = 0 ∨ f (l / 2) % 2 = 1 := by omega
    have hb : l % 2 = 0 ∨ l % 2 = 1 := by omega
    rw [hrem]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> rfl
  simp only [litVal, pullAssign, imgLit_div, hsign]
  cases m.testBit (f (l / 2) / 2) <;> cases (f (l / 2) % 2 == 1) <;>
    cases (l % 2 == 1) <;> cases t (l / 2) <;> rfl

lemma litVal_even (m : ℕ) (x : Occ) :
    litVal m.testBit (occLit x) = m.testBit (occVar x) := by
  simp only [litVal, occVar, occLit_even x]
  cases m.testBit (occLit x / 2) <;> rfl

lemma no_rep {n : ℕ} (dest : Fin n → Row) (owner : Fin n → Slot → ℕ)
    (f : ℕ → ℕ) (hsize : n ≤ 55)
    (hbound : ∀ c p, owner c p < n)
    (hused : ∀ v : Fin n, ∃ c p, owner c p = v.val)
    (hproj : ∀ c p, f (owner c p) / 2 = occVar (mkOcc (dest c) p))
    (hbad : ∀ (m : ℕ) (t : ℕ → Bool),
      (∀ c, Mixed3 (fun p => m.testBit (occVar (mkOcc (dest c) p)) != t (owner c p))) → False) :
    False := by
  classical
  have hsurj : Function.Surjective dest := by
    intro k
    by_contra hmiss
    apply hbad (omitMask k) (fun _ => false)
    intro c
    have hne : dest c ≠ k := fun heq => hmiss ⟨c, heq⟩
    simpa only [Bool.bne_false] using omit_mixed k (dest c) hne
  have hge := Fintype.card_le_of_surjective dest hsurj
  simp only [Fintype.card_fin] at hge
  have hbij := (Fintype.bijective_iff_surjective_and_card dest).2
    ⟨hsurj, by simpa only [Fintype.card_fin] using Nat.le_antisymm hsize hge⟩
  let e := Equiv.ofBijective dest hbij
  let who (i : Occ) : ℕ := owner (e.symm (occRow i)) (occSlot i)
  have hwho (c : Fin n) (p : Slot) : who (mkOcc (dest c) p) = owner c p := by
    change owner (e.symm (occRow (mkOcc (e c) p))) (occSlot (mkOcc (e c) p)) = _
    rw [occRow_mkOcc, occSlot_mkOcc, e.symm_apply_apply]
  have himg (i : Occ) : f (who i) / 2 = occVar i := by
    have hi := hproj (e.symm (occRow i)) (occSlot i)
    change f (who i) / 2 = occVar (mkOcc (e (e.symm (occRow i))) (occSlot i)) at hi
    simpa only [e.apply_symm_apply, mkOcc_eta] using hi
  have hcons (i j : Occ) (h : who i = who j) : occVar i = occVar j := by
    rw [← himg i, ← himg j, h]
  have hobs : Obstructed who := by
    intro m t hgood
    apply hbad m t
    intro c
    simpa only [hwho] using hgood (dest c)
  have hstep (i : Occ) : who (parentOf i) = who i := (force_parent who hcons hobs i).symm
  let rep (k : Fin 46) : Fin n := ⟨who (rootOf k), hbound _ _⟩
  have hcov : Function.Surjective rep := by
    intro v
    obtain ⟨c, p, hp⟩ := hused v
    obtain ⟨k, hk⟩ := root_cover (mkOcc (dest c) p)
    refine ⟨k, Fin.ext ?_⟩
    change who (rootOf k) = v.val
    rw [← hk, hstep, hstep, hwho]
    exact hp
  have hle := Fintype.card_le_of_surjective rep hcov
  simp only [Fintype.card_fin] at hle
  omega

lemma no_fold (Cp : List (List ℕ)) (f : ℕ → ℕ)
    (hbound : ∀ c < Cp.length, ∀ p < (Cp.getD c []).length, (Cp.getD c []).getD p 0 / 2 < Cp.length)
    (hused : ∀ v < Cp.length, ∃ c < Cp.length, ∃ p < (Cp.getD c []).length, (Cp.getD c []).getD p 0 / 2 = v)
    (hbad : ¬ ∃ a, ∀ c < Cp.length, naeAt Cp a c)
    (honto : ∀ c < Cp.length, ∃ d < baseCl.length, (Cp.getD c []).map (imgLit f) = baseCl.getD d [])
    (hsize : Cp.length ≤ 55) : False := by
  classical
  have hm (c : Fin Cp.length) : ∃ d : Row, (Cp.getD c.val []).map (imgLit f) = baseCl.getD d.val [] := by
    obtain ⟨d, hd, h⟩ := honto c.val c.isLt
    rw [base_len] at hd
    exact ⟨⟨d, hd⟩, h⟩
  choose dest hdest using hm
  have hlen (c : Fin Cp.length) : (Cp.getD c.val []).length = 3 := by
    have heq := congrArg List.length (hdest c)
    rw [List.length_map, clause_len] at heq
    exact heq
  let src (c : Fin Cp.length) (p : Slot) : ℕ := (Cp.getD c.val []).getD p.val 0
  let owner (c : Fin Cp.length) (p : Slot) : ℕ := src c p / 2
  have hp (c : Fin Cp.length) (p : Slot) : p.val < (Cp.getD c.val []).length := by
    rw [hlen c]
    exact p.isLt
  have himage (c : Fin Cp.length) (p : Slot) : imgLit f (src c p) = occLit (mkOcc (dest c) p) := by
    have heq := congrArg (fun row : List ℕ => row.getD p.val (imgLit f 0)) (hdest c)
    change ((Cp.getD c.val []).map (imgLit f)).getD p.val (imgLit f 0) =
      (baseCl.getD (dest c).val []).getD p.val (imgLit f 0) at heq
    rw [List.getD_map] at heq
    have hq : p.val < (baseCl.getD (dest c).val []).length := by
      rw [clause_len]
      exact p.isLt
    simpa only [occLit, clauseLit, occRow_mkOcc, occSlot_mkOcc, src,
      List.getD_eq_getElem _ _ hq] using heq
  apply no_rep dest owner f hsize
  · exact fun c p => hbound c.val c.isLt p.val (hp c p)
  · intro v
    obtain ⟨c, hc, p, hlp, heq⟩ := hused v.val v.isLt
    exact ⟨⟨c, hc⟩, ⟨p, by simpa only [hlen ⟨c, hc⟩] using hlp⟩, heq⟩
  · intro c p
    change f (src c p / 2) / 2 = occLit (mkOcc (dest c) p) / 2
    rw [← himage, imgLit_div]
  · intro m t hmix
    apply hbad
    refine ⟨pullAssign f m t, ?_⟩
    intro c hc
    let i : Fin Cp.length := ⟨c, hc⟩
    have heq (p : Slot) : litVal (pullAssign f m t) (src i p) =
        (m.testBit (occVar (mkOcc (dest i) p)) != t (owner i p)) := by
      rw [pullAssign_val, himage, litVal_even]
    obtain h | h := hmix i
    · exact ⟨0, hp i 0, 1, hp i 1, fun h01 => h ((heq 0).symm.trans (h01.trans (heq 1)))⟩
    · exact ⟨0, hp i 0, 2, hp i 2, fun h02 => h ((heq 0).symm.trans (h02.trans (heq 2)))⟩

end PEqualNP.Outside.L_lib_25913_aux

theorem PEqualNP.Outside.L_lib_25913 : ¬ (
∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [2, 6, 8], [4, 10, 12], [2, 14, 10], [0, 16, 18], [4, 20, 22], [0, 24, 26], [0, 12, 28], [2, 30, 32], [4, 8, 34], [2, 18, 36], [2, 38, 40], [4, 32, 42], [4, 40, 44], [46, 48, 18], [10, 50, 34], [46, 22, 52], [6, 38, 54], [46, 34, 56], [10, 32, 44], [6, 52, 50], [46, 44, 2], [6, 56, 4], [58, 20, 60], [48, 24, 62], [48, 60, 56], [14, 38, 64], [58, 66, 44], [16, 68, 28], [16, 42, 62], [26, 70, 36], [20, 54, 68], [20, 66, 24], [62, 70, 40], [68, 12, 56], [62, 18, 50], [62, 38, 4], [68, 34, 30], [62, 56, 72], [36, 64, 22], [54, 50, 44], [54, 66, 12], [54, 64, 48], [74, 30, 4], [24, 60, 6], [74, 38, 10], [24, 34, 18], [12, 22, 6], [30, 18, 10], [8, 72, 46], [8, 66, 22], [12, 34, 14], [30, 56, 20], [72, 64, 34], [60, 44, 62]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 55
) := by
  intro h
  obtain ⟨Cp, f, ⟨⟨hbound, hused⟩, hbad, _, honto⟩, hsize⟩ := h PEqualNP.Outside.L_lib_25913_aux.baseCl rfl
  exact PEqualNP.Outside.L_lib_25913_aux.no_fold Cp f hbound hused hbad honto hsize
