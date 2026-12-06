import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25907

def cl0 : List (List ℕ) :=
  [[1, 3, 5], [7, 9, 11], [13, 15, 16], [18, 20, 6], [23, 24, 11], [7, 27, 29], [15, 23, 30], [32, 9, 6], [33, 35, 37], [39, 30, 37], [41, 2, 42], [24, 19, 5], [19, 23, 44], [46, 48, 50], [53, 15, 54], [57, 59, 44], [61, 11, 63], [64, 16, 37], [55, 67, 18], [69, 70, 23], [67, 8, 71], [64, 37, 48], [2, 63, 26], [73, 57, 47], [6, 42, 63], [0, 23, 9], [75, 18, 15], [60, 77, 79], [54, 36, 81], [34, 23, 10], [18, 83, 26], [46, 63, 58], [70, 76, 12], [67, 23, 14], [84, 53, 87], [21, 56, 0], [72, 83, 88], [27, 63, 40], [85, 8, 53], [91, 87, 49], [67, 74, 13], [13, 78, 93], [48, 94, 34], [13, 92, 14], [40, 23, 96], [25, 40, 11], [33, 4, 75], [51, 19, 74], [5, 6, 53], [34, 46, 73], [82, 74, 28], [90, 70, 0], [1, 4, 85], [56, 53, 69], [82, 58, 74], [21, 98, 35], [12, 36, 78], [72, 43, 94], [36, 33, 48], [85, 88, 56], [58, 5, 6], [94, 70, 97], [84, 39, 36], [23, 84, 63], [82, 16, 58], [64, 44, 94], [26, 68, 83], [99, 81, 11], [63, 39, 52], [79, 23, 5]]

def missMasks : List ℕ :=
  [1124440062214112, 1122242512178498, 1109286008931611, 1016371769679837, 1124305172835362, 857725327900125, 1122243722763234, 859266094129045, 1124050424282149, 1111345448428593, 1091758249362266, 1124305172839458, 1122252242961438, 1113680045475166, 1122243722763874, 1124033512717348, 1018337186986956, 1088843792907300, 1122243588545122, 1053771606703052, 875689914833550, 1021868791225290, 1124509855432674, 1121782681435173, 1112505215526921, 1125540711537626, 1091567838381602, 1051324146424780, 525072125215070, 1112436502211593, 1115509802730846, 1125830617596442, 1018613138635724, 1125227040779293, 927839072201753, 1113542841418782, 876840898976413, 1124524487745564, 1125540711500362, 842795286865250, 1125269923342348, 1123965069310028, 1018253224425949, 1112513780229777, 1115517187859506, 1122241572691938, 1125132484388876, 1113447144179038, 1125540644424650, 1125830625985050, 857725361438173, 952852823321609, 1091704753111372, 998391747837412, 1113309571007838, 1113542841942046, 1109286008931675, 1112505188263945, 1122200170612062, 1112436762389513, 1124048788372517, 883257311669705, 1123982786247717, 1125789815407578, 1109286008931355, 1124033516911652, 1016001147305461, 856781995032545, 1123982786804773, 1125540644436940]

def splitTable : List (ℕ × List ℕ) :=
  [(16, [1125132484455436, 1124050424216613, 1122200170546526]), (20, [1122242647482338, 1089197829088309]), (23, [1121781607693349, 1125547149754970]), (33, [854867779165069, 1125227040779293]), (36, [878632700198365, 1122472019771470, 1125830625985050]), (39, [987148795627411, 1110385520559451]), (47, [1023994795830729, 877751485447861]), (0, [1120278910608397, 1124440062214112, 1122224996781402, 1109286545785887, 1113542841943070, 1120347632182816]), (4, [917938953726977, 1112505752415249, 1125540711537626]), (13, [1109149092234257, 1115509668513118, 994286866652581]), (17, [1124050424282149, 1110787066997769, 1018253224295901]), (24, [1113697225885022, 1021868791208906, 1018253224425949]), (28, [1113543110378526, 1122476650807646, 858166448265885]), (29, [1124032413826084, 1124033512717348, 1122244324115290, 1109149106848795]), (35, [1051564664609740, 866726536007133, 853750953466765]), (5, [1122493767226190, 1122240897404226, 1124306246577186, 1122217815593934, 1122242511654210, 1122242646433730, 1112436502211593, 1110787100552233, 1053521559075820]), (6, [1100229197972770, 1121971388456204, 1091202514336805, 1091567838382050, 1100505141790626]), (7, [1124373732932322, 1122243722763106, 1015985816567269, 1091567838644002, 1125227040779549, 1091567838381602]), (37, [1124170411719692, 1091421301982562, 1113404060271966, 1091567838381602, 857725361438173]), (42, [1115645106887626, 1100500846117198, 1110787360730121, 1117818154272093, 1121783763008549])]

def naeL (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
    (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
    (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))

def img (f : ℕ → ℕ) (l : ℕ) : ℕ :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

def evalLit (A : ℕ → Bool) (l : ℕ) : Bool :=
  A (l / 2) != (l % 2 == 1)

def bitAt (m v : ℕ) : Bool :=
  ((m / 2 ^ v) % 2) == 1

def naeClauseB (A : ℕ → Bool) (c : List ℕ) : Bool :=
  match c with
  | [l0, l1, l2] =>
      let b0 := evalLit A l0
      let b1 := evalLit A l1
      let b2 := evalLit A l2
      (b0 != b1) || (b0 != b2)
  | _ => false

def checkMissRow (d0 m : ℕ) : Bool :=
  (List.range 70).all fun d =>
    d == d0 || naeClauseB (bitAt m) (cl0.getD d [])

def checkAllMiss : Bool :=
  (List.range 70).all fun d0 =>
    checkMissRow d0 (missMasks.getD d0 0)

def occClauses (u : ℕ) : List ℕ :=
  (List.range 70).filter fun d => (cl0.getD d []).any fun l => l / 2 == u

def bitCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => (m % 2) + bitCount k (m / 2)

def checkOtherClauses (u w : ℕ) : Bool :=
  (List.range 70).all fun d =>
    ((cl0.getD d []).any fun l => l / 2 == u) || naeClauseB (bitAt w) (cl0.getD d [])

def checkOccClauses (u : ℕ) (occs : List ℕ) (sm w : ℕ) (swap : Bool) : Bool :=
  (List.range occs.length).all fun idx =>
    let d := occs.getD idx 0
    let flip := (bitAt sm idx) != swap
    let A : ℕ → Bool := fun x => if x == u then bitAt w x != flip else bitAt w x
    naeClauseB A (cl0.getD d [])

def checkVarSplits (u : ℕ) (ws : List ℕ) : Bool :=
  let occs := occClauses u
  let k := occs.length
  ws.all (checkOtherClauses u) &&
  (List.range (2 ^ k)).all fun sm =>
    let pc := bitCount k sm
    (pc < 2 || k - 2 < pc) ||
    ws.any fun w => checkOccClauses u occs sm w false || checkOccClauses u occs sm w true

def checkAllSplits : Bool :=
  splitTable.all fun p => checkVarSplits p.1 p.2

def varBound (u : ℕ) : ℕ :=
  if splitTable.any (fun p => p.1 == u) then 1 else (occClauses u).length / 2

theorem h_allMiss : checkAllMiss = true := by decide
theorem h_allSplits : checkAllSplits = true := by decide
theorem h_cl0_len : cl0.length = 70 := by decide

theorem h_cl0_clause_len_b :
    (List.range 70).all (fun d => (cl0.getD d []).length == 3) = true := by decide

theorem h_cl0_vars_lt_b :
    (List.range 70).all (fun d => (List.range 3).all (fun p => (cl0.getD d []).getD p 0 / 2 < 50)) = true := by decide

theorem h_cl0_vars_distinct_b :
    (List.range 70).all (fun d => (List.range 3).all (fun p => (List.range 3).all (fun q =>
      p == q || (cl0.getD d []).getD p 0 / 2 != (cl0.getD d []).getD q 0 / 2))) = true := by decide

theorem h_sum_varBound : ((List.range 50).map varBound).sum = 69 := by decide

lemma cl0_clause_len (d : ℕ) (hd : d < 70) : (cl0.getD d []).length = 3 := by
  have h := List.all_eq_true.mp h_cl0_clause_len_b d (List.mem_range.mpr hd)
  exact beq_iff_eq.mp h

lemma cl0_vars_lt (d : ℕ) (hd : d < 70) (p : ℕ) (hp : p < 3) :
    (cl0.getD d []).getD p 0 / 2 < 50 := by
  have h1 := List.all_eq_true.mp h_cl0_vars_lt_b d (List.mem_range.mpr hd)
  have h2 := List.all_eq_true.mp h1 p (List.mem_range.mpr hp)
  exact of_decide_eq_true h2

lemma cl0_vars_distinct (d : ℕ) (hd : d < 70) (p q : ℕ) (hp : p < 3) (hq : q < 3) (hpq : p ≠ q) :
    (cl0.getD d []).getD p 0 / 2 ≠ (cl0.getD d []).getD q 0 / 2 := by
  have h1 := List.all_eq_true.mp h_cl0_vars_distinct_b d (List.mem_range.mpr hd)
  have h2 := List.all_eq_true.mp h1 p (List.mem_range.mpr hp)
  have h3 := List.all_eq_true.mp h2 q (List.mem_range.mpr hq)
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h3
  rcases h3 with rfl | hne
  · exact absurd rfl hpq
  · exact hne

lemma naeClauseB_sound (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ)
    (h : naeClauseB A (F.getD c []) = true) : naeL F A c := by
  unfold naeClauseB at h
  cases hc : F.getD c [] with
  | nil => rw [hc] at h; simp at h
  | cons l0 t1 =>
    cases t1 with
    | nil => rw [hc] at h; simp at h
    | cons l1 t2 =>
      cases t2 with
      | nil => rw [hc] at h; simp at h
      | cons l2 t3 =>
        cases t3 with
        | cons _ _ => rw [hc] at h; simp at h
        | nil =>
          rw [hc] at h
          simp only [Bool.or_eq_true, bne_iff_ne] at h
          unfold naeL
          rw [hc]
          rcases h with h01 | h02
          · refine ⟨0, by simp, 1, by simp, ?_⟩
            simpa [evalLit] using h01
          · refine ⟨0, by simp, 2, by simp, ?_⟩
            simpa [evalLit] using h02

lemma img_div2 (f : ℕ → ℕ) (l : ℕ) : img f l / 2 = f (l / 2) / 2 := by
  unfold img
  omega

lemma img_mod2 (f : ℕ → ℕ) (l : ℕ) : img f l % 2 = (f (l / 2) % 2 + l % 2) % 2 := by
  unfold img
  omega

lemma evalLit_img (A : ℕ → Bool) (f : ℕ → ℕ) (l : ℕ) :
    evalLit (fun v => evalLit A (f v)) l = evalLit A (img f l) := by
  unfold evalLit
  rw [img_div2, img_mod2]
  have h1 : f (l / 2) % 2 = 0 ∨ f (l / 2) % 2 = 1 := by omega
  have h2 : l % 2 = 0 ∨ l % 2 = 1 := by omega
  cases hA : A (f (l / 2) / 2) <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [hA, h1, h2]

lemma getD_map_eq (l : List ℕ) (g : ℕ → ℕ) (p : ℕ) (hp : p < l.length) :
    (l.map g).getD p 0 = g (l.getD p 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hp), List.getD_eq_getElem _ _ hp, List.getElem_map]

lemma naeL_pullback (Cp : List (List ℕ)) (f : ℕ → ℕ) (A A' : ℕ → Bool) (c d : ℕ)
    (hmap : (Cp.getD c []).map (img f) = cl0.getD d [])
    (hagree : ∀ p < (Cp.getD c []).length,
      evalLit A' ((Cp.getD c []).getD p 0) = evalLit A (img f ((Cp.getD c []).getD p 0)))
    (hnae : naeL cl0 A d) : naeL Cp A' c := by
  have hlen : (Cp.getD c []).length = (cl0.getD d []).length := by
    rw [← hmap, List.length_map]
  rcases hnae with ⟨p, hp, q, hq, hne⟩
  have hp' : p < (Cp.getD c []).length := hlen.symm ▸ hp
  have hq' : q < (Cp.getD c []).length := hlen.symm ▸ hq
  refine ⟨p, hp', q, hq', ?_⟩
  have hp_eq : (cl0.getD d []).getD p 0 = img f ((Cp.getD c []).getD p 0) := by
    rw [← hmap, getD_map_eq _ _ _ hp']
  have hq_eq : (cl0.getD d []).getD q 0 = img f ((Cp.getD c []).getD q 0) := by
    rw [← hmap, getD_map_eq _ _ _ hq']
  have h1 := hagree p hp'
  have h2 := hagree q hq'
  unfold evalLit at h1 h2
  rw [h1, h2, ← hp_eq, ← hq_eq]
  exact hne

lemma minl_cl0 (d0 : ℕ) (hd0 : d0 < 70) :
    ∃ A : ℕ → Bool, ∀ d < 70, d ≠ d0 → naeL cl0 A d := by
  refine ⟨bitAt (missMasks.getD d0 0), fun d hd hne => ?_⟩
  have h1 := List.all_eq_true.mp h_allMiss d0 (List.mem_range.mpr hd0)
  have h2 := List.all_eq_true.mp h1 d (List.mem_range.mpr hd)
  simp only [Bool.or_eq_true, beq_iff_eq] at h2
  rcases h2 with rfl | hsat
  · exact absurd rfl hne
  · exact naeClauseB_sound cl0 _ d hsat

def packBits : (ℕ → Bool) → ℕ → ℕ
  | _, 0 => 0
  | P, k + 1 => (if P 0 then 1 else 0) + 2 * packBits (fun i => P (i + 1)) k

lemma packBits_lt (P : ℕ → Bool) : ∀ k, packBits P k < 2 ^ k
  | 0 => by simp [packBits]
  | k + 1 => by
      have ih := packBits_lt (fun i => P (i + 1)) k
      simp only [packBits, pow_succ]
      cases P 0 <;> simp <;> omega

lemma bitAt_packBits (P : ℕ → Bool) :
    ∀ k idx, idx < k → bitAt (packBits P k) idx = P idx
  | 0, _, h => by omega
  | k + 1, 0, _ => by
      simp only [packBits, bitAt, pow_zero, Nat.div_one]
      cases P 0 <;> simp
  | k + 1, idx + 1, h => by
      have ih := bitAt_packBits (fun i => P (i + 1)) k idx (by omega)
      simp only [packBits, bitAt] at ih ⊢
      have hdiv : ((if P 0 then 1 else 0) + 2 * packBits (fun i => P (i + 1)) k) / 2 ^ (idx + 1) =
          packBits (fun i => P (i + 1)) k / 2 ^ idx := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        have h2 : ((if P 0 then 1 else 0) + 2 * packBits (fun i => P (i + 1)) k) / 2 =
            packBits (fun i => P (i + 1)) k := by
          cases P 0
          · simp
          · simp
            omega
        rw [h2]
      rw [hdiv]
      exact ih

lemma bitCount_packBits (P : ℕ → Bool) :
    ∀ k, bitCount k (packBits P k) = ((Finset.range k).filter (fun i => P i = true)).card
  | 0 => by simp [bitCount]
  | k + 1 => by
      have ih := bitCount_packBits (fun i => P (i + 1)) k
      simp only [packBits, bitCount]
      have hmod : ((if P 0 then 1 else 0) + 2 * packBits (fun i => P (i + 1)) k) % 2 =
          if P 0 then 1 else 0 := by
        cases P 0 <;> simp
      have hdiv : ((if P 0 then 1 else 0) + 2 * packBits (fun i => P (i + 1)) k) / 2 =
          packBits (fun i => P (i + 1)) k := by
        cases P 0
        · simp
        · simp
          omega
      rw [hmod, hdiv, ih]
      have hcard : ((Finset.range (k + 1)).filter (fun i => P i = true)).card =
          (if P 0 then 1 else 0) + ((Finset.range k).filter (fun i => P (i + 1) = true)).card := by
        rw [Finset.range_eq_Ico]
        have hsplit : Finset.Ico 0 (k + 1) = insert 0 ((Finset.range k).image (· + 1)) := by
          ext x
          simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
          constructor
          · intro hx
            cases x with
            | zero => exact Or.inl rfl
            | succ y => exact Or.inr ⟨y, by omega, rfl⟩
          · rintro (rfl | ⟨y, hy, rfl⟩) <;> omega
        rw [hsplit, Finset.filter_insert]
        have hnotmem : (0 : ℕ) ∉ ((Finset.range k).image (· + 1)).filter (fun i => P i = true) := by
          simp
        have himg : (((Finset.range k).image (· + 1)).filter (fun i => P i = true)).card =
            ((Finset.range k).filter (fun i => P (i + 1) = true)).card := by
          rw [Finset.filter_image]
          exact Finset.card_image_of_injective _ (fun a b h => by omega)
        cases h0 : P 0 <;> simp [hnotmem, himg, Nat.add_comm]
      omega

lemma sum_varBound_fin : (Finset.univ : Finset (Fin 50)).sum (fun u => varBound u.val) = 69 := by
  have h1 : (Finset.univ : Finset (Fin 50)).sum (fun u => varBound u.val) =
      (Finset.range 50).sum varBound := by
    rw [Fin.sum_univ_eq_sum_range]
  rw [h1]
  have h2 : (Finset.range 50).sum varBound = ((List.range 50).map varBound).sum := by
    rw [← List.sum_toFinset _ (List.nodup_range)]
    congr 1
  rw [h2, h_sum_varBound]

lemma occClauses_nodup (u : ℕ) : (occClauses u).Nodup :=
  List.Nodup.filter _ List.nodup_range

lemma mem_occClauses_iff (u d : ℕ) :
    d ∈ occClauses u ↔ d < 70 ∧ ∃ p < 3, (cl0.getD d []).getD p 0 / 2 = u := by
  unfold occClauses
  rw [List.mem_filter, List.mem_range, List.any_eq_true]
  constructor
  · rintro ⟨hd, l, hl, hlu⟩
    rw [beq_iff_eq] at hlu
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hl
    have hlen := cl0_clause_len d hd
    refine ⟨hd, p, hlen ▸ hp, ?_⟩
    rw [List.getD_eq_getElem _ _ hp]
    exact hlu
  · rintro ⟨hd, p, hp, hpu⟩
    have hlen := cl0_clause_len d hd
    have hp' : p < (cl0.getD d []).length := hlen.symm ▸ hp
    refine ⟨hd, (cl0.getD d []).getD p 0, ?_, beq_iff_eq.mpr hpu⟩
    rw [List.getD_eq_getElem _ _ hp']
    exact List.getElem_mem hp'

lemma main_refute
    (Cp : List (List ℕ)) (f : ℕ → ℕ)
    (hsq1 : ∀ c : ℕ, c < Cp.length → ∀ p : ℕ, p < (Cp.getD c []).length → (Cp.getD c []).getD p 0 / 2 < Cp.length)
    (hsq2 : ∀ v : ℕ, v < Cp.length → ∃ c : ℕ, c < Cp.length ∧ ∃ p : ℕ, p < (Cp.getD c []).length ∧ (Cp.getD c []).getD p 0 / 2 = v)
    (hbad : ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cp.length → naeL Cp A c)
    (honto : ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < cl0.length ∧ (Cp.getD c []).map (img f) = cl0.getD d [])
    (hlen : Cp.length ≤ 70) : False := by
  classical
  let dMap : ℕ → ℕ := fun c => if hc : c < Cp.length then Classical.choose (honto c hc) else 0
  have hdMap_lt : ∀ c < Cp.length, dMap c < 70 := by
    intro c hc
    have hs := Classical.choose_spec (honto c hc)
    dsimp only [dMap]
    split_ifs
    exact h_cl0_len ▸ hs.1
  have hdMap_eq : ∀ c < Cp.length, (Cp.getD c []).map (img f) = cl0.getD (dMap c) [] := by
    intro c hc
    have hs := Classical.choose_spec (honto c hc)
    dsimp only [dMap]
    split_ifs
    exact hs.2
  have hdMap_surj : ∀ d0 < 70, ∃ c < Cp.length, dMap c = d0 := by
    intro d0 hd0
    by_contra hno
    push Not at hno
    obtain ⟨A, hA⟩ := minl_cl0 d0 hd0
    apply hbad
    refine ⟨fun v => evalLit A (f v), fun c hc => ?_⟩
    exact naeL_pullback Cp f A (fun v => evalLit A (f v)) c (dMap c) (hdMap_eq c hc)
      (fun p _ => evalLit_img A f _) (hA (dMap c) (hdMap_lt c hc) (hno c hc))
  let dFin : Fin Cp.length → Fin 70 := fun c => ⟨dMap c.val, hdMap_lt c.val c.isLt⟩
  have hdFin_surj : Function.Surjective dFin := by
    intro d0
    obtain ⟨c, hc, hcd⟩ := hdMap_surj d0.val d0.isLt
    exact ⟨⟨c, hc⟩, Fin.ext hcd⟩
  have h70_le : 70 ≤ Cp.length := by
    have hcard := Fintype.card_le_of_surjective dFin hdFin_surj
    simpa using hcard
  have hCp_len : Cp.length = 70 := Nat.le_antisymm hlen h70_le
  let dFin70 : Fin 70 → Fin 70 := fun c => ⟨dMap c.val, hdMap_lt c.val (by omega)⟩
  have hdFin70_surj : Function.Surjective dFin70 := by
    intro d0
    obtain ⟨c, hc, hcd⟩ := hdMap_surj d0.val d0.isLt
    exact ⟨⟨c, by omega⟩, Fin.ext hcd⟩
  have hdFin70_inj : Function.Injective dFin70 :=
    Finite.injective_iff_surjective.mpr hdFin70_surj
  have hdMap_inj : ∀ c1 < 70, ∀ c2 < 70, dMap c1 = dMap c2 → c1 = c2 := by
    intro c1 hc1 c2 hc2 heq
    have h := hdFin70_inj (a₁ := ⟨c1, hc1⟩) (a₂ := ⟨c2, hc2⟩) (Fin.ext heq)
    exact congrArg Fin.val h
  let cOf : ℕ → ℕ := fun d => if hd : d < 70 then Classical.choose (hdMap_surj d hd) else 0
  have hcOf_lt : ∀ d < 70, cOf d < 70 := by
    intro d hd
    have hs := Classical.choose_spec (hdMap_surj d hd)
    dsimp only [cOf]
    split_ifs
    exact hCp_len ▸ hs.1
  have hdMap_cOf : ∀ d < 70, dMap (cOf d) = d := by
    intro d hd
    have hs := Classical.choose_spec (hdMap_surj d hd)
    dsimp only [cOf]
    split_ifs
    exact hs.2
  have hcOf_dMap : ∀ c < 70, cOf (dMap c) = c := by
    intro c hc
    have hd := hdMap_lt c (hCp_len ▸ hc)
    exact hdMap_inj (cOf (dMap c)) (hcOf_lt _ hd) c hc (hdMap_cOf _ hd)
  have hCp_map : ∀ d < 70, (Cp.getD (cOf d) []).map (img f) = cl0.getD d [] := by
    intro d hd
    have h1 := hdMap_eq (cOf d) (hCp_len ▸ hcOf_lt d hd)
    rwa [hdMap_cOf d hd] at h1
  have hCp_clen : ∀ c < 70, (Cp.getD c []).length = 3 := by
    intro c hc
    have h1 := hdMap_eq c (hCp_len ▸ hc)
    have h2 : ((Cp.getD c []).map (img f)).length = (cl0.getD (dMap c) []).length := congrArg List.length h1
    rw [List.length_map, cl0_clause_len _ (hdMap_lt c (hCp_len ▸ hc))] at h2
    exact h2
  have hCp_var_map : ∀ c < 70, ∀ p < 3,
      f ((Cp.getD c []).getD p 0 / 2) / 2 = (cl0.getD (dMap c) []).getD p 0 / 2 := by
    intro c hc p hp
    have h1 := hdMap_eq c (hCp_len ▸ hc)
    have hp' : p < (Cp.getD c []).length := (hCp_clen c hc).symm ▸ hp
    have h2 : (cl0.getD (dMap c) []).getD p 0 = img f ((Cp.getD c []).getD p 0) := by
      rw [← h1, getD_map_eq _ _ _ hp']
    rw [h2, img_div2]
  have hCp_vars_distinct : ∀ c < 70, ∀ p q, p < 3 → q < 3 → p ≠ q →
      (Cp.getD c []).getD p 0 / 2 ≠ (Cp.getD c []).getD q 0 / 2 := by
    intro c hc p q hp hq hpq heq
    have hd := hdMap_lt c (hCp_len ▸ hc)
    have h1 := hCp_var_map c hc p hp
    have h2 := hCp_var_map c hc q hq
    rw [heq] at h1
    exact cl0_vars_distinct (dMap c) hd p q hp hq hpq (h1.symm.trans h2)
  have hf_lt : ∀ v < 70, f v / 2 < 50 := by
    intro v hv
    obtain ⟨c, hc, p, hp, hvp⟩ := hsq2 v (hCp_len ▸ hv)
    have hc' : c < 70 := hCp_len ▸ hc
    have hp' : p < 3 := (hCp_clen c hc') ▸ hp
    rw [← hvp, hCp_var_map c hc' p hp']
    exact cl0_vars_lt (dMap c) (hdMap_lt c hc) p hp'
  let varClauses : ℕ → Finset (Fin 70) := fun v =>
    Finset.univ.filter fun d => ∃ p < 3, (Cp.getD (cOf d.val) []).getD p 0 / 2 = v
  have hvarClauses_ge2 : ∀ v < 70, 2 ≤ (varClauses v).card := by
    intro v hv
    obtain ⟨c0, hc0, p0, hp0, hvp0⟩ := hsq2 v (hCp_len ▸ hv)
    have hc0' : c0 < 70 := hCp_len ▸ hc0
    have hp0' : p0 < 3 := (hCp_clen c0 hc0') ▸ hp0
    let d0 : Fin 70 := ⟨dMap c0, hdMap_lt c0 hc0⟩
    have hd0_mem : d0 ∈ varClauses v := by
      simp only [varClauses, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨p0, hp0', ?_⟩
      simpa [d0, hcOf_dMap c0 hc0'] using hvp0
    by_contra hlt
    have hcard1 : (varClauses v).card = 1 := by
      have hpos : 0 < (varClauses v).card := Finset.card_pos.mpr ⟨d0, hd0_mem⟩
      omega
    have huniq : ∀ d : Fin 70, d ∈ varClauses v → d = d0 := by
      intro d hd
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
      have h1 : d = a := Finset.mem_singleton.mp (ha ▸ hd)
      have h2 : d0 = a := Finset.mem_singleton.mp (ha ▸ hd0_mem)
      exact h1.trans h2.symm
    obtain ⟨A, hA⟩ := minl_cl0 d0.val d0.isLt
    let p1 : ℕ := if p0 = 0 then 1 else 0
    have hp1 : p1 < 3 := by dsimp [p1]; split_ifs <;> omega
    have hp01 : p0 ≠ p1 := by dsimp [p1]; split_ifs <;> omega
    let l0 := (Cp.getD c0 []).getD p0 0
    let l1 := (Cp.getD c0 []).getD p1 0
    have hl1_ne : l1 / 2 ≠ v := by
      rw [← hvp0]
      exact fun heq => hCp_vars_distinct c0 hc0' p0 p1 hp0' hp1 hp01 heq.symm
    let A' : ℕ → Bool := fun w =>
      if w = v then (!(evalLit A (img f l1))) != (l0 % 2 == 1) else evalLit A (f w)
    apply hbad
    refine ⟨A', fun c hc => ?_⟩
    have hc' : c < 70 := hCp_len ▸ hc
    by_cases hcd : dMap c = d0.val
    · have hcc0 : c = c0 := hdMap_inj c hc' c0 hc0' hcd
      subst hcc0
      have hl0_eval : evalLit A' l0 = !(evalLit A (img f l1)) := by
        have hv_eq : l0 / 2 = v := hvp0
        change (A' (l0 / 2) != (l0 % 2 == 1)) = !(evalLit A (img f l1))
        dsimp only [A']
        rw [ite_eq_left_iff.mpr (fun h => absurd hv_eq h)]
        cases evalLit A (img f l1) <;> cases (l0 % 2 == 1) <;> rfl
      have hl1_eval : evalLit A' l1 = evalLit A (img f l1) := by
        have h1 : evalLit A' l1 = evalLit (fun w => evalLit A (f w)) l1 := by
          change (A' (l1 / 2) != (l1 % 2 == 1)) = (evalLit A (f (l1 / 2)) != (l1 % 2 == 1))
          congr 1
          dsimp only [A']
          exact ite_eq_right_iff.mpr (fun h => absurd h hl1_ne)
        rw [h1, evalLit_img]
      refine ⟨p0, (hCp_clen c hc').symm ▸ hp0', p1, (hCp_clen c hc').symm ▸ hp1, ?_⟩
      change evalLit A' l0 ≠ evalLit A' l1
      rw [hl0_eval, hl1_eval]
      cases evalLit A (img f l1) <;> decide
    · refine naeL_pullback Cp f A A' c (dMap c) (hdMap_eq c hc) (fun p hp => ?_)
        (hA (dMap c) (hdMap_lt c hc) hcd)
      have hp' : p < 3 := (hCp_clen c hc') ▸ hp
      have hne_v : (Cp.getD c []).getD p 0 / 2 ≠ v := by
        intro heq
        let dc : Fin 70 := ⟨dMap c, hdMap_lt c hc⟩
        have hdc_mem : dc ∈ varClauses v := by
          simp only [varClauses, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨p, hp', ?_⟩
          simpa [dc, hcOf_dMap c hc'] using heq
        have hEq := huniq dc hdc_mem
        exact hcd (congrArg Fin.val hEq)
      have h1 : evalLit A' ((Cp.getD c []).getD p 0) =
          evalLit (fun w => evalLit A (f w)) ((Cp.getD c []).getD p 0) := by
        change (A' ((Cp.getD c []).getD p 0 / 2) != ((Cp.getD c []).getD p 0 % 2 == 1)) =
          (evalLit A (f ((Cp.getD c []).getD p 0 / 2)) != ((Cp.getD c []).getD p 0 % 2 == 1))
        congr 1
        dsimp only [A']
        exact ite_eq_right_iff.mpr (fun h => absurd h hne_v)
      rw [h1, evalLit_img]
  let fiber : ℕ → Finset (Fin 70) := fun u =>
    Finset.univ.filter fun v => f v.val / 2 = u
  have hvarClauses_disj : ∀ u, Set.PairwiseDisjoint (fiber u : Set (Fin 70)) (fun v => varClauses v.val) := by
    intro u v1 hv1 v2 hv2 hne
    simp only [Finset.mem_coe, fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    change Disjoint (varClauses v1.val) (varClauses v2.val)
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    simp only [varClauses, Finset.mem_filter, Finset.mem_univ, true_and] at hd1 hd2
    obtain ⟨p1, hp1, h1⟩ := hd1
    obtain ⟨p2, hp2, h2⟩ := hd2
    have hp12 : p1 ≠ p2 := by
      intro hpeq
      subst hpeq
      exact hne (Fin.ext (h1.symm.trans h2))
    have hm1 := hCp_var_map (cOf d.val) (hcOf_lt d.val d.isLt) p1 hp1
    have hm2 := hCp_var_map (cOf d.val) (hcOf_lt d.val d.isLt) p2 hp2
    rw [hdMap_cOf d.val d.isLt, h1, hv1] at hm1
    rw [hdMap_cOf d.val d.isLt, h2, hv2] at hm2
    exact cl0_vars_distinct d.val d.isLt p1 p2 hp1 hp2 hp12 (hm1.symm.trans hm2)
  have hvarClauses_sub_occ : ∀ u, ∀ v ∈ fiber u, ∀ d ∈ varClauses v.val, d.val ∈ occClauses u := by
    intro u v hv d hd
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [varClauses, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    obtain ⟨p, hp, hvp⟩ := hd
    rw [mem_occClauses_iff]
    refine ⟨d.isLt, p, hp, ?_⟩
    have hm := hCp_var_map (cOf d.val) (hcOf_lt d.val d.isLt) p hp
    rw [hdMap_cOf d.val d.isLt, hvp, hv] at hm
    exact hm.symm
  have hfiber_le_half : ∀ u, (fiber u).card ≤ (occClauses u).length / 2 := by
    intro u
    let occFin : Finset (Fin 70) := Finset.univ.filter fun d => d.val ∈ occClauses u
    have hocc_card : occFin.card = (occClauses u).length := by
      have hsub : occFin.image Fin.val = (occClauses u).toFinset := by
        ext x
        simp only [Finset.mem_image, occFin, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
        constructor
        · rintro ⟨d, hd, rfl⟩; exact hd
        · intro hx
          have hlt := (mem_occClauses_iff u x).mp hx |>.1
          exact ⟨⟨x, hlt⟩, hx, rfl⟩
      rw [← Finset.card_image_of_injective occFin Fin.val_injective, hsub,
        List.toFinset_card_of_nodup (occClauses_nodup u)]
    have hbi_sub : (fiber u).biUnion (fun v => varClauses v.val) ⊆ occFin := by
      intro d hd
      rw [Finset.mem_biUnion] at hd
      obtain ⟨v, hv, hdv⟩ := hd
      simp only [occFin, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hvarClauses_sub_occ u v hv d hdv
    have hsum_le : (fiber u).sum (fun v => (varClauses v.val).card) ≤ (occClauses u).length := by
      rw [← Finset.card_biUnion (hvarClauses_disj u), ← hocc_card]
      exact Finset.card_le_card hbi_sub
    have h2_le : 2 * (fiber u).card ≤ (fiber u).sum (fun v => (varClauses v.val).card) := by
      calc 2 * (fiber u).card
          = (fiber u).sum (fun _ => 2) := by simp [Nat.mul_comm]
        _ ≤ (fiber u).sum (fun v => (varClauses v.val).card) :=
            Finset.sum_le_sum fun v _ => hvarClauses_ge2 v.val v.isLt
    omega
  have hfiber_special : ∀ u ws, (u, ws) ∈ splitTable → (fiber u).card ≤ 1 := by
    intro u ws hmem
    by_contra hgt
    have h1lt : 1 < (fiber u).card := by omega
    obtain ⟨v0, hv0, v1, hv1, hv01⟩ := Finset.one_lt_card.mp h1lt
    let occs := occClauses u
    let k := occs.length
    have h_var_splits := List.all_eq_true.mp h_allSplits (u, ws) hmem
    simp only [checkVarSplits, Bool.and_eq_true] at h_var_splits
    obtain ⟨h_other_all, h_masks_all⟩ := h_var_splits
    let P : ℕ → Bool := fun idx =>
      decide (∃ p < 3, (Cp.getD (cOf (occs.getD idx 0)) []).getD p 0 / 2 = v0.val)
    let sm := packBits P k
    have hsm_lt : sm < 2 ^ k := packBits_lt P k
    have hidx_lt70 : ∀ idx < k, occs.getD idx 0 < 70 := by
      intro idx hidx
      have hm : occs.getD idx 0 ∈ occs := by
        rw [List.getD_eq_getElem _ _ hidx]
        exact List.getElem_mem hidx
      exact ((mem_occClauses_iff u _).mp hm).1
    let gIdx : Fin k → Fin 70 := fun i => ⟨occs.getD i.val 0, hidx_lt70 i.val i.isLt⟩
    have hgIdx_inj : Function.Injective gIdx := by
      intro i j hij
      have heq : occs.getD i.val 0 = occs.getD j.val 0 := congrArg Fin.val hij
      rw [List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt] at heq
      have hnd := occClauses_nodup u
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
    let T0 : Finset (Fin k) := Finset.univ.filter fun i => P i.val = true
    let T1 : Finset (Fin k) := Finset.univ.filter fun i => P i.val = false
    have hT0_eq : T0.image gIdx = varClauses v0.val := by
      ext d
      simp only [Finset.mem_image, T0, Finset.mem_filter, Finset.mem_univ, true_and, P, decide_eq_true_eq]
      constructor
      · rintro ⟨i, hi, rfl⟩
        simp only [varClauses, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hi
      · intro hd
        have hdocc : d.val ∈ occs := hvarClauses_sub_occ u v0 hv0 d hd
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hdocc
        refine ⟨⟨idx, hidx⟩, ?_, ?_⟩
        · have hg : occs.getD idx 0 = d.val := by rw [List.getD_eq_getElem _ _ hidx]; exact hget
          rw [hg]
          simpa [varClauses] using hd
        · apply Fin.ext
          change occs.getD idx 0 = d.val
          rw [List.getD_eq_getElem _ _ hidx]
          exact hget
    have hT1_sub : varClauses v1.val ⊆ T1.image gIdx := by
      intro d hd
      have hdocc : d.val ∈ occs := hvarClauses_sub_occ u v1 hv1 d hd
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hdocc
      have hg : occs.getD idx 0 = d.val := by rw [List.getD_eq_getElem _ _ hidx]; exact hget
      rw [Finset.mem_image]
      refine ⟨⟨idx, hidx⟩, ?_, Fin.ext hg⟩
      simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and, P, decide_eq_false_iff_not]
      intro hcontra
      have hd0 : d ∈ varClauses v0.val := by
        simp only [varClauses, Finset.mem_filter, Finset.mem_univ, true_and]
        rwa [hg] at hcontra
      exact Finset.disjoint_left.mp (hvarClauses_disj u hv0 hv1 hv01) hd0 hd
    have hT0_card : T0.card = (varClauses v0.val).card := by
      rw [← hT0_eq, Finset.card_image_of_injective _ hgIdx_inj]
    have hT1_card : (varClauses v1.val).card ≤ T1.card := by
      rw [← Finset.card_image_of_injective T1 hgIdx_inj]
      exact Finset.card_le_card hT1_sub
    have hT0_T1 : T0.card + T1.card = k := by
      have hunion : T0 ∪ T1 = Finset.univ := by
        ext i
        simp only [Finset.mem_union, T0, T1, Finset.mem_filter, Finset.mem_univ, true_and]
        cases P i.val <;> simp
      have hdisj : Disjoint T0 T1 := by
        rw [Finset.disjoint_left]
        intro i h0 h1
        simp only [T0, T1, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
        rw [h0] at h1
        exact Bool.noConfusion h1
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hpc_eq : bitCount k sm = T0.card := by
      rw [bitCount_packBits P k]
      have hbi : ((Finset.range k).filter (fun i => P i = true)) = T0.image Fin.val := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, T0, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hx, hpx⟩; exact ⟨⟨x, hx⟩, hpx, rfl⟩
        · rintro ⟨i, hi, rfl⟩; exact ⟨i.isLt, hi⟩
      rw [hbi, Finset.card_image_of_injective _ Fin.val_injective]
    have hv0_ge2 := hvarClauses_ge2 v0.val v0.isLt
    have hv1_ge2 := hvarClauses_ge2 v1.val v1.isLt
    have hpc_ge2 : 2 ≤ bitCount k sm := by omega
    have hpc_le : bitCount k sm ≤ k - 2 := by omega
    have hsm_ok := List.all_eq_true.mp h_masks_all sm (List.mem_range.mpr hsm_lt)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hsm_ok
    have hws_any : ws.any (fun w => checkOccClauses u occs sm w false || checkOccClauses u occs sm w true) = true := by
      rcases hsm_ok with (hbad1 | hbad2) | hgood
      · change bitCount k sm < 2 at hbad1
        omega
      · change k - 2 < bitCount k sm at hbad2
        omega
      · exact hgood
    obtain ⟨w, hw_mem, hw_occ⟩ := List.any_eq_true.mp hws_any
    have hw_other : checkOtherClauses u w = true := List.all_eq_true.mp h_other_all w hw_mem
    have hswap_ex : ∃ swap : Bool, checkOccClauses u occs sm w swap = true := by
      simp only [Bool.or_eq_true] at hw_occ
      rcases hw_occ with hF | hT
      · exact ⟨false, hF⟩
      · exact ⟨true, hT⟩
    obtain ⟨swap, hswap⟩ := hswap_ex
    let A' : ℕ → Bool := fun v =>
      let base := bitAt w (f v / 2)
      let val := if f v / 2 == u then base != ((v == v0.val) != swap) else base
      val != (f v % 2 == 1)
    apply hbad
    refine ⟨A', fun c hc => ?_⟩
    have hc' : c < 70 := hCp_len ▸ hc
    let d := dMap c
    have hd : d < 70 := hdMap_lt c hc
    by_cases hdocc : d ∈ occs
    · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hdocc
      have hg : occs.getD idx 0 = d := by rw [List.getD_eq_getElem _ _ hidx]; exact hget
      have hcheck := List.all_eq_true.mp hswap idx (List.mem_range.mpr hidx)
      rw [hg, bitAt_packBits P k idx hidx] at hcheck
      let flip := P idx != swap
      let Ad : ℕ → Bool := fun x => if x == u then bitAt w x != flip else bitAt w x
      refine naeL_pullback Cp f Ad A' c d (hdMap_eq c hc) (fun p hp => ?_) (naeClauseB_sound cl0 Ad d hcheck)
      have hp' : p < 3 := (hCp_clen c hc') ▸ hp
      let l := (Cp.getD c []).getD p 0
      have h1 : evalLit A' l = evalLit (fun v => evalLit Ad (f v)) l := by
        unfold evalLit
        change (A' (l / 2) != (l % 2 == 1)) = ((Ad (f (l / 2) / 2) != (f (l / 2) % 2 == 1)) != (l % 2 == 1))
        congr 1
        dsimp only [A', Ad]
        by_cases hfu : f (l / 2) / 2 = u
        · have hbeq : (f (l / 2) / 2 == u) = true := beq_iff_eq.mpr hfu
          simp only [hbeq, ite_true]
          have hPeq : (l / 2 == v0.val) = P idx := by
            have hcc : cOf d = c := hcOf_dMap c hc'
            dsimp only [P]
            rw [hg, hcc]
            by_cases hlv0 : l / 2 = v0.val
            · rw [beq_iff_eq.mpr hlv0, eq_comm]
              exact @decide_eq_true _ (Classical.propDecidable _) ⟨p, hp', hlv0⟩
            · rw [beq_eq_false_iff_ne.mpr hlv0, eq_comm]
              refine @decide_eq_false _ (Classical.propDecidable _) ?_
              rintro ⟨q, hq, hqv0⟩
              have hpq : p ≠ q := fun heq => hlv0 (by simpa [l, heq] using hqv0)
              have hm1 := hCp_var_map c hc' p hp'
              have hm2 := hCp_var_map c hc' q hq
              have hv0u : f v0.val / 2 = u := by
                simpa [fiber] using hv0
              rw [hfu] at hm1
              rw [hqv0, hv0u] at hm2
              exact cl0_vars_distinct d hd p q hp' hq hpq (hm1.symm.trans hm2)
          rw [hPeq]
        · have hbeq : (f (l / 2) / 2 == u) = false := beq_eq_false_iff_ne.mpr hfu
          simp only [hbeq, Bool.false_eq_true, ite_false]
      rw [h1, evalLit_img]
    · have hcheck := List.all_eq_true.mp hw_other d (List.mem_range.mpr hd)
      simp only [Bool.or_eq_true] at hcheck
      have hnot_any : ((cl0.getD d []).any fun l => l / 2 == u) = false := by
        cases hany : (cl0.getD d []).any fun l => l / 2 == u
        · rfl
        · exfalso
          apply hdocc
          exact List.mem_filter.mpr ⟨List.mem_range.mpr hd, hany⟩
      have hcheck' : naeClauseB (bitAt w) (cl0.getD d []) = true := by
        rcases hcheck with h1 | h2
        · rw [hnot_any] at h1
          exact Bool.noConfusion h1
        · exact h2
      refine naeL_pullback Cp f (bitAt w) A' c d (hdMap_eq c hc) (fun p hp => ?_) (naeClauseB_sound cl0 (bitAt w) d hcheck')
      have hp' : p < 3 := (hCp_clen c hc') ▸ hp
      let l := (Cp.getD c []).getD p 0
      have hfu_ne : f (l / 2) / 2 ≠ u := by
        intro hfu
        apply hdocc
        rw [mem_occClauses_iff]
        refine ⟨hd, p, hp', ?_⟩
        have hm := hCp_var_map c hc' p hp'
        rw [hfu] at hm
        exact hm.symm
      have h1 : evalLit A' l = evalLit (fun v => evalLit (bitAt w) (f v)) l := by
        unfold evalLit
        have hbeq : (f (l / 2) / 2 == u) = false := beq_eq_false_iff_ne.mpr hfu_ne
        simp only [A', hbeq, Bool.false_eq_true, ite_false]
      rw [h1, evalLit_img]
  have hfiber_le_bound : ∀ u : Fin 50, (fiber u.val).card ≤ varBound u.val := by
    intro u
    unfold varBound
    split_ifs with hsp
    · obtain ⟨⟨u', ws⟩, hmem, hu'⟩ := List.any_eq_true.mp hsp
      have heq : u' = u.val := beq_iff_eq.mp hu'
      rw [← heq]
      exact hfiber_special u' ws hmem
    · exact hfiber_le_half u.val
  have h70_eq_sum : 70 = (Finset.univ : Finset (Fin 50)).sum (fun u => (fiber u.val).card) := by
    have hcard := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin 70)))
      (t := (Finset.univ : Finset (Fin 50)))
      (f := fun v : Fin 70 => (⟨f v.val / 2, hf_lt v.val v.isLt⟩ : Fin 50))
      (fun v _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    refine hcard.trans (Finset.sum_congr rfl fun u _ => ?_)
    congr 1
  have hsum_le69 : (Finset.univ : Finset (Fin 50)).sum (fun u => (fiber u.val).card) ≤ 69 := by
    calc (Finset.univ : Finset (Fin 50)).sum (fun u => (fiber u.val).card)
        ≤ (Finset.univ : Finset (Fin 50)).sum (fun u => varBound u.val) :=
          Finset.sum_le_sum fun u _ => hfiber_le_bound u
      _ = 69 := sum_varBound_fin
  omega

end PEqualNP.Outside.L_lib_25907

theorem PEqualNP.Outside.L_lib_25907 : ¬ (
  ∀ (Cl : List (List ℕ)),
    Cl = [[1, 3, 5], [7, 9, 11], [13, 15, 16], [18, 20, 6], [23, 24, 11], [7, 27, 29], [15, 23, 30], [32, 9, 6], [33, 35, 37], [39, 30, 37], [41, 2, 42], [24, 19, 5], [19, 23, 44], [46, 48, 50], [53, 15, 54], [57, 59, 44], [61, 11, 63], [64, 16, 37], [55, 67, 18], [69, 70, 23], [67, 8, 71], [64, 37, 48], [2, 63, 26], [73, 57, 47], [6, 42, 63], [0, 23, 9], [75, 18, 15], [60, 77, 79], [54, 36, 81], [34, 23, 10], [18, 83, 26], [46, 63, 58], [70, 76, 12], [67, 23, 14], [84, 53, 87], [21, 56, 0], [72, 83, 88], [27, 63, 40], [85, 8, 53], [91, 87, 49], [67, 74, 13], [13, 78, 93], [48, 94, 34], [13, 92, 14], [40, 23, 96], [25, 40, 11], [33, 4, 75], [51, 19, 74], [5, 6, 53], [34, 46, 73], [82, 74, 28], [90, 70, 0], [1, 4, 85], [56, 53, 69], [82, 58, 74], [21, 98, 35], [12, 36, 78], [72, 43, 94], [36, 33, 48], [85, 88, 56], [58, 5, 6], [94, 70, 97], [84, 39, 36], [23, 84, 63], [82, 16, 58], [64, 44, 94], [26, 68, 83], [99, 81, 11], [63, 39, 52], [79, 23, 5]] →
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
    ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 70
  ) := by
  intro h
  obtain ⟨Cp, f, ⟨⟨hsq1, hsq2⟩, hbad, _, honto⟩, hlen⟩ := h PEqualNP.Outside.L_lib_25907.cl0 rfl
  exact PEqualNP.Outside.L_lib_25907.main_refute Cp f hsq1 hsq2 hbad honto hlen
