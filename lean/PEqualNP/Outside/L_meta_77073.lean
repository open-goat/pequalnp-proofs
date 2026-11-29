import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_77073_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def runG (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w

lemma runG_nil (w : List Bool) : runG [] w = w := rfl

lemma runG_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    runG (g :: gs) w = runG gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl

lemma runG_append (gs1 gs2 : List Gate) (w : List Bool) :
    runG (gs1 ++ gs2) w = runG gs2 (runG gs1 w) := by
  induction gs1 generalizing w with
  | nil => rfl
  | cons g gs ih => exact ih _

lemma runG_length (gs : List Gate) (w : List Bool) :
    (runG gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [runG]
  | cons g gs ih =>
    rw [runG_cons, ih]
    simp
    omega

lemma getD_append_lt {α : Type} (l1 l2 : List α) (d : α) (i : ℕ) (hi : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d :=
  List.getD_append l1 l2 d i hi

lemma getD_append_ge {α : Type} (l1 l2 : List α) (d : α) (i : ℕ) (hi : l1.length ≤ i) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d :=
  List.getD_append_right l1 l2 d i hi

lemma getD_snoc_eq {α : Type} (l : List α) (a d : α) :
    (l ++ [a]).getD l.length d = a := by
  rw [getD_append_ge _ _ _ _ le_rfl, Nat.sub_self]
  rfl

lemma getD_out {α : Type} (l : List α) (d : α) (i : ℕ) (hi : l.length ≤ i) :
    l.getD i d = d :=
  List.getD_eq_default l d hi

lemma runG_prefix (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (runG gs w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [runG_cons, ih _ (by simp; omega)]
    rw [getD_append_lt _ _ _ _ hi]

lemma gate_mono (g : Gate) (hg : g.op = .and ∨ g.op = .or) (u v : ℕ → Bool)
    (h : ∀ i, u i = true → v i = true) :
    g.op.eval (g.inputs.map u) = true → g.op.eval (g.inputs.map v) = true := by
  rcases hg with he | he
  · rw [he]
    simp only [GateOp.eval, List.all_map, Function.comp_def, id_eq, List.all_eq_true]
    intro hu i hi
    exact h i (hu i hi)
  · rw [he]
    simp only [GateOp.eval, List.any_map, Function.comp_def, id_eq, List.any_eq_true]
    rintro ⟨i, hi, hui⟩
    exact ⟨i, hi, h i hui⟩

lemma runG_mono (gs : List Gate) (hm : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    (w1 w2 : List Bool) (hl : w1.length = w2.length)
    (h : ∀ i, w1.getD i false = true → w2.getD i false = true) :
    ∀ i, (runG gs w1).getD i false = true → (runG gs w2).getD i false = true := by
  induction gs generalizing w1 w2 with
  | nil => exact h
  | cons g gs ih =>
    rw [runG_cons, runG_cons]
    apply ih (fun q hq => hm q (List.mem_cons_of_mem g hq))
    · simp [hl]
    · intro i hi
      by_cases hlt : i < w1.length
      · rw [getD_append_lt _ _ _ _ hlt] at hi
        rw [getD_append_lt _ _ _ _ (hl ▸ hlt)]
        exact h i hi
      · by_cases heq : i = w1.length
        · subst heq
          rw [getD_snoc_eq] at hi
          rw [hl, getD_snoc_eq]
          exact gate_mono g (hm g (List.mem_cons_self)) _ _ h hi
        · rw [getD_out _ _ _ (by simp; omega)] at hi
          simp at hi

lemma eval_mono (D : Circuit) (hm : Monotone2 D) (w1 w2 : List Bool)
    (hl : w1.length = w2.length)
    (h : ∀ i, w1.getD i false = true → w2.getD i false = true) :
    D.eval w1 = true → D.eval w2 = true :=
  runG_mono D.gates (fun g hg => (hm g hg).1) w1 w2 hl h D.output

def coneBack : ℕ → List Gate → Finset ℕ → Finset ℕ
  | _, [], S => S
  | len, g :: gs, S =>
    let S' := coneBack (len + 1) gs S
    if len ∈ S' then (S'.erase len) ∪ (g.inputs.filter (· < len)).toFinset else S'

lemma coneBack_lt (len : ℕ) (gs : List Gate) (S : Finset ℕ)
    (hS : ∀ u ∈ S, u < len + gs.length) :
    ∀ u ∈ coneBack len gs S, u < len := by
  induction gs generalizing len S with
  | nil => simpa [coneBack] using hS
  | cons g gs ih =>
    have hS' : ∀ u ∈ coneBack (len + 1) gs S, u < len + 1 :=
      ih (len + 1) S (fun u hu => by have := hS u hu; simp at this; omega)
    dsimp only [coneBack]
    split_ifs with hmem
    · intro u hu
      rcases Finset.mem_union.mp hu with h1 | h2
      · have hne := (Finset.mem_erase.mp h1).1
        have hlt := hS' u (Finset.mem_erase.mp h1).2
        omega
      · have := List.mem_filter.mp (List.mem_toFinset.mp h2)
        simpa using this.2
    · intro u hu
      have hlt := hS' u hu
      have hne : u ≠ len := fun he => hmem (he ▸ hu)
      omega

lemma runG_agree_of_coneBack (len : ℕ) (gs : List Gate) (S : Finset ℕ)
    (hS : ∀ u ∈ S, u < len + gs.length)
    (w1 w2 : List Bool) (hl1 : w1.length = len) (hl2 : w2.length = len)
    (hag : ∀ u ∈ coneBack len gs S, w1.getD u false = w2.getD u false) :
    ∀ u ∈ S, (runG gs w1).getD u false = (runG gs w2).getD u false := by
  induction gs generalizing len w1 w2 with
  | nil => simpa [runG, coneBack] using hag
  | cons g gs ih =>
    have hS' : ∀ u ∈ coneBack (len + 1) gs S, u < len + 1 :=
      coneBack_lt (len + 1) gs S (fun u hu => by have := hS u hu; simp at this; omega)
    rw [runG_cons, runG_cons]
    apply ih (len + 1) (fun u hu => by have := hS u hu; simp at this; omega)
      _ _ (by simp [hl1]) (by simp [hl2])
    intro u hu
    by_cases hulen : u = len
    · rw [hulen]
      rw [← hl1, getD_snoc_eq, hl1, ← hl2, getD_snoc_eq]
      congr 1
      refine List.map_congr_left fun k hk => ?_
      by_cases hklt : k < len
      · apply hag
        dsimp only [coneBack]
        simp only [hulen ▸ hu, ↓reduceIte]
        exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hk, by simpa using hklt⟩))
      · rw [getD_out w1 false k (by omega), getD_out w2 false k (by omega)]
    · have hult : u < len := by have := hS' u hu; omega
      rw [getD_append_lt _ _ _ _ (by omega), getD_append_lt _ _ _ _ (by omega)]
      apply hag
      dsimp only [coneBack]
      split_ifs with hmem
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hulen, hu⟩)
      · exact hu

def stepColor (len : ℕ) (col : ℕ → ℕ) (g : Gate) : ℕ → ℕ :=
  match g.inputs.filter (· < len) with
  | [] => fun u => if u = len then len else col u
  | [a] => fun u => if u = len then col a else col u
  | a :: b :: _ => fun u => if u = len then col a else if col u = col b then col a else col u

def runColor (len : ℕ) (col : ℕ → ℕ) : List Gate → ℕ → ℕ
  | [] => col
  | g :: gs => runColor (len + 1) (stepColor len col g) gs

lemma stepColor_congr (len : ℕ) (col : ℕ → ℕ) (g : Gate) {x y : ℕ}
    (hx : x < len) (hy : y < len) (h : col x = col y) :
    stepColor len col g x = stepColor len col g y := by
  dsimp only [stepColor]
  have hnx : x ≠ len := by omega
  have hny : y ≠ len := by omega
  cases hfilt : g.inputs.filter (· < len) with
  | nil => simp [hnx, hny, h]
  | cons a rest =>
    cases rest with
    | nil => simp [hnx, hny, h]
    | cons b rest2 => simp [hnx, hny, h]

lemma runColor_congr (len : ℕ) (col : ℕ → ℕ) (gs : List Gate) {x y : ℕ}
    (hx : x < len) (hy : y < len) (h : col x = col y) :
    runColor len col gs x = runColor len col gs y := by
  induction gs generalizing len col with
  | nil => exact h
  | cons g gs ih =>
    exact ih (len + 1) (stepColor len col g) (by omega) (by omega)
      (stepColor_congr len col g hx hy h)

lemma stepColor_gate_mem (len : ℕ) (col : ℕ → ℕ) (g : Gate) (hfan : g.inputs.length ≤ 2)
    {v : ℕ} (hv : v ∈ g.inputs.filter (· < len)) :
    stepColor len col g v = stepColor len col g len := by
  have hflt : (g.inputs.filter (· < len)).length ≤ 2 := le_trans (List.length_filter_le _ _) hfan
  have hvlt : v < len := by simpa using (List.mem_filter.mp hv).2
  have hvne : v ≠ len := by omega
  dsimp only [stepColor]
  cases hfilt : g.inputs.filter (· < len) with
  | nil => rw [hfilt] at hv; simp at hv
  | cons a rest =>
    rw [hfilt] at hv hflt
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hv
      subst hv
      simp [hvne]
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · simp [hvne]
        · simp [hvne]
      | cons c rest3 =>
        simp at hflt

lemma runColor_coneBack (len : ℕ) (col : ℕ → ℕ) (gs : List Gate)
    (hfan : ∀ g ∈ gs, g.inputs.length ≤ 2)
    (S : Finset ℕ) (hS : ∀ u ∈ S, u < len + gs.length) :
    ∀ v ∈ coneBack len gs S, ∃ u ∈ S, runColor len col gs v = runColor len col gs u := by
  induction gs generalizing len col with
  | nil =>
    intro v hv
    exact ⟨v, hv, rfl⟩
  | cons g gs ih =>
    have hS' : ∀ u ∈ coneBack (len + 1) gs S, u < len + 1 :=
      coneBack_lt (len + 1) gs S (fun u hu => by have := hS u hu; simp at this; omega)
    have hih := ih (len + 1) (stepColor len col g)
      (fun q hq => hfan q (List.mem_cons_of_mem g hq))
      (fun u hu => by have := hS u hu; simp at this; omega)
    intro v hv
    dsimp only [coneBack] at hv
    split_ifs at hv with hlen_mem
    · rcases Finset.mem_union.mp hv with h1 | h2
      · exact hih v (Finset.mem_erase.mp h1).2
      · have hvf : v ∈ g.inputs.filter (· < len) := List.mem_toFinset.mp h2
        have hvlt : v < len := by simpa using (List.mem_filter.mp hvf).2
        obtain ⟨u, huS, hcol_len⟩ := hih len hlen_mem
        refine ⟨u, huS, ?_⟩
        have hstep := stepColor_gate_mem len col g (hfan g List.mem_cons_self) hvf
        have hrc := runColor_congr (len + 1) (stepColor len col g) gs (by omega) (by omega) hstep
        exact hrc.trans hcol_len
    · exact hih v hv

lemma image_collapse_card_ge (S : Finset ℕ) (a b : ℕ) :
    S.card ≤ (S.image (fun x => if x = b then a else x)).card + 1 := by
  have hsub : S.erase b ⊆ S.image (fun x => if x = b then a else x) := by
    intro x hx
    have hne : x ≠ b := (Finset.mem_erase.mp hx).1
    have hmem : x ∈ S := (Finset.mem_erase.mp hx).2
    exact Finset.mem_image.mpr ⟨x, hmem, by simp [hne]⟩
  have h1 : (S.erase b).card ≤ (S.image (fun x => if x = b then a else x)).card :=
    Finset.card_le_card hsub
  by_cases hb : b ∈ S
  · have h2 := Finset.card_erase_add_one hb
    omega
  · rw [Finset.erase_eq_of_notMem hb] at h1
    omega

lemma stepColor_image_card_ge (n len : ℕ) (hn : n ≤ len) (col : ℕ → ℕ) (g : Gate) :
    ((Finset.range n).image col).card ≤ ((Finset.range n).image (stepColor len col g)).card + 1 := by
  dsimp only [stepColor]
  cases hfilt : g.inputs.filter (· < len) with
  | nil =>
    have heq : (Finset.range n).image (fun u => if u = len then len else col u) = (Finset.range n).image col := by
      refine Finset.image_congr fun u hu => ?_
      have hlt := Finset.mem_range.mp hu
      have hne : u ≠ len := by omega
      simp [hne]
    rw [heq]; omega
  | cons a rest =>
    cases rest with
    | nil =>
      have heq : (Finset.range n).image (fun u => if u = len then col a else col u) = (Finset.range n).image col := by
        refine Finset.image_congr fun u hu => ?_
        have hlt := Finset.mem_range.mp hu
        have hne : u ≠ len := by omega
        simp [hne]
      rw [heq]; omega
    | cons b rest2 =>
      have heq : (Finset.range n).image (fun u => if u = len then col a else if col u = col b then col a else col u) =
          ((Finset.range n).image col).image (fun x => if x = col b then col a else x) := by
        rw [Finset.image_image]
        refine Finset.image_congr fun u hu => ?_
        have hlt := Finset.mem_range.mp hu
        have hne : u ≠ len := by omega
        simp [hne]
      rw [heq]
      exact image_collapse_card_ge ((Finset.range n).image col) (col a) (col b)

lemma runColor_image_card_ge (n len : ℕ) (hn : n ≤ len) (col : ℕ → ℕ) (gs : List Gate) :
    ((Finset.range n).image col).card ≤ ((Finset.range n).image (runColor len col gs)).card + gs.length := by
  induction gs generalizing len col with
  | nil => simp [runColor]
  | cons g gs ih =>
    have h1 := stepColor_image_card_ge n len hn col g
    have h2 := ih (len + 1) (by omega) (stepColor len col g)
    simp only [runColor, List.length_cons]
    omega

lemma partition_cost_le (n k : ℕ) (gs : List Gate)
    (hfan : ∀ g ∈ gs, g.inputs.length ≤ 2)
    (tap : Fin k → ℕ) (A : Fin k → Finset (Fin n))
    (hdisj : ∀ j1 j2, j1 ≠ j2 → Disjoint (A j1) (A j2))
    (hcone : ∀ j, ∀ i ∈ A j, tap j < n + gs.length ∧ i.val ∈ coneBack n gs {tap j}) :
    Finset.univ.sum (fun j : Fin k => (A j).card - 1) ≤ gs.length := by
  let cFinal : ℕ → ℕ := runColor n id gs
  have hcol_bound : n ≤ ((Finset.range n).image cFinal).card + gs.length := by
    have h0 := runColor_image_card_ge n n le_rfl id gs
    have hid : ((Finset.range n).image id).card = n := by
      simp [Finset.image_id]
    rw [hid] at h0
    exact h0
  have hcol_eq : ∀ j, ∀ i ∈ A j, cFinal i.val = cFinal (tap j) := by
    intro j i hi
    obtain ⟨hlt, hmem⟩ := hcone j i hi
    obtain ⟨u, hu, heq⟩ := runColor_coneBack n id gs hfan {tap j}
      (fun u hu => by rw [Finset.mem_singleton.mp hu]; exact hlt) i.val hmem
    rw [Finset.mem_singleton.mp hu] at heq
    exact heq
  let T : Finset (Fin k) := Finset.univ.filter (fun j => (A j).Nonempty)
  let U : Finset (Fin n) := Finset.univ.biUnion A
  let Unat : Finset ℕ := U.image Fin.val
  have hUnat_sub : Unat ⊆ Finset.range n := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_range.mpr i.isLt
  have hUnat_card : Unat.card = U.card :=
    Finset.card_image_of_injective U Fin.val_injective
  have hU_card : U.card = T.sum (fun j => (A j).card) := by
    have hbi : U = T.biUnion A := by
      ext i
      simp only [U, T, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨j, hj⟩
        exact ⟨j, ⟨i, hj⟩, hj⟩
      · rintro ⟨j, _, hj⟩
        exact ⟨j, hj⟩
    rw [hbi, Finset.card_biUnion]
    intro j1 _ j2 _ hne
    exact hdisj j1 j2 hne
  have hsum_eq : Finset.univ.sum (fun j : Fin k => (A j).card - 1) = T.sum (fun j => (A j).card - 1) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ T)
    intro j _ hj
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_nonempty_iff_eq_empty] at hj
    rw [hj]; simp
  have hT_sum : T.sum (fun j => (A j).card - 1) + T.card = U.card := by
    rw [hU_card, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hpos : 0 < (A j).card := Finset.card_pos.mpr (Finset.mem_filter.mp hj).2
    omega
  have himg_sub : Unat.image cFinal ⊆ T.image (fun j => cFinal (tap j)) := by
    intro c hc
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨i, hiU, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, hiA⟩ := Finset.mem_biUnion.mp hiU
    have hjT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨i, hiA⟩⟩
    exact Finset.mem_image.mpr ⟨j, hjT, (hcol_eq j i hiA).symm⟩
  have himg_le_T : (Unat.image cFinal).card ≤ T.card := by
    calc (Unat.image cFinal).card ≤ (T.image (fun j => cFinal (tap j))).card := Finset.card_le_card himg_sub
      _ ≤ T.card := Finset.card_image_le
  have hrange_split : ((Finset.range n).image cFinal).card ≤ (Unat.image cFinal).card + (Finset.range n \ Unat).card := by
    have hunion : Finset.range n = Unat ∪ (Finset.range n \ Unat) :=
      (Finset.union_sdiff_of_subset hUnat_sub).symm
    calc ((Finset.range n).image cFinal).card
        = ((Unat ∪ (Finset.range n \ Unat)).image cFinal).card := by rw [← hunion]
      _ = (Unat.image cFinal ∪ (Finset.range n \ Unat).image cFinal).card := by rw [Finset.image_union]
      _ ≤ (Unat.image cFinal).card + ((Finset.range n \ Unat).image cFinal).card := Finset.card_union_le _ _
      _ ≤ (Unat.image cFinal).card + (Finset.range n \ Unat).card := Nat.add_le_add_left Finset.card_image_le _
  have hsdiff_card : (Finset.range n \ Unat).card + Unat.card = n := by
    have := Finset.card_sdiff_add_card_eq_card hUnat_sub
    simpa [Finset.card_range] using this
  omega

def opChain (op : GateOp) (base cur : ℕ) : List ℕ → List Gate
  | [] => []
  | w :: ws => ⟨op, [cur, w]⟩ :: opChain op (base + 1) base ws

lemma opChain_length (op : GateOp) (base cur : ℕ) (ws : List ℕ) :
    (opChain op base cur ws).length = ws.length := by
  induction ws generalizing base cur with
  | nil => rfl
  | cons w ws ih => simp [opChain, ih]

lemma opChain_monotone (op : GateOp) (hop : op = .and ∨ op = .or) (base cur : ℕ) (ws : List ℕ) :
    ∀ g ∈ opChain op base cur ws, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  induction ws generalizing base cur with
  | nil => intro g hg; simp [opChain] at hg
  | cons w ws ih =>
    intro g hg
    simp only [opChain, List.mem_cons] at hg
    rcases hg with rfl | htail
    · exact ⟨hop, le_rfl⟩
    · exact ih (base + 1) base g htail

lemma orChain_eval (base cur : ℕ) (ws : List ℕ) (w : List Bool)
    (hlen : w.length = base) (hcur : cur < base) (hws : ∀ u ∈ ws, u < base) :
    (runG (opChain .or base cur ws) w).getD (if ws.length = 0 then cur else base + ws.length - 1) false =
      (w.getD cur false || ws.any (fun u => w.getD u false)) := by
  induction ws generalizing base cur w with
  | nil => simp [opChain, runG]
  | cons u ws ih =>
    simp only [opChain, runG_cons]
    let v : Bool := w.getD cur false || w.getD u false
    have hgate : GateOp.or.eval ([cur, u].map fun i => w.getD i false) = v := by
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false]; rfl
    rw [hgate]
    have hih := ih (base + 1) base (w ++ [v]) (by simp [hlen]) (by omega)
      (fun z hz => by have := hws z (List.mem_cons_of_mem u hz); omega)
    have hidx : (if (u :: ws).length = 0 then cur else base + (u :: ws).length - 1) =
        (if ws.length = 0 then base else base + 1 + ws.length - 1) := by
      cases ws <;> simp; omega
    rw [hidx, hih]
    have hv_at : (w ++ [v]).getD base false = v := by rw [← hlen, getD_snoc_eq]
    have hany : ws.any (fun z => (w ++ [v]).getD z false) = ws.any (fun z => w.getD z false) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      refine exists_congr fun z => and_congr_right fun hz => ?_
      have hzlt : z < w.length := by rw [hlen]; exact hws z (List.mem_cons_of_mem u hz)
      rw [getD_append_lt _ _ _ _ hzlt]
    rw [hv_at, hany]
    simp [v, Bool.or_assoc]

lemma andChain_eval (base cur : ℕ) (ws : List ℕ) (w : List Bool)
    (hlen : w.length = base) (hcur : cur < base) (hws : ∀ u ∈ ws, u < base) :
    (runG (opChain .and base cur ws) w).getD (if ws.length = 0 then cur else base + ws.length - 1) false =
      (w.getD cur false && ws.all (fun u => w.getD u false)) := by
  induction ws generalizing base cur w with
  | nil => simp [opChain, runG]
  | cons u ws ih =>
    simp only [opChain, runG_cons]
    let v : Bool := w.getD cur false && w.getD u false
    have hgate : GateOp.and.eval ([cur, u].map fun i => w.getD i false) = v := by
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true]; rfl
    rw [hgate]
    have hih := ih (base + 1) base (w ++ [v]) (by simp [hlen]) (by omega)
      (fun z hz => by have := hws z (List.mem_cons_of_mem u hz); omega)
    have hidx : (if (u :: ws).length = 0 then cur else base + (u :: ws).length - 1) =
        (if ws.length = 0 then base else base + 1 + ws.length - 1) := by
      cases ws <;> simp; omega
    rw [hidx, hih]
    have hv_at : (w ++ [v]).getD base false = v := by rw [← hlen, getD_snoc_eq]
    have hall : ws.all (fun z => (w ++ [v]).getD z false) = ws.all (fun z => w.getD z false) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      refine forall_congr' fun z => imp_congr_right fun hz => ?_
      have hzlt : z < w.length := by rw [hlen]; exact hws z (List.mem_cons_of_mem u hz)
      rw [getD_append_lt _ _ _ _ hzlt]
    rw [hv_at, hall]
    simp [v, Bool.and_assoc]

def buildGroups (op : GateOp) : List (List ℕ) → ℕ → List Gate × List (Option ℕ)
  | [], _ => ([], [])
  | [] :: rest, base =>
    let r := buildGroups op rest base
    (r.1, none :: r.2)
  | (a :: as) :: rest, base =>
    let chain := opChain op base a as
    let wOut := if as.length = 0 then a else base + as.length - 1
    let r := buildGroups op rest (base + as.length)
    (chain ++ r.1, some wOut :: r.2)

lemma buildGroups_gates_len (op : GateOp) (groups : List (List ℕ)) (base : ℕ) :
    (buildGroups op groups base).1.length = (groups.map (fun g => g.length - 1)).sum := by
  induction groups generalizing base with
  | nil => rfl
  | cons g rest ih =>
    cases g with
    | nil => simpa [buildGroups] using ih base
    | cons a as =>
      simp only [buildGroups, List.length_append, opChain_length, ih, List.map_cons, List.sum_cons, List.length_cons]
      omega

lemma buildGroups_taps_len (op : GateOp) (groups : List (List ℕ)) (base : ℕ) :
    (buildGroups op groups base).2.length = groups.length := by
  induction groups generalizing base with
  | nil => rfl
  | cons g rest ih =>
    cases g with
    | nil => simp [buildGroups, ih]
    | cons a as => simp [buildGroups, ih]

lemma buildGroups_monotone (op : GateOp) (hop : op = .and ∨ op = .or)
    (groups : List (List ℕ)) (base : ℕ) :
    ∀ g ∈ (buildGroups op groups base).1, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  induction groups generalizing base with
  | nil => intro g hg; simp [buildGroups] at hg
  | cons grp rest ih =>
    cases grp with
    | nil => exact ih base
    | cons a as =>
      intro g hg
      simp only [buildGroups, List.mem_append] at hg
      rcases hg with h1 | h2
      · exact opChain_monotone op hop base a as g h1
      · exact ih (base + as.length) g h2

lemma buildGroups_eval_and (groups : List (List ℕ)) (base : ℕ) (w : List Bool)
    (hlen : w.length = base) (hgrp : ∀ grp ∈ groups, ∀ u ∈ grp, u < base)
    (idx : ℕ) (hidx : idx < groups.length) :
    match (groups[idx]'hidx), ((buildGroups .and groups base).2[idx]'(by rw [buildGroups_taps_len]; exact hidx)) with
    | [], t => t = none
    | a :: as, t => ∃ wOut, t = some wOut ∧ wOut < base + (buildGroups .and groups base).1.length ∧
        (runG (buildGroups .and groups base).1 w).getD wOut false = (a :: as).all (fun u => w.getD u false) := by
  induction groups generalizing base w idx with
  | nil => simp at hidx
  | cons grp rest ih =>
    cases idx with
    | zero =>
      cases grp with
      | nil => rfl
      | cons a as =>
        simp only [List.getElem_cons_zero, buildGroups]
        let wOut := if as.length = 0 then a else base + as.length - 1
        refine ⟨wOut, rfl, ?_, ?_⟩
        · have ha : a < base := hgrp (a :: as) List.mem_cons_self a List.mem_cons_self
          dsimp only [wOut]
          simp only [List.length_append, opChain_length]
          split_ifs <;> omega
        · rw [runG_append]
          have hwOut_lt : wOut < (runG (opChain .and base a as) w).length := by
            rw [runG_length, hlen, opChain_length]
            have ha : a < base := hgrp (a :: as) List.mem_cons_self a List.mem_cons_self
            dsimp only [wOut]
            split_ifs <;> omega
          rw [runG_prefix _ _ _ hwOut_lt]
          have ha : a < base := hgrp (a :: as) List.mem_cons_self a List.mem_cons_self
          have has : ∀ u ∈ as, u < base := fun u hu => hgrp (a :: as) List.mem_cons_self u (List.mem_cons_of_mem a hu)
          rw [andChain_eval base a as w hlen ha has]
          rfl
    | succ idx' =>
      have hidx' : idx' < rest.length := Nat.lt_of_succ_lt_succ hidx
      cases grp with
      | nil =>
        exact ih base w hlen (fun g hg => hgrp g (List.mem_cons_of_mem [] hg)) idx' hidx'
      | cons a as =>
        simp only [List.getElem_cons_succ, buildGroups]
        let w1 := runG (opChain .and base a as) w
        have hw1_len : w1.length = base + as.length := by
          simp [w1, runG_length, hlen, opChain_length]
        have hih := ih (base + as.length) w1 hw1_len
          (fun g hg u hu => by have := hgrp g (List.mem_cons_of_mem (a :: as) hg) u hu; omega) idx' hidx'
        cases hrest : rest[idx']'hidx' with
        | nil =>
          rw [hrest] at hih
          exact hih
        | cons b bs =>
          rw [hrest] at hih
          obtain ⟨wOut, ht, hwlt, hev⟩ := hih
          refine ⟨wOut, ht, ?_, ?_⟩
          · simp only [List.length_append, opChain_length]; omega
          · rw [runG_append]
            change (runG (buildGroups .and rest (base + as.length)).1 w1).getD wOut false = _
            rw [hev]
            apply Bool.eq_iff_iff.mpr
            simp only [List.all_eq_true]
            refine forall_congr' fun u => imp_congr_right fun hu => ?_
            have hult : u < w.length := by
              rw [hlen]
              have hmem : (b :: bs) ∈ rest := hrest ▸ List.getElem_mem hidx'
              exact hgrp (b :: bs) (List.mem_cons_of_mem (a :: as) hmem) u hu
            rw [runG_prefix _ _ _ hult]

lemma buildGroups_eval_or (groups : List (List ℕ)) (base : ℕ) (w : List Bool)
    (hlen : w.length = base) (hgrp : ∀ grp ∈ groups, ∀ u ∈ grp, u < base)
    (idx : ℕ) (hidx : idx < groups.length) :
    match (groups[idx]'hidx), ((buildGroups .or groups base).2[idx]'(by rw [buildGroups_taps_len]; exact hidx)) with
    | [], t => t = none
    | a :: as, t => ∃ wOut, t = some wOut ∧ wOut < base + (buildGroups .or groups base).1.length ∧
        (runG (buildGroups .or groups base).1 w).getD wOut false = (a :: as).any (fun u => w.getD u false) := by
  induction groups generalizing base w idx with
  | nil => simp at hidx
  | cons grp rest ih =>
    cases idx with
    | zero =>
      cases grp with
      | nil => rfl
      | cons a as =>
        simp only [List.getElem_cons_zero, buildGroups]
        let wOut := if as.length = 0 then a else base + as.length - 1
        refine ⟨wOut, rfl, ?_, ?_⟩
        · have ha : a < base := hgrp (a :: as) List.mem_cons_self a List.mem_cons_self
          dsimp only [wOut]
          simp only [List.length_append, opChain_length]
          split_ifs <;> omega
        · rw [runG_append]
          have hwOut_lt : wOut < (runG (opChain .or base a as) w).length := by
            rw [runG_length, hlen, opChain_length]
            have ha : a < base := hgrp (a :: as) List.mem_cons_self a List.mem_cons_self
            dsimp only [wOut]
            split_ifs <;> omega
          rw [runG_prefix _ _ _ hwOut_lt]
          have ha : a < base := hgrp (a :: as) List.mem_cons_self a List.mem_cons_self
          have has : ∀ u ∈ as, u < base := fun u hu => hgrp (a :: as) List.mem_cons_self u (List.mem_cons_of_mem a hu)
          rw [orChain_eval base a as w hlen ha has]
          rfl
    | succ idx' =>
      have hidx' : idx' < rest.length := Nat.lt_of_succ_lt_succ hidx
      cases grp with
      | nil =>
        exact ih base w hlen (fun g hg => hgrp g (List.mem_cons_of_mem [] hg)) idx' hidx'
      | cons a as =>
        simp only [List.getElem_cons_succ, buildGroups]
        let w1 := runG (opChain .or base a as) w
        have hw1_len : w1.length = base + as.length := by
          simp [w1, runG_length, hlen, opChain_length]
        have hih := ih (base + as.length) w1 hw1_len
          (fun g hg u hu => by have := hgrp g (List.mem_cons_of_mem (a :: as) hg) u hu; omega) idx' hidx'
        cases hrest : rest[idx']'hidx' with
        | nil =>
          rw [hrest] at hih
          exact hih
        | cons b bs =>
          rw [hrest] at hih
          obtain ⟨wOut, ht, hwlt, hev⟩ := hih
          refine ⟨wOut, ht, ?_, ?_⟩
          · simp only [List.length_append, opChain_length]; omega
          · rw [runG_append]
            change (runG (buildGroups .or rest (base + as.length)).1 w1).getD wOut false = _
            rw [hev]
            apply Bool.eq_iff_iff.mpr
            simp only [List.any_eq_true]
            refine exists_congr fun u => and_congr_right fun hu => ?_
            have hult : u < w.length := by
              rw [hlen]
              have hmem : (b :: bs) ∈ rest := hrest ▸ List.getElem_mem hidx'
              exact hgrp (b :: bs) (List.mem_cons_of_mem (a :: as) hmem) u hu
            rw [runG_prefix _ _ _ hult]

def shiftIdx (n L u : ℕ) : ℕ := if u < n then u else L + (u - n)

def shiftGate (n L : ℕ) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (shiftIdx n L)⟩

def shiftGates (n L : ℕ) (gs : List Gate) : List Gate :=
  gs.map (shiftGate n L)

lemma shiftGates_length (n L : ℕ) (gs : List Gate) : (shiftGates n L gs).length = gs.length :=
  List.length_map _

lemma shiftGates_monotone (n L : ℕ) (gs : List Gate)
    (hm : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ shiftGates n L gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
  have hqm := hm q hq
  exact ⟨hqm.1, by simp [shiftGate, hqm.2]⟩

lemma shiftGates_eval (n L : ℕ) (hL : n ≤ L) (gs : List Gate) (w1 w2 : List Bool)
    (hw1 : n ≤ w1.length) (hw2 : w2.length = L + (w1.length - n))
    (hag : ∀ u, w2.getD (shiftIdx n L u) false = w1.getD u false) :
    ∀ u, (runG (shiftGates n L gs) w2).getD (shiftIdx n L u) false = (runG gs w1).getD u false := by
  induction gs generalizing w1 w2 with
  | nil => exact hag
  | cons g gs ih =>
    simp only [shiftGates, List.map_cons, runG_cons]
    have hval : (shiftGate n L g).op.eval ((shiftGate n L g).inputs.map fun i => w2.getD i false) =
        g.op.eval (g.inputs.map fun i => w1.getD i false) := by
      dsimp only [shiftGate]
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun u _ => hag u
    rw [hval]
    set v := g.op.eval (g.inputs.map fun i => w1.getD i false)
    apply ih (w1 ++ [v]) (w2 ++ [v]) (by simp; omega) (by simp [hw2]; omega)
    intro u
    by_cases hlt1 : u < w1.length
    · have hlt2 : shiftIdx n L u < w2.length := by
        dsimp only [shiftIdx]
        split_ifs <;> omega
      rw [getD_append_lt _ _ _ _ hlt2, getD_append_lt _ _ _ _ hlt1]
      exact hag u
    · by_cases heq1 : u = w1.length
      · subst heq1
        have hsh : shiftIdx n L w1.length = w2.length := by
          dsimp only [shiftIdx]
          have hnl : ¬ w1.length < n := by omega
          simp [hnl, hw2]
        rw [hsh, getD_snoc_eq, getD_snoc_eq]
      · have hgt2 : (w2 ++ [v]).length ≤ shiftIdx n L u := by
          dsimp only [shiftIdx]
          have hnl : ¬ u < n := by omega
          simp only [hnl, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
          omega
        rw [getD_out _ _ _ hgt2, getD_out _ _ _ (by simp; omega)]

lemma sum_fin_list_eq {k : ℕ} (f : Fin k → ℕ) :
    ((List.finRange k).map f).sum = Finset.univ.sum f := by
  have hperm : (List.finRange k).Perm (Finset.univ : Finset (Fin k)).toList := by
    refine List.perm_ext_iff_of_nodup (List.nodup_finRange k) (Finset.nodup_toList _) |>.mpr ?_
    intro x; simp
  rw [(hperm.map f).sum_eq, Finset.sum_eq_multiset_sum, ← Finset.coe_toList (Finset.univ : Finset (Fin k)),
      Multiset.map_coe, Multiset.sum_coe]

lemma main_equiv (n k p : ℕ) (C : Circuit) (hC : Monotone2 C)
    (M : Fin k → Finset (Fin n)) (Q : Finset (Finset (Fin n))) (s : ℕ) (hs : C.size + n + k + 4 ≤ s)
    (raw : Finset (Fin n) → List Bool)
    (hraw_len : ∀ X, (raw X).length = n)
    (hraw_get : ∀ X (i : Fin n), (raw X).getD i.val false = true ↔ i ∈ X)
    (crit : Finset (Fin n) → Finset (Fin n))
    (hcrit_pos : ∀ X, C.eval (raw X) = true → ∀ i, i ∈ crit X ↔ i ∈ X ∧ C.eval (raw (X.erase i)) = true)
    (hcrit_neg : ∀ X, C.eval (raw X) = false → ∀ i, i ∈ crit X ↔ i ∉ X ∧ C.eval (raw (insert i X)) = false)
    (canSplit : Finset (Fin n) → Prop)
    (hcanSplit : ∀ U, canSplit U ↔ ∃ A : Fin k → Finset (Fin n),
      (∀ j, A j ⊆ M j) ∧ (Finset.univ.biUnion A = U) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (Finset.univ.sum (fun j => (A j).card - 1)) ≤ p)
    (interEq : Fin k → Finset (Fin n) → Finset (Fin n) → Prop)
    (hinter : ∀ j X Y, interEq j X Y ↔ ∀ i, (i ∈ X ∧ i ∈ M j) ↔ (i ∈ Y ∧ i ∈ M j)) :
    (∀ (P D : Circuit) (tap : Fin k → ℕ),
      Monotone2 P → P.size ≤ p → Monotone2 D → D.size ≤ s →
      (∀ (j : Fin k) (X Y : Finset (Fin n)), interEq j X Y →
        (P.wires (raw X)).getD (tap j) false = (P.wires (raw Y)).getD (tap j) false) →
      (∀ X ∈ Q, D.eval (P.wires (raw X) ++ List.ofFn (fun j => !((P.wires (raw X)).getD (tap j) false))) = C.eval (raw X)) →
      ∀ X : Finset (Fin n),
        D.eval (P.wires (raw X) ++ List.ofFn (fun j => !((P.wires (raw X)).getD (tap j) false))) = C.eval (raw X)) ↔
    ∀ X : Finset (Fin n), canSplit (crit X) → X ∈ Q := by
  have hraw_mono : ∀ X Y : Finset (Fin n), X ⊆ Y →
      ∀ u, (raw X).getD u false = true → (raw Y).getD u false = true := by
    intro X Y hsub u hu
    have hult : u < n := by
      by_contra hge
      rw [getD_out _ _ _ (by rw [hraw_len]; omega)] at hu; simp at hu
    exact (hraw_get Y ⟨u, hult⟩).mpr (hsub ((hraw_get X ⟨u, hult⟩).mp hu))
  have htarget_mono : ∀ X Y : Finset (Fin n), X ⊆ Y → C.eval (raw X) = true → C.eval (raw Y) = true := by
    intro X Y hsub hX
    exact eval_mono C hC (raw X) (raw Y) (by rw [hraw_len, hraw_len]) (hraw_mono X Y hsub) hX
  have hraw_false : ∀ X (i : Fin n), (raw X).getD i.val false = false ↔ i ∉ X := by
    intro X i
    constructor
    · intro hf hm; rw [(hraw_get X i).mpr hm] at hf; exact Bool.false_ne_true hf.symm
    · intro hnm
      cases hv : (raw X).getD i.val false with
      | false => rfl
      | true => exact absurd ((hraw_get X i).mp hv) hnm
  constructor
  · intro hall X hsplit
    by_contra hnotQ
    obtain ⟨A, hAM, hAbiu, hAdisj, hAsum⟩ := (hcanSplit (crit X)).mp hsplit
    cases hXval : C.eval (raw X) with
    | true =>
      let groups : List (List ℕ) := (List.finRange k).map fun j => (A j).toList.map Fin.val
      let bg := buildGroups .and groups n
      let P : Circuit := ⟨bg.1, 0⟩
      let tap : Fin k → ℕ := fun j =>
        (bg.2[j.val]'(by rw [buildGroups_taps_len]; simp [groups])).getD (n + bg.1.length)
      have hPmono : Monotone2 P := buildGroups_monotone .and (Or.inl rfl) groups n
      have hPsize : P.size ≤ p := by
        change bg.1.length ≤ p
        rw [buildGroups_gates_len]
        have hmap : groups.map (fun g => g.length - 1) = (List.finRange k).map (fun j => (A j).card - 1) := by
          simp only [groups, List.map_map]
          refine List.map_congr_left fun j _ => ?_
          simp [Finset.length_toList]
        rw [hmap, sum_fin_list_eq]
        exact hAsum
      have hgrp_lt : ∀ grp ∈ groups, ∀ u ∈ grp, u < n := by
        intro grp hg u hu
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
        exact i.isLt
      have hbit_spec : ∀ Y (j : Fin k),
          ((A j = ∅ ∧ (P.wires (raw Y)).getD (tap j) false = false) ∨
           ((A j).Nonempty ∧ ((P.wires (raw Y)).getD (tap j) false = true ↔ A j ⊆ Y))) := by
        intro Y j
        have hidx : j.val < groups.length := by simp [groups]
        have hev := buildGroups_eval_and groups n (raw Y) (hraw_len Y) hgrp_lt j.val hidx
        have hg_eq : groups[j.val]'hidx = (A j).toList.map Fin.val := by
          simp [groups]
        cases hlist : (A j).toList with
        | nil =>
          left
          have hAe : A j = ∅ := Finset.toList_eq_nil.mp hlist
          refine ⟨hAe, ?_⟩
          have hgn : groups[j.val]'hidx = [] := by rw [hg_eq, hlist]; rfl
          rw [hgn] at hev
          have htap : tap j = n + bg.1.length := by dsimp only [tap]; rw [hev]; rfl
          rw [htap]
          exact getD_out _ _ _ (by change (runG bg.1 (raw Y)).length ≤ n + bg.1.length; rw [runG_length, hraw_len])
        | cons a as =>
          right
          have hAne : (A j).Nonempty := by
            have ha : a ∈ (A j).toList := by rw [hlist]; exact List.mem_cons_self
            exact ⟨a, Finset.mem_toList.mp ha⟩
          refine ⟨hAne, ?_⟩
          have hgn : groups[j.val]'hidx = a.val :: as.map Fin.val := by rw [hg_eq, hlist]; rfl
          rw [hgn] at hev
          obtain ⟨wOut, ht, _, heq⟩ := hev
          have htap : tap j = wOut := by dsimp only [tap]; rw [ht]; rfl
          rw [htap]
          change (runG bg.1 (raw Y)).getD wOut false = true ↔ A j ⊆ Y
          rw [heq, List.all_eq_true]
          constructor
          · intro hall_u i hi
            have him : i.val ∈ a.val :: as.map Fin.val := by
              have h1 : i ∈ a :: as := hlist ▸ Finset.mem_toList.mpr hi
              simpa [List.map_cons] using List.mem_map_of_mem (f := Fin.val) h1
            exact (hraw_get Y i).mp (hall_u i.val him)
          · intro hsub u hu
            have h1 : u ∈ (A j).toList.map Fin.val := by rw [hlist]; exact hu
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1
            exact (hraw_get Y i).mpr (hsub (Finset.mem_toList.mp hi))
      have hdep : ∀ j Y1 Y2, interEq j Y1 Y2 →
          (P.wires (raw Y1)).getD (tap j) false = (P.wires (raw Y2)).getD (tap j) false := by
        intro j Y1 Y2 hint
        have hi := (hinter j Y1 Y2).mp hint
        rcases hbit_spec Y1 j with ⟨hAe, h1⟩ | ⟨hAne, h1⟩
        · rcases hbit_spec Y2 j with ⟨_, h2⟩ | ⟨hAne2, _⟩
          · rw [h1, h2]
          · rw [hAe] at hAne2; simp at hAne2
        · rcases hbit_spec Y2 j with ⟨hAe2, _⟩ | ⟨_, h2⟩
          · rw [hAe2] at hAne; simp at hAne
          · apply Bool.eq_iff_iff.mpr
            rw [h1, h2]
            constructor
            · intro hsub i hiA
              exact ((hi i).mp ⟨hsub hiA, hAM j hiA⟩).1
            · intro hsub i hiA
              exact ((hi i).mpr ⟨hsub hiA, hAM j hiA⟩).1
      let L := n + P.size + k
      let wFalse := L + C.size
      let outC := if C.output < n then C.output else if C.output < n + C.size then L + (C.output - n) else wFalse
      let activeJ : Finset (Fin k) := Finset.univ.filter (fun j => (A j).Nonempty)
      let gsWires : List ℕ := ((Finset.univ \ X).toList.map Fin.val) ++ (activeJ.toList.map fun j => n + P.size + j.val)
      let gChain := opChain .or (wFalse + 1) wFalse gsWires
      let wGuard := if gsWires.length = 0 then wFalse else wFalse + 1 + gsWires.length - 1
      let D : Circuit := ⟨shiftGates n L C.gates ++ [⟨.or, []⟩] ++ gChain ++ [⟨.and, [outC, wGuard]⟩], wFalse + 1 + gsWires.length⟩
      have hDmono : Monotone2 D := by
        intro g hg
        simp only [D, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with ((h1 | rfl) | h3) | rfl
        · exact shiftGates_monotone n L C.gates hC g h1
        · exact ⟨Or.inr rfl, by decide⟩
        · exact opChain_monotone .or (Or.inr rfl) _ _ _ g h3
        · exact ⟨Or.inl rfl, le_rfl⟩
      have hgs_len : gsWires.length ≤ n + k := by
        simp only [gsWires, List.length_append, List.length_map, Finset.length_toList]
        have h1 : (Finset.univ \ X).card ≤ n := by
          calc (Finset.univ \ X).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card Finset.sdiff_subset
            _ = n := Fintype.card_fin n
        have h2 : activeJ.card ≤ k := by
          calc activeJ.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = k := Fintype.card_fin k
        omega
      have hDsize : D.size ≤ s := by
        simp only [D, gChain, Circuit.size, List.length_append, shiftGates_length, opChain_length, List.length_cons, List.length_nil]
        dsimp only [Circuit.size] at hs
        omega
      have hgs_lt : ∀ u ∈ gsWires, u < L := by
        intro u hu
        simp only [gsWires, List.mem_append, List.mem_map] at hu
        rcases hu with ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩
        · have := i.isLt; omega
        · have := j.isLt; omega
      have hDeval : ∀ Y : Finset (Fin n),
          D.eval (P.wires (raw Y) ++ List.ofFn (fun j => !((P.wires (raw Y)).getD (tap j) false))) =
            (C.eval (raw Y) && gsWires.any (fun u =>
              (P.wires (raw Y) ++ List.ofFn (fun j => !((P.wires (raw Y)).getD (tap j) false))).getD u false)) := by
        intro Y
        let wIn := P.wires (raw Y) ++ List.ofFn (fun j => !((P.wires (raw Y)).getD (tap j) false))
        have hwIn_len : wIn.length = L := by
          simp only [wIn, List.length_append, List.length_ofFn, L, Circuit.size]
          change (runG bg.1 (raw Y)).length + k = n + bg.1.length + k
          rw [runG_length, hraw_len]
        have hwIn_pref : ∀ u, wIn.getD (shiftIdx n L u) false = (raw Y).getD u false := by
          intro u
          by_cases hu : u < n
          · simp only [shiftIdx, hu, ↓reduceIte]
            have hltP : u < (P.wires (raw Y)).length := by
              change u < (runG bg.1 (raw Y)).length; rw [runG_length, hraw_len]; omega
            rw [getD_append_lt _ _ _ _ hltP]
            exact runG_prefix bg.1 (raw Y) u (by rw [hraw_len]; exact hu)
          · simp only [shiftIdx, hu, ↓reduceIte]
            rw [getD_out wIn false _ (by rw [hwIn_len]; omega), getD_out (raw Y) false _ (by rw [hraw_len]; omega)]
        let w1 := runG (shiftGates n L C.gates) wIn
        have hw1_len : w1.length = wFalse := by
          simp only [w1, runG_length, hwIn_len, shiftGates_length, wFalse, Circuit.size]
        have hw1_outC : w1.getD (shiftIdx n L C.output) false = C.eval (raw Y) :=
          shiftGates_eval n L (by omega) C.gates (raw Y) wIn (by rw [hraw_len])
            (by rw [hwIn_len, hraw_len]; omega) hwIn_pref C.output
        have hw1_in : ∀ u < L, w1.getD u false = wIn.getD u false :=
          fun u hu => runG_prefix _ _ u (by rw [hwIn_len]; exact hu)
        let w2 := w1 ++ [false]
        have hw2_len : w2.length = wFalse + 1 := by simp [w2, hw1_len]
        let w3 := runG gChain w2
        have hw3_len : w3.length = wFalse + 1 + gsWires.length := by
          simp [w3, runG_length, hw2_len, gChain, opChain_length]
        have hw3_guard : w3.getD wGuard false = gsWires.any (fun u => wIn.getD u false) := by
          have he := orChain_eval (wFalse + 1) wFalse gsWires w2 hw2_len (by omega)
            (fun u hu => by have := hgs_lt u hu; omega)
          change w3.getD wGuard false = _
          rw [he]
          have hwf : w2.getD wFalse false = false := by
            dsimp only [w2]; rw [← hw1_len, getD_snoc_eq]
          rw [hwf, Bool.false_or]
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true]
          refine exists_congr fun u => and_congr_right fun hu => ?_
          have hult : u < L := hgs_lt u hu
          have hlt1 : u < w1.length := by rw [hw1_len]; omega
          dsimp only [w2]
          rw [getD_append_lt _ _ _ _ hlt1, hw1_in u hult]
        have hw3_outC : w3.getD outC false = C.eval (raw Y) := by
          have hout_lt2 : outC < w2.length := by
            rw [hw2_len]; dsimp only [outC, wFalse]; split_ifs <;> omega
          rw [runG_prefix _ _ _ hout_lt2]
          dsimp only [outC]
          by_cases hc1 : C.output < n
          · simp only [hc1, ↓reduceIte]
            dsimp only [w2]
            rw [getD_append_lt _ _ _ _ (by rw [hw1_len]; omega)]
            have hsh : shiftIdx n L C.output = C.output := by simp [shiftIdx, hc1]
            rw [← hsh, hw1_outC]
          · simp only [hc1, ↓reduceIte]
            by_cases hc2 : C.output < n + C.size
            · simp only [hc2, ↓reduceIte]
              dsimp only [w2]
              rw [getD_append_lt _ _ _ _ (by rw [hw1_len]; omega)]
              have hsh : shiftIdx n L C.output = L + (C.output - n) := by simp [shiftIdx, hc1]
              rw [← hsh, hw1_outC]
            · simp only [hc2, ↓reduceIte]
              have hwf : w2.getD wFalse false = false := by dsimp only [w2]; rw [← hw1_len, getD_snoc_eq]
              rw [hwf]
              symm
              change (runG C.gates (raw Y)).getD C.output false = false
              exact getD_out _ _ _ (by rw [runG_length, hraw_len]; change n + C.size ≤ C.output; omega)
        change (runG (shiftGates n L C.gates ++ [⟨.or, []⟩] ++ gChain ++ [⟨.and, [outC, wGuard]⟩]) wIn).getD (wFalse + 1 + gsWires.length) false = _
        rw [runG_append, runG_append, runG_append]
        have hw2_eq : runG [⟨.or, []⟩] w1 = w2 := by
          rw [runG_cons, runG_nil]; rfl
        change (runG [⟨.and, [outC, wGuard]⟩] (runG gChain (runG [⟨.or, []⟩] w1))).getD (wFalse + 1 + gsWires.length) false = _
        rw [hw2_eq]
        change (runG [⟨.and, [outC, wGuard]⟩] w3).getD (wFalse + 1 + gsWires.length) false = _
        rw [runG_cons, runG_nil, ← hw3_len, getD_snoc_eq]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true]
        rw [hw3_outC, hw3_guard]; rfl
      have hwin_i : ∀ Y (i : Fin n),
          (P.wires (raw Y) ++ List.ofFn (fun j => !((P.wires (raw Y)).getD (tap j) false))).getD i.val false = true ↔ i ∈ Y := by
        intro Y i
        have hltP : i.val < (P.wires (raw Y)).length := by
          change i.val < (runG bg.1 (raw Y)).length; rw [runG_length, hraw_len]; have := i.isLt; omega
        rw [getD_append_lt _ _ _ _ hltP]
        change (runG bg.1 (raw Y)).getD i.val false = true ↔ i ∈ Y
        rw [runG_prefix bg.1 (raw Y) i.val (by rw [hraw_len]; exact i.isLt)]
        exact hraw_get Y i
      have hwin_j : ∀ Y (j : Fin k),
          (P.wires (raw Y) ++ List.ofFn (fun j => !((P.wires (raw Y)).getD (tap j) false))).getD (n + P.size + j.val) false =
            !((P.wires (raw Y)).getD (tap j) false) := by
        intro Y j
        have hlenP : (P.wires (raw Y)).length = n + P.size := by
          change (runG bg.1 (raw Y)).length = n + bg.1.length; rw [runG_length, hraw_len]
        rw [getD_append_ge _ _ _ _ (by rw [hlenP]; omega), hlenP, Nat.add_sub_cancel_left]
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        simp only [j.isLt, ↓reduceDIte, Option.getD_some, Fin.eta]
      have hagree_ne : ∀ Y : Finset (Fin n), Y ≠ X →
          D.eval (P.wires (raw Y) ++ List.ofFn (fun j => !((P.wires (raw Y)).getD (tap j) false))) = C.eval (raw Y) := by
        intro Y hne
        rw [hDeval Y]
        cases hYv : C.eval (raw Y) with
        | false => rfl
        | true =>
          simp only [Bool.true_and, List.any_eq_true]
          by_cases hsub : Y ⊆ X
          · have hex : ∃ i ∈ X, i ∉ Y := by
              by_contra hall_in
              push Not at hall_in
              apply hne
              ext i
              exact ⟨fun h => hsub h, fun h => hall_in i h⟩
            obtain ⟨i, hiX, hiY⟩ := hex
            have hYsub : Y ⊆ X.erase i := fun q hq => Finset.mem_erase.mpr ⟨fun he => hiY (he ▸ hq), hsub hq⟩
            have herase : C.eval (raw (X.erase i)) = true := htarget_mono Y (X.erase i) hYsub hYv
            have hicrit : i ∈ crit X := (hcrit_pos X hXval i).mpr ⟨hiX, herase⟩
            rw [← hAbiu] at hicrit
            obtain ⟨j, _, hiA⟩ := Finset.mem_biUnion.mp hicrit
            have hjAct : j ∈ activeJ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨i, hiA⟩⟩
            refine ⟨n + P.size + j.val, List.mem_append_right _ (List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hjAct, rfl⟩), ?_⟩
            rw [hwin_j Y j]
            rcases hbit_spec Y j with ⟨hAe, _⟩ | ⟨_, hiff⟩
            · rw [hAe] at hiA; simp at hiA
            · have hnot : ¬ (A j ⊆ Y) := fun hs => hiY (hs hiA)
              cases hv : (P.wires (raw Y)).getD (tap j) false with
              | false => rfl
              | true => exact absurd (hiff.mp hv) hnot
          · rw [Finset.not_subset] at hsub
            obtain ⟨i, hiY, hiX⟩ := hsub
            have hiS : i ∈ Finset.univ \ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiX⟩
            exact ⟨i.val, List.mem_append_left _ (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hiS, rfl⟩), (hwin_i Y i).mpr hiY⟩
      have hbad := hall P D tap hPmono hPsize hDmono hDsize hdep
        (fun Y hYQ => hagree_ne Y (fun he => hnotQ (he ▸ hYQ))) X
      rw [hDeval X, hXval] at hbad
      simp only [Bool.true_and] at hbad
      obtain ⟨u, hu, htrue⟩ := List.any_eq_true.mp hbad
      simp only [gsWires, List.mem_append, List.mem_map] at hu
      rcases hu with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
      · have hiX : i ∉ X := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hi)).2
        exact hiX ((hwin_i X i).mp htrue)
      · have hjAct : (A j).Nonempty := (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
        rw [hwin_j X j] at htrue
        rcases hbit_spec X j with ⟨hAe, _⟩ | ⟨_, hiff⟩
        · rw [hAe] at hjAct; simp at hjAct
        · have hAjX : A j ⊆ X := by
            intro i hiA
            have hic : i ∈ crit X := by rw [← hAbiu]; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hiA⟩
            exact ((hcrit_pos X hXval i).mp hic).1
          rw [hiff.mpr hAjX] at htrue
          simp at htrue
    | false =>
      let groups : List (List ℕ) := (List.finRange k).map fun j => (A j).toList.map Fin.val
      let bg := buildGroups .or groups n
      let P : Circuit := ⟨bg.1, 0⟩
      let tap : Fin k → ℕ := fun j =>
        (bg.2[j.val]'(by rw [buildGroups_taps_len]; simp [groups])).getD (n + bg.1.length)
      have hPmono : Monotone2 P := buildGroups_monotone .or (Or.inr rfl) groups n
      have hPsize : P.size ≤ p := by
        change bg.1.length ≤ p
        rw [buildGroups_gates_len]
        have hmap : groups.map (fun g => g.length - 1) = (List.finRange k).map (fun j => (A j).card - 1) := by
          simp only [groups, List.map_map]
          refine List.map_congr_left fun j _ => ?_
          simp [Finset.length_toList]
        rw [hmap, sum_fin_list_eq]
        exact hAsum
      have hgrp_lt : ∀ grp ∈ groups, ∀ u ∈ grp, u < n := by
        intro grp hg u hu
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
        exact i.isLt
      have hbit_spec : ∀ Y (j : Fin k),
          ((A j = ∅ ∧ (P.wires (raw Y)).getD (tap j) false = false) ∨
           ((A j).Nonempty ∧ ((P.wires (raw Y)).getD (tap j) false = true ↔ ∃ i ∈ A j, i ∈ Y))) := by
        intro Y j
        have hidx : j.val < groups.length := by simp [groups]
        have hev := buildGroups_eval_or groups n (raw Y) (hraw_len Y) hgrp_lt j.val hidx
        have hg_eq : groups[j.val]'hidx = (A j).toList.map Fin.val := by simp [groups]
        cases hlist : (A j).toList with
        | nil =>
          left
          have hAe : A j = ∅ := Finset.toList_eq_nil.mp hlist
          refine ⟨hAe, ?_⟩
          have hgn : groups[j.val]'hidx = [] := by rw [hg_eq, hlist]; rfl
          rw [hgn] at hev
          have htap : tap j = n + bg.1.length := by dsimp only [tap]; rw [hev]; rfl
          rw [htap]
          exact getD_out _ _ _ (by change (runG bg.1 (raw Y)).length ≤ n + bg.1.length; rw [runG_length, hraw_len])
        | cons a as =>
          right
          have hAne : (A j).Nonempty := by
            have ha : a ∈ (A j).toList := by rw [hlist]; exact List.mem_cons_self
            exact ⟨a, Finset.mem_toList.mp ha⟩
          refine ⟨hAne, ?_⟩
          have hgn : groups[j.val]'hidx = a.val :: as.map Fin.val := by rw [hg_eq, hlist]; rfl
          rw [hgn] at hev
          obtain ⟨wOut, ht, _, heq⟩ := hev
          have htap : tap j = wOut := by dsimp only [tap]; rw [ht]; rfl
          rw [htap]
          change (runG bg.1 (raw Y)).getD wOut false = true ↔ ∃ i ∈ A j, i ∈ Y
          rw [heq, List.any_eq_true]
          constructor
          · rintro ⟨u, hu, hru⟩
            have h1 : u ∈ (A j).toList.map Fin.val := by rw [hlist]; exact hu
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1
            exact ⟨i, Finset.mem_toList.mp hi, (hraw_get Y i).mp hru⟩
          · rintro ⟨i, hiA, hiY⟩
            have him : i.val ∈ a.val :: as.map Fin.val := by
              have h1 : i ∈ a :: as := hlist ▸ Finset.mem_toList.mpr hiA
              simpa [List.map_cons] using List.mem_map_of_mem (f := Fin.val) h1
            exact ⟨i.val, him, (hraw_get Y i).mpr hiY⟩
      have hdep : ∀ j Y1 Y2, interEq j Y1 Y2 →
          (P.wires (raw Y1)).getD (tap j) false = (P.wires (raw Y2)).getD (tap j) false := by
        intro j Y1 Y2 hint
        have hi := (hinter j Y1 Y2).mp hint
        rcases hbit_spec Y1 j with ⟨hAe, h1⟩ | ⟨hAne, h1⟩
        · rcases hbit_spec Y2 j with ⟨_, h2⟩ | ⟨hAne2, _⟩
          · rw [h1, h2]
          · rw [hAe] at hAne2; simp at hAne2
        · rcases hbit_spec Y2 j with ⟨hAe2, _⟩ | ⟨_, h2⟩
          · rw [hAe2] at hAne; simp at hAne
          · apply Bool.eq_iff_iff.mpr
            rw [h1, h2]
            constructor
            · rintro ⟨i, hiA, hi1⟩
              exact ⟨i, hiA, ((hi i).mp ⟨hi1, hAM j hiA⟩).1⟩
            · rintro ⟨i, hiA, hi2⟩
              exact ⟨i, hiA, ((hi i).mpr ⟨hi2, hAM j hiA⟩).1⟩
      let L := n + P.size + k
      let wFalse := L + C.size
      let wTrue := wFalse + 1
      let outC := if C.output < n then C.output else if C.output < n + C.size then L + (C.output - n) else wFalse
      let activeJ : Finset (Fin k) := Finset.univ.filter (fun j => (A j).Nonempty)
      let agWires : List ℕ := (X.toList.map Fin.val) ++ (activeJ.toList.map fun j => n + P.size + j.val)
      let aChain := opChain .and (wTrue + 1) wTrue agWires
      let wAG := if agWires.length = 0 then wTrue else wTrue + 1 + agWires.length - 1
      let D : Circuit := ⟨shiftGates n L C.gates ++ [⟨.or, []⟩, ⟨.and, []⟩] ++ aChain ++ [⟨.or, [outC, wAG]⟩], wTrue + 1 + agWires.length⟩
      have hDmono : Monotone2 D := by
        intro g hg
        simp only [D, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with ((h1 | rfl | rfl) | h3) | rfl
        · exact shiftGates_monotone n L C.gates hC g h1
        · exact ⟨Or.inr rfl, by decide⟩
        · exact ⟨Or.inl rfl, by decide⟩
        · exact opChain_monotone .and (Or.inl rfl) _ _ _ g h3
        · exact ⟨Or.inr rfl, le_rfl⟩
      have hag_len : agWires.length ≤ n + k := by
        simp only [agWires, List.length_append, List.length_map, Finset.length_toList]
        have h1 : X.card ≤ n := by
          calc X.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = n := Fintype.card_fin n
        have h2 : activeJ.card ≤ k := by
          calc activeJ.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = k := Fintype.card_fin k
        omega
      have hDsize : D.size ≤ s := by
        simp only [D, aChain, Circuit.size, List.length_append, shiftGates_length, opChain_length, List.length_cons, List.length_nil]
        dsimp only [Circuit.size] at hs
        omega
      have hag_lt : ∀ u ∈ agWires, u < L := by
        intro u hu
        simp only [agWires, List.mem_append, List.mem_map] at hu
        rcases hu with ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩
        · have := i.isLt; omega
        · have := j.isLt; omega
      have hDeval : ∀ Y : Finset (Fin n),
          D.eval (P.wires (raw Y) ++ List.ofFn (fun j => !((P.wires (raw Y)).getD (tap j) false))) =
            (C.eval (raw Y) || agWires.all (fun u =>
              (P.wires (raw Y) ++ List.ofFn (fun j => !((P.wires (raw Y)).getD (tap j) false))).getD u false)) := by
        intro Y
        let wIn := P.wires (raw Y) ++ List.ofFn (fun j => !((P.wires (raw Y)).getD (tap j) false))
        have hwIn_len : wIn.length = L := by
          simp only [wIn, List.length_append, List.length_ofFn, L, Circuit.size]
          change (runG bg.1 (raw Y)).length + k = n + bg.1.length + k
          rw [runG_length, hraw_len]
        have hwIn_pref : ∀ u, wIn.getD (shiftIdx n L u) false = (raw Y).getD u false := by
          intro u
          by_cases hu : u < n
          · simp only [shiftIdx, hu, ↓reduceIte]
            have hltP : u < (P.wires (raw Y)).length := by
              change u < (runG bg.1 (raw Y)).length; rw [runG_length, hraw_len]; omega
            rw [getD_append_lt _ _ _ _ hltP]
            exact runG_prefix bg.1 (raw Y) u (by rw [hraw_len]; exact hu)
          · simp only [shiftIdx, hu, ↓reduceIte]
            rw [getD_out wIn false _ (by rw [hwIn_len]; omega), getD_out (raw Y) false _ (by rw [hraw_len]; omega)]
        let w1 := runG (shiftGates n L C.gates) wIn
        have hw1_len : w1.length = wFalse := by
          simp only [w1, runG_length, hwIn_len, shiftGates_length, wFalse, Circuit.size]
        have hw1_outC : w1.getD (shiftIdx n L C.output) false = C.eval (raw Y) :=
          shiftGates_eval n L (by omega) C.gates (raw Y) wIn (by rw [hraw_len])
            (by rw [hwIn_len, hraw_len]; omega) hwIn_pref C.output
        have hw1_in : ∀ u < L, w1.getD u false = wIn.getD u false :=
          fun u hu => runG_prefix _ _ u (by rw [hwIn_len]; exact hu)
        let w2 := (w1 ++ [false]) ++ [true]
        have hw2_len : w2.length = wTrue + 1 := by simp [w2, hw1_len, wTrue]
        let w3 := runG aChain w2
        have hw3_len : w3.length = wTrue + 1 + agWires.length := by
          simp [w3, runG_length, hw2_len, aChain, opChain_length]
        have hw3_ag : w3.getD wAG false = agWires.all (fun u => wIn.getD u false) := by
          have he := andChain_eval (wTrue + 1) wTrue agWires w2 hw2_len (by omega)
            (fun u hu => by have := hag_lt u hu; omega)
          change w3.getD wAG false = _
          rw [he]
          have hwt : w2.getD wTrue false = true := by
            dsimp only [w2]
            have hl : (w1 ++ [false]).length = wTrue := by simp [hw1_len, wTrue]
            rw [← hl, getD_snoc_eq]
          rw [hwt, Bool.true_and]
          apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true]
          refine forall_congr' fun u => imp_congr_right fun hu => ?_
          have hult : u < L := hag_lt u hu
          have hlt1 : u < w1.length := by rw [hw1_len]; omega
          have hlt1b : u < (w1 ++ [false]).length := by simp; omega
          dsimp only [w2]
          rw [getD_append_lt _ _ _ _ hlt1b, getD_append_lt _ _ _ _ hlt1, hw1_in u hult]
        have hw3_outC : w3.getD outC false = C.eval (raw Y) := by
          have hout_lt2 : outC < w2.length := by
            rw [hw2_len]; dsimp only [outC, wTrue, wFalse]; split_ifs <;> omega
          rw [runG_prefix _ _ _ hout_lt2]
          dsimp only [outC]
          by_cases hc1 : C.output < n
          · simp only [hc1, ↓reduceIte]
            dsimp only [w2]
            rw [getD_append_lt _ _ _ _ (by simp [hw1_len]; omega),
                getD_append_lt _ _ _ _ (by rw [hw1_len]; omega)]
            have hsh : shiftIdx n L C.output = C.output := by simp [shiftIdx, hc1]
            rw [← hsh, hw1_outC]
          · simp only [hc1, ↓reduceIte]
            by_cases hc2 : C.output < n + C.size
            · simp only [hc2, ↓reduceIte]
              dsimp only [w2]
              rw [getD_append_lt _ _ _ _ (by simp [hw1_len]; omega),
                  getD_append_lt _ _ _ _ (by rw [hw1_len]; omega)]
              have hsh : shiftIdx n L C.output = L + (C.output - n) := by simp [shiftIdx, hc1]
              rw [← hsh, hw1_outC]
            · simp only [hc2, ↓reduceIte]
              have hwf : w2.getD wFalse false = false := by
                dsimp only [w2]
                rw [getD_append_lt _ _ _ _ (by simp [hw1_len]), ← hw1_len, getD_snoc_eq]
              rw [hwf]
              symm
              change (runG C.gates (raw Y)).getD C.output false = false
              exact getD_out _ _ _ (by rw [runG_length, hraw_len]; change n + C.size ≤ C.output; omega)
        change (runG (shiftGates n L C.gates ++ [⟨.or, []⟩, ⟨.and, []⟩] ++ aChain ++ [⟨.or, [outC, wAG]⟩]) wIn).getD (wTrue + 1 + agWires.length) false = _
        rw [runG_append, runG_append, runG_append]
        have hw2_eq : runG [⟨.or, []⟩, ⟨.and, []⟩] w1 = w2 := by
          rw [runG_cons, runG_cons, runG_nil]; rfl
        change (runG [⟨.or, [outC, wAG]⟩] (runG aChain (runG [⟨.or, []⟩, ⟨.and, []⟩] w1))).getD (wTrue + 1 + agWires.length) false = _
        rw [hw2_eq]
        change (runG [⟨.or, [outC, wAG]⟩] w3).getD (wTrue + 1 + agWires.length) false = _
        rw [runG_cons, runG_nil, ← hw3_len, getD_snoc_eq]
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false]
        rw [hw3_outC, hw3_ag]; rfl
      have hwin_i : ∀ Y (i : Fin n),
          (P.wires (raw Y) ++ List.ofFn (fun j => !((P.wires (raw Y)).getD (tap j) false))).getD i.val false = true ↔ i ∈ Y := by
        intro Y i
        have hltP : i.val < (P.wires (raw Y)).length := by
          change i.val < (runG bg.1 (raw Y)).length; rw [runG_length, hraw_len]; have := i.isLt; omega
        rw [getD_append_lt _ _ _ _ hltP]
        change (runG bg.1 (raw Y)).getD i.val false = true ↔ i ∈ Y
        rw [runG_prefix bg.1 (raw Y) i.val (by rw [hraw_len]; exact i.isLt)]
        exact hraw_get Y i
      have hwin_j : ∀ Y (j : Fin k),
          (P.wires (raw Y) ++ List.ofFn (fun j => !((P.wires (raw Y)).getD (tap j) false))).getD (n + P.size + j.val) false =
            !((P.wires (raw Y)).getD (tap j) false) := by
        intro Y j
        have hlenP : (P.wires (raw Y)).length = n + P.size := by
          change (runG bg.1 (raw Y)).length = n + bg.1.length; rw [runG_length, hraw_len]
        rw [getD_append_ge _ _ _ _ (by rw [hlenP]; omega), hlenP, Nat.add_sub_cancel_left]
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        simp only [j.isLt, ↓reduceDIte, Option.getD_some, Fin.eta]
      have hagree_ne : ∀ Y : Finset (Fin n), Y ≠ X →
          D.eval (P.wires (raw Y) ++ List.ofFn (fun j => !((P.wires (raw Y)).getD (tap j) false))) = C.eval (raw Y) := by
        intro Y hne
        rw [hDeval Y]
        cases hYv : C.eval (raw Y) with
        | true => rfl
        | false =>
          simp only [Bool.false_or]
          cases hal : agWires.all (fun u => (P.wires (raw Y) ++ List.ofFn (fun j => !((P.wires (raw Y)).getD (tap j) false))).getD u false) with
          | false => rfl
          | true =>
            exfalso
            rw [List.all_eq_true] at hal
            have hXsub : X ⊆ Y := fun i hiX =>
              (hwin_i Y i).mp (hal i.val (List.mem_append_left _ (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hiX, rfl⟩)))
            have hex : ∃ i ∈ Y, i ∉ X := by
              by_contra hall_in
              push Not at hall_in
              apply hne
              ext i
              exact ⟨fun h => hall_in i h, fun h => hXsub h⟩
            obtain ⟨i, hiY, hiX⟩ := hex
            have hinsSub : insert i X ⊆ Y := Finset.insert_subset_iff.mpr ⟨hiY, hXsub⟩
            have hins : C.eval (raw (insert i X)) = false := by
              cases hv : C.eval (raw (insert i X)) with
              | false => rfl
              | true =>
                have hYt := htarget_mono (insert i X) Y hinsSub hv
                rw [hYv] at hYt; exact False.elim (Bool.false_ne_true hYt)
            have hicrit : i ∈ crit X := (hcrit_neg X hXval i).mpr ⟨hiX, hins⟩
            rw [← hAbiu] at hicrit
            obtain ⟨j, _, hiA⟩ := Finset.mem_biUnion.mp hicrit
            have hjAct : j ∈ activeJ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨i, hiA⟩⟩
            have htr := hal (n + P.size + j.val) (List.mem_append_right _ (List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hjAct, rfl⟩))
            rw [hwin_j Y j] at htr
            rcases hbit_spec Y j with ⟨hAe, _⟩ | ⟨_, hiff⟩
            · rw [hAe] at hiA; simp at hiA
            · rw [hiff.mpr ⟨i, hiA, hiY⟩] at htr
              simp at htr
      have hbad := hall P D tap hPmono hPsize hDmono hDsize hdep
        (fun Y hYQ => hagree_ne Y (fun he => hnotQ (he ▸ hYQ))) X
      rw [hDeval X, hXval] at hbad
      simp only [Bool.false_or] at hbad
      have hall_t : agWires.all (fun u => (P.wires (raw X) ++ List.ofFn (fun j => !((P.wires (raw X)).getD (tap j) false))).getD u false) = true := by
        rw [List.all_eq_true]
        intro u hu
        simp only [agWires, List.mem_append, List.mem_map] at hu
        rcases hu with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
        · exact (hwin_i X i).mpr (Finset.mem_toList.mp hi)
        · have hjAct : (A j).Nonempty := (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
          rw [hwin_j X j]
          rcases hbit_spec X j with ⟨hAe, _⟩ | ⟨_, hiff⟩
          · rw [hAe] at hjAct; simp at hjAct
          · have hno : ¬ ∃ i ∈ A j, i ∈ X := by
              rintro ⟨i, hiA, hiX⟩
              have hic : i ∈ crit X := by rw [← hAbiu]; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hiA⟩
              exact ((hcrit_neg X hXval i).mp hic).1 hiX
            cases hv : (P.wires (raw X)).getD (tap j) false with
            | false => rfl
            | true => exact absurd (hiff.mp hv) hno
      rw [hall_t] at hbad
      exact Bool.false_ne_true hbad.symm
  · intro hQ P D tap hPmono hPsize hDmono hDsize hdep hagree
    let ws : Finset (Fin n) → List Bool := fun X => P.wires (raw X)
    let bit : Finset (Fin n) → Fin k → Bool := fun X j => (ws X).getD (tap j) false
    let res : Finset (Fin n) → Bool := fun X => D.eval (ws X ++ List.ofFn (fun j => !(bit X j)))
    have hws_len : ∀ X, (ws X).length = n + P.gates.length := fun X => by
      change (runG P.gates (raw X)).length = n + P.gates.length; rw [runG_length, hraw_len]
    have hws_mono : ∀ X Y : Finset (Fin n), X ⊆ Y →
        ∀ u, (ws X).getD u false = true → (ws Y).getD u false = true := fun X Y hsub =>
      runG_mono P.gates (fun g hg => (hPmono g hg).1) (raw X) (raw Y)
        (by rw [hraw_len, hraw_len]) (hraw_mono X Y hsub)
    have hflip_tap : ∀ X Y : Finset (Fin n), X ⊆ Y → res X = true → res Y = false →
        ∃ j : Fin k, bit X j = false ∧ bit Y j = true := by
      intro X Y hsub hXt hYf
      by_contra hno
      push Not at hno
      have hle : ∀ u, (ws X ++ List.ofFn (fun j => !(bit X j))).getD u false = true →
          (ws Y ++ List.ofFn (fun j => !(bit Y j))).getD u false = true := by
        intro u hu
        by_cases hlt : u < n + P.gates.length
        · rw [getD_append_lt _ _ _ _ (by rw [hws_len]; exact hlt)] at hu
          rw [getD_append_lt _ _ _ _ (by rw [hws_len]; exact hlt)]
          exact hws_mono X Y hsub u hu
        · by_cases hlt2 : u < n + P.gates.length + k
          · have hjlt : u - (n + P.gates.length) < k := by omega
            let j : Fin k := ⟨u - (n + P.gates.length), hjlt⟩
            rw [getD_append_ge _ _ _ _ (by rw [hws_len]; omega), hws_len] at hu ⊢
            rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hu ⊢
            simp only [hjlt, ↓reduceDIte, Option.getD_some] at hu ⊢
            have hbj : bit X j = false := by cases hv : bit X j <;> simp_all [j]
            have hby := hno j hbj
            cases hv : bit Y j <;> simp_all [j]
          · rw [getD_out _ _ _ (by simp [hws_len]; omega)] at hu; simp at hu
      have hYt : res Y = true := eval_mono D hDmono _ _ (by simp [hws_len]) hle hXt
      rw [hYf] at hYt; exact Bool.false_ne_true hYt
    have htap_cause : ∀ (X Y : Finset (Fin n)) (i : Fin n) (j : Fin k),
        (∀ q : Fin n, q ≠ i → (q ∈ X ↔ q ∈ Y)) → bit X j ≠ bit Y j →
        i ∈ M j ∧ tap j < n + P.gates.length ∧ i.val ∈ coneBack n P.gates {tap j} := by
      intro X Y i j hdiff hne
      have hiM : i ∈ M j := by
        by_contra hnotM
        apply hne
        apply hdep j X Y
        rw [hinter]
        intro q
        by_cases hqi : q = i
        · subst hqi; simp [hnotM]
        · rw [hdiff q hqi]
      have htap_lt : tap j < n + P.gates.length := by
        by_contra hge
        have h1 : bit X j = false := getD_out _ _ _ (by rw [hws_len]; omega)
        have h2 : bit Y j = false := getD_out _ _ _ (by rw [hws_len]; omega)
        exact hne (h1.trans h2.symm)
      have hcone : i.val ∈ coneBack n P.gates {tap j} := by
        by_contra hnc
        apply hne
        exact runG_agree_of_coneBack n P.gates {tap j}
          (fun u hu => by rw [Finset.mem_singleton.mp hu]; exact htap_lt)
          (raw X) (raw Y) (hraw_len X) (hraw_len Y)
          (fun u hu => by
            have hult : u < n := coneBack_lt n P.gates {tap j}
              (fun z hz => by rw [Finset.mem_singleton.mp hz]; exact htap_lt) u hu
            have hune : u ≠ i.val := fun he => hnc (he ▸ hu)
            let q : Fin n := ⟨u, hult⟩
            have hqi : q ≠ i := fun he => hune (congrArg Fin.val he)
            apply Bool.eq_iff_iff.mpr
            rw [hraw_get X q, hraw_get Y q]
            exact hdiff q hqi)
          (tap j) (Finset.mem_singleton_self _)
      exact ⟨hiM, htap_lt, hcone⟩
    have hsplit_of_assign : ∀ (U : Finset (Fin n)),
        (∀ i ∈ U, ∃ j : Fin k, i ∈ M j ∧ tap j < n + P.gates.length ∧ i.val ∈ coneBack n P.gates {tap j}) →
        canSplit U := by
      intro U hex
      classical
      let f : Fin n → Option (Fin k) := fun i =>
        if h : i ∈ U then some (Classical.choose (hex i h)) else none
      let A : Fin k → Finset (Fin n) := fun j => U.filter (fun i => f i = some j)
      rw [hcanSplit]
      refine ⟨A, ?_, ?_, ?_, ?_⟩
      · intro j i hi
        have hif := Finset.mem_filter.mp hi
        have hf : f i = some j := hif.2
        dsimp only [f] at hf
        rw [dif_pos hif.1] at hf
        have hj : Classical.choose (hex i hif.1) = j := Option.some.inj hf
        exact hj ▸ (Classical.choose_spec (hex i hif.1)).1
      · ext i
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, A, Finset.mem_filter]
        constructor
        · rintro ⟨_, hiU, _⟩; exact hiU
        · intro hiU
          refine ⟨Classical.choose (hex i hiU), hiU, ?_⟩
          dsimp only [f]; rw [dif_pos hiU]
      · intro j1 j2 hne
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        have h1 := (Finset.mem_filter.mp hi1).2
        have h2 := (Finset.mem_filter.mp hi2).2
        rw [h1] at h2
        exact hne (Option.some.inj h2)
      · calc Finset.univ.sum (fun j => (A j).card - 1)
            ≤ P.gates.length := partition_cost_le n k P.gates (fun g hg => (hPmono g hg).2) tap A
              (fun j1 j2 hne => by
                rw [Finset.disjoint_left]; intro i h1 h2
                have e1 := (Finset.mem_filter.mp h1).2
                have e2 := (Finset.mem_filter.mp h2).2
                rw [e1] at e2; exact hne (Option.some.inj e2))
              (fun j i hi => by
                have hif := Finset.mem_filter.mp hi
                have hf := hif.2
                dsimp only [f] at hf
                rw [dif_pos hif.1] at hf
                have hj := Option.some.inj hf
                exact hj ▸ (Classical.choose_spec (hex i hif.1)).2)
          _ ≤ p := hPsize
    by_contra hall_bad
    push Not at hall_bad
    obtain ⟨X0, hX0⟩ := hall_bad
    by_cases hpos : ∃ X : Finset (Fin n), C.eval (raw X) = true ∧ res X = false
    · let badPos : Finset (Finset (Fin n)) := Finset.univ.filter (fun X => C.eval (raw X) = true ∧ res X = false)
      have hne : badPos.Nonempty := by
        obtain ⟨X, h1, h2⟩ := hpos
        exact ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ X, h1, h2⟩⟩
      obtain ⟨X, hXm, hXmin⟩ := Finset.exists_min_image badPos Finset.card hne
      have hXt : C.eval (raw X) = true := (Finset.mem_filter.mp hXm).2.1
      have hXf : res X = false := (Finset.mem_filter.mp hXm).2.2
      have hcs : canSplit (crit X) := by
        apply hsplit_of_assign (crit X)
        intro i hic
        obtain ⟨hiX, herase⟩ := (hcrit_pos X hXt i).mp hic
        have hres_e : res (X.erase i) = true := by
          cases hv : res (X.erase i) with
          | true => rfl
          | false =>
            have hmem : X.erase i ∈ badPos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, herase, hv⟩
            have hle := hXmin (X.erase i) hmem
            have hlt : (X.erase i).card < X.card := Finset.card_erase_lt_of_mem hiX
            omega
        obtain ⟨j, hbj1, hbj2⟩ := hflip_tap (X.erase i) X (Finset.erase_subset i X) hres_e hXf
        refine ⟨j, htap_cause (X.erase i) X i j (fun q hqi => by simp [Finset.mem_erase, hqi]) (by rw [hbj1, hbj2]; decide)⟩
      have hXQ : X ∈ Q := hQ X hcs
      have heq := hagree X hXQ
      change res X = C.eval (raw X) at heq
      rw [hXt, hXf] at heq; exact Bool.false_ne_true heq
    · push Not at hpos
      have hneg : ∃ X : Finset (Fin n), C.eval (raw X) = false ∧ res X = true := by
        refine ⟨X0, ?_, ?_⟩
        · cases ht : C.eval (raw X0) with
          | false => rfl
          | true =>
            have hne := hpos X0 ht
            cases hr : res X0 with
            | false => exact absurd hr hne
            | true => exact absurd (hr.trans ht.symm) hX0
        · cases hr : res X0 with
          | true => rfl
          | false =>
            cases ht : C.eval (raw X0) with
            | false => exact absurd (hr.trans ht.symm) hX0
            | true => exact absurd hr (hpos X0 ht)
      let badNeg : Finset (Finset (Fin n)) := Finset.univ.filter (fun X => C.eval (raw X) = false ∧ res X = true)
      have hne : badNeg.Nonempty := by
        obtain ⟨X, h1, h2⟩ := hneg
        exact ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ X, h1, h2⟩⟩
      obtain ⟨X, hXm, hXmax⟩ := Finset.exists_max_image badNeg Finset.card hne
      have hXf : C.eval (raw X) = false := (Finset.mem_filter.mp hXm).2.1
      have hXt : res X = true := (Finset.mem_filter.mp hXm).2.2
      have hcs : canSplit (crit X) := by
        apply hsplit_of_assign (crit X)
        intro i hic
        obtain ⟨hiX, hins⟩ := (hcrit_neg X hXf i).mp hic
        have hres_i : res (insert i X) = false := by
          cases hv : res (insert i X) with
          | false => rfl
          | true =>
            have hmem : insert i X ∈ badNeg := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hins, hv⟩
            have hge := hXmax (insert i X) hmem
            have hlt : X.card < (insert i X).card := by rw [Finset.card_insert_of_notMem hiX]; omega
            omega
        obtain ⟨j, hbj1, hbj2⟩ := hflip_tap X (insert i X) (Finset.subset_insert i X) hXt hres_i
        refine ⟨j, htap_cause X (insert i X) i j (fun q hqi => by simp [Finset.mem_insert, hqi]) (by rw [hbj1, hbj2]; decide)⟩
      have hXQ : X ∈ Q := hQ X hcs
      have heq := hagree X hXQ
      change res X = C.eval (raw X) at heq
      rw [hXf, hXt] at heq; exact Bool.false_ne_true heq.symm


lemma raw_specs (n : ℕ) (memB : Finset (Fin n) → Fin n → Bool)
    (hmem : ∀ X i, memB X i = true ↔ i ∈ X) :
    (∀ X, (List.ofFn (fun i : Fin n => memB X i)).length = n) ∧
    (∀ X (i : Fin n), (List.ofFn (fun j : Fin n => memB X j)).getD i.val false = true ↔ i ∈ X) := by
  refine ⟨fun X => List.length_ofFn, fun X i => ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [i.isLt, ↓reduceDIte, Option.getD_some, Fin.eta]
  exact hmem X i

lemma erase_eq_std {n : ℕ} {d : DecidableEq (Fin n)} (X : Finset (Fin n)) (i : Fin n) :
    @Finset.erase (Fin n) d X i = X.erase i := by
  ext q
  simp only [Finset.mem_erase]

lemma insert_eq_std {n : ℕ} {d : DecidableEq (Fin n)} (X : Finset (Fin n)) (i : Fin n) :
    @insert (Fin n) (Finset (Fin n)) (@Finset.instInsert _ d) i X = insert i X := by
  ext q
  simp only [Finset.mem_insert]

lemma biUnion_eq_std {n k : ℕ} {d : DecidableEq (Fin n)} (A : Fin k → Finset (Fin n)) :
    @Finset.biUnion (Fin k) (Fin n) d Finset.univ A = Finset.univ.biUnion A := by
  ext q
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]

lemma inter_eq_iff {n : ℕ} [DecidableEq (Fin n)] (X Y M : Finset (Fin n)) :
    (X ∩ M = Y ∩ M) ↔ ∀ i, (i ∈ X ∧ i ∈ M) ↔ (i ∈ Y ∧ i ∈ M) := by
  simp only [Finset.ext_iff, Finset.mem_inter]

end PEqualNP.Outside.L_meta_77073_aux

theorem PEqualNP.Outside.L_meta_77073 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n k p : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit),
  PEqualNP.MetaComplexity.Monotone2 C →
  let W := Finset (Fin n)
  let raw := fun X : W => List.ofFn (fun i : Fin n => decide (i ∈ X))
  let target := fun X : W => C.eval (raw X)
  ∀ (M : Fin k → W) (Q : Finset W) (s : Nat), C.size+n+k+4 ≤ s →
    let crit := fun X : W =>
      if target X then X.filter (fun i => target (X.erase i) = true)
      else ((Finset.univ : W) \ X).filter (fun i => target (insert i X) = false)
    let canSplit := fun U : W => ∃ A : Fin k → W,
      (∀ j, A j ⊆ M j) ∧ (Finset.univ.biUnion A = U) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (Finset.univ.sum (fun j => (A j).card - 1)) ≤ p
    (∀ (P D : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin k → Nat),
      PEqualNP.MetaComplexity.Monotone2 P → P.size ≤ p →
      PEqualNP.MetaComplexity.Monotone2 D → D.size ≤ s →
      let ws := fun X : W => P.wires (raw X)
      let bit := fun (X : W) (j : Fin k) => (ws X).getD (tap j) false
      (∀ (j : Fin k) (X Y : W), X ∩ M j = Y ∩ M j → bit X j = bit Y j) →
      let result := fun X : W => D.eval (ws X ++ List.ofFn (fun j => !(bit X j)))
      (∀ X ∈ Q, result X = target X) → ∀ X : W, result X = target X) ↔
    ∀ X : W, canSplit (crit X) → X ∈ Q := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro n k p C hC W raw target M Q s hs crit canSplit
  have hraw := PEqualNP.Outside.L_meta_77073_aux.raw_specs n
    (fun X i => decide (i ∈ X)) (fun X i => decide_eq_true_iff)
  have hcrit_pos : ∀ X : Finset (Fin n), C.eval (raw X) = true →
      ∀ i : Fin n, i ∈ crit X ↔ i ∈ X ∧ C.eval (raw (@Finset.erase (Fin n) (instDecidableEqFin n) X i)) = true := by
    intro X hXt i
    dsimp only [crit, target, W]
    simp only [hXt, ↓reduceIte, Finset.mem_filter]
    have heq : X.erase i = @Finset.erase (Fin n) (instDecidableEqFin n) X i := by
      ext q; simp only [Finset.mem_erase]
    rw [heq]
  have hcrit_neg : ∀ X : Finset (Fin n), C.eval (raw X) = false →
      ∀ i : Fin n, i ∈ crit X ↔ i ∉ X ∧ C.eval (raw (@insert (Fin n) (Finset (Fin n)) (@Finset.instInsert _ (instDecidableEqFin n)) i X)) = false := by
    intro X hXf i
    dsimp only [crit, target, W]
    simp only [hXf, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    have heq : insert i X = @insert (Fin n) (Finset (Fin n)) (@Finset.instInsert _ (instDecidableEqFin n)) i X := by
      ext q; simp only [Finset.mem_insert]
    rw [heq]
  have hcanSplit : ∀ U : Finset (Fin n), canSplit U ↔
      ∃ A : Fin k → Finset (Fin n), (∀ j, A j ⊆ M j) ∧
        (@Finset.biUnion (Fin k) (Fin n) (instDecidableEqFin n) Finset.univ A = U) ∧
        (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
        (Finset.univ.sum (fun j => (A j).card - 1)) ≤ p := by
    intro U
    dsimp only [canSplit, W]
    refine exists_congr fun A => and_congr_right fun _ => and_congr_left fun _ => ?_
    have heq : Finset.univ.biUnion A = @Finset.biUnion (Fin k) (Fin n) (instDecidableEqFin n) Finset.univ A := by
      ext q; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    rw [heq]
  exact PEqualNP.Outside.L_meta_77073_aux.main_equiv n k p C hC M Q s hs raw hraw.1 hraw.2
    crit hcrit_pos hcrit_neg canSplit hcanSplit
    (fun j X Y => X ∩ M j = Y ∩ M j)
    (fun j X Y => PEqualNP.Outside.L_meta_77073_aux.inter_eq_iff X Y (M j))
