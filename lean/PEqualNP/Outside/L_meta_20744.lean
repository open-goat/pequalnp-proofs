import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_20744

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def target : Fin 5 → Fin 5 → Bool :=
  fun u v => (26443776 : ℕ).testBit (5 * u.val + v.val)

def gateStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl gateStep x := rfl

lemma foldl_gateStep_length (gs : List Gate) (x : List Bool) :
    (gs.foldl gateStep x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, gateStep, List.length_append, List.length_cons, List.length_nil]
    omega

lemma foldl_gateStep_getD_prefix (gs : List Gate) (x : List Bool) (w : ℕ) (hw : w < x.length) :
    (gs.foldl gateStep x).getD w false = x.getD w false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    have hx : w < (gateStep x g).length := by
      simp only [gateStep, List.length_append, List.length_singleton]
      omega
    rw [List.foldl_cons, ih (gateStep x g) hx]
    simp only [gateStep, List.getD_eq_getElem?_getD, List.getElem?_append_left hw]

lemma foldl_gateStep_getD_ge (gs : List Gate) (x : List Bool) (w : ℕ)
    (hw : x.length + gs.length ≤ w) :
    (gs.foldl gateStep x).getD w false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
  · rfl
  · rw [foldl_gateStep_length]; exact hw

lemma foldl_gateStep_getD_gate (gs : List Gate) (x : List Bool) (hx : x.length = 10)
    (w : ℕ) (hw1 : 10 ≤ w) (hw2 : w - 10 < gs.length) :
    (gs.foldl gateStep x).getD w false =
      gs[w - 10].op.eval (gs[w - 10].inputs.map fun i =>
        if i < w then (gs.foldl gateStep x).getD i false else false) := by
  have hsplit : gs = gs.take (w - 10) ++ gs[w - 10] :: gs.drop (w - 10 + 1) := by
    have h1 := (List.take_append_drop (w - 10) gs).symm
    have h2 : gs.drop (w - 10) = gs[w - 10] :: gs.drop (w - 10 + 1) :=
      List.drop_eq_getElem_cons hw2
    rw [h2] at h1
    exact h1
  set ws := (gs.take (w - 10)).foldl gateStep x with hws
  have hws_len : ws.length = w := by
    rw [hws, foldl_gateStep_length, hx, List.length_take_of_le (by omega)]
    omega
  have hpref : ∀ i, i < w → (gs.foldl gateStep x).getD i false = ws.getD i false := by
    intro i hi
    conv_lhs => rw [hsplit, List.foldl_append]
    rw [foldl_gateStep_getD_prefix _ ws i (by omega)]
  have hval : (gs.foldl gateStep x).getD w false =
      gs[w - 10].op.eval (gs[w - 10].inputs.map fun i => ws.getD i false) := by
    conv_lhs => rw [hsplit, List.foldl_append, List.foldl_cons]
    have hlen2 : w < (gateStep ws gs[w - 10]).length := by
      simp only [gateStep, List.length_append, List.length_singleton, hws_len]
      omega
    rw [foldl_gateStep_getD_prefix _ (gateStep ws gs[w - 10]) w hlen2]
    simp only [gateStep, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (le_of_eq hws_len), hws_len, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
  rw [hval]
  congr 1
  apply List.map_congr_left
  intro i _
  by_cases hi : i < w
  · simp only [hi, ↓reduceIte]
    exact (hpref i hi).symm
  · simp only [hi, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

def children (gs : List Gate) (w : ℕ) : Finset ℕ :=
  if h : 10 ≤ w ∧ w - 10 < gs.length then
    (gs[w - 10].inputs.filter (· < w)).toFinset
  else ∅

lemma mem_children_lt {gs : List Gate} {w i : ℕ} (hi : i ∈ children gs w) : i < w := by
  unfold children at hi
  split_ifs at hi with h
  · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hi
    exact hi.2
  · simp at hi

def reachWires (gs : List Gate) (w : ℕ) : Finset ℕ :=
  if w < 10 then {w}
  else if w - 10 < gs.length then
    insert w ((children gs w).biUnion fun i =>
      if i < w then reachWires gs i else ∅)
  else ∅
termination_by w

def reachInputs (gs : List Gate) (w : ℕ) : Finset ℕ :=
  (reachWires gs w).filter (· < 10)

def reachGates (gs : List Gate) (w : ℕ) : Finset ℕ :=
  (reachWires gs w).filter (10 ≤ ·)

lemma reachWires_lt_ten (gs : List Gate) {w : ℕ} (hw : w < 10) :
    reachWires gs w = {w} := by
  rw [reachWires]
  simp [hw]

lemma reachWires_gate (gs : List Gate) {w : ℕ} (hw1 : 10 ≤ w) (hw2 : w - 10 < gs.length) :
    reachWires gs w = insert w ((children gs w).biUnion fun i => reachWires gs i) := by
  rw [reachWires]
  simp only [show ¬ w < 10 by omega, ↓reduceIte, hw2]
  congr 1
  apply Finset.biUnion_congr rfl
  intro i hi
  simp [mem_children_lt hi]

lemma reachWires_ge (gs : List Gate) {w : ℕ} (hw : 10 + gs.length ≤ w) :
    reachWires gs w = ∅ := by
  rw [reachWires]
  simp [show ¬ w < 10 by omega, show ¬ w - 10 < gs.length by omega]

lemma mem_reachWires_le (gs : List Gate) : ∀ w v, v ∈ reachWires gs w → v ≤ w := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro v hv
    by_cases hw1 : w < 10
    · rw [reachWires_lt_ten gs hw1] at hv
      simp only [Finset.mem_singleton] at hv
      omega
    · by_cases hw2 : w - 10 < gs.length
      · rw [reachWires_gate gs (by omega) hw2, Finset.mem_insert, Finset.mem_biUnion] at hv
        rcases hv with rfl | ⟨i, hi, hvi⟩
        · exact le_rfl
        · have hilt : i < w := mem_children_lt hi
          exact le_trans (ih i hilt v hvi) (le_of_lt hilt)
      · rw [reachWires_ge gs (by omega)] at hv
        simp at hv

lemma mem_reachWires_lt_len (gs : List Gate) : ∀ w v, v ∈ reachWires gs w → v < 10 + gs.length := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro v hv
    by_cases hw1 : w < 10
    · rw [reachWires_lt_ten gs hw1] at hv
      simp only [Finset.mem_singleton] at hv
      omega
    · by_cases hw2 : w - 10 < gs.length
      · rw [reachWires_gate gs (by omega) hw2, Finset.mem_insert, Finset.mem_biUnion] at hv
        rcases hv with rfl | ⟨i, hi, hvi⟩
        · omega
        · exact ih i (mem_children_lt hi) v hvi
      · rw [reachWires_ge gs (by omega)] at hv
        simp at hv

lemma reachWires_subset_of_child (gs : List Gate) {w i : ℕ} (hw1 : 10 ≤ w) (hw2 : w - 10 < gs.length)
    (hi : i ∈ children gs w) : reachWires gs i ⊆ reachWires gs w := by
  intro v hv
  rw [reachWires_gate gs hw1 hw2, Finset.mem_insert, Finset.mem_biUnion]
  exact Or.inr ⟨i, hi, hv⟩

lemma reachInputs_subset_of_child (gs : List Gate) {w i : ℕ} (hw1 : 10 ≤ w)
    (hw2 : w - 10 < gs.length) (hi : i ∈ children gs w) :
    reachInputs gs i ⊆ reachInputs gs w :=
  Finset.filter_subset_filter _ (reachWires_subset_of_child gs hw1 hw2 hi)

lemma reachGates_subset_of_child (gs : List Gate) {w i : ℕ} (hw1 : 10 ≤ w)
    (hw2 : w - 10 < gs.length) (hi : i ∈ children gs w) :
    reachGates gs i ⊆ reachGates gs w :=
  Finset.filter_subset_filter _ (reachWires_subset_of_child gs hw1 hw2 hi)

lemma reachWires_erase_subset (gs : List Gate) :
    ∀ w, (reachWires gs w).erase w ⊆ (reachGates gs w).biUnion (children gs) := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro v hv
    rw [Finset.mem_erase] at hv
    rcases hv with ⟨hne, hv⟩
    by_cases hw1 : w < 10
    · rw [reachWires_lt_ten gs hw1] at hv
      simp only [Finset.mem_singleton] at hv
      exact absurd hv hne
    · by_cases hw2 : w - 10 < gs.length
      · rw [reachWires_gate gs (by omega) hw2, Finset.mem_insert, Finset.mem_biUnion] at hv
        rcases hv with rfl | ⟨i, hi, hvi⟩
        · exact absurd rfl hne
        · rw [Finset.mem_biUnion]
          by_cases hvi_eq : v = i
          · subst hvi_eq
            refine ⟨w, ?_, hi⟩
            rw [reachGates, Finset.mem_filter]
            refine ⟨?_, by omega⟩
            rw [reachWires_gate gs (by omega) hw2]
            exact Finset.mem_insert_self w _
          · have hmem : v ∈ (reachWires gs i).erase i := Finset.mem_erase.mpr ⟨hvi_eq, hvi⟩
            have hbi := ih i (mem_children_lt hi) hmem
            rw [Finset.mem_biUnion] at hbi
            rcases hbi with ⟨g, hg, hvg⟩
            exact ⟨g, reachGates_subset_of_child gs (by omega) hw2 hi hg, hvg⟩
      · rw [reachWires_ge gs (by omega)] at hv
        simp at hv

lemma reachGates_card_le (gs : List Gate) (w : ℕ) : (reachGates gs w).card ≤ gs.length := by
  have hsub : reachGates gs w ⊆ Finset.Ico 10 (10 + gs.length) := by
    intro g hg
    rw [reachGates, Finset.mem_filter] at hg
    rw [Finset.mem_Ico]
    exact ⟨hg.2, mem_reachWires_lt_len gs w g hg.1⟩
  have hc := Finset.card_le_card hsub
  simp only [Nat.card_Ico, Nat.add_sub_cancel_left] at hc
  exact hc

lemma eval_mono (gs : List Gate) (hm : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (x y : List Bool) (hx : x.length = 10) (hy : y.length = 10) :
    ∀ w, (∀ i ∈ reachInputs gs w, x.getD i false = true → y.getD i false = true) →
      (gs.foldl gateStep x).getD w false = true →
      (gs.foldl gateStep y).getD w false = true := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hxy htrue
    by_cases hw1 : w < 10
    · rw [foldl_gateStep_getD_prefix gs x w (by omega)] at htrue
      rw [foldl_gateStep_getD_prefix gs y w (by omega)]
      apply hxy w
      rw [reachInputs, Finset.mem_filter, reachWires_lt_ten gs hw1]
      exact ⟨Finset.mem_singleton_self w, hw1⟩
      exact htrue
    · by_cases hw2 : w - 10 < gs.length
      · rw [foldl_gateStep_getD_gate gs x hx w (by omega) hw2] at htrue
        rw [foldl_gateStep_getD_gate gs y hy w (by omega) hw2]
        have hgm := hm gs[w - 10] (List.getElem_mem hw2)
        have hstep_i : ∀ i ∈ gs[w - 10].inputs,
            (if i < w then (gs.foldl gateStep x).getD i false else false) = true →
            (if i < w then (gs.foldl gateStep y).getD i false else false) = true := by
          intro i hi hxi
          by_cases hilt : i < w
          · simp only [hilt, ↓reduceIte] at hxi ⊢
            have hich : i ∈ children gs w := by
              simp [children, show 10 ≤ w by omega, hw2, hi, hilt]
            exact ih i hilt (fun k hk => hxy k (reachInputs_subset_of_child gs (by omega) hw2 hich hk)) hxi
          · simp only [hilt, ↓reduceIte] at hxi
            simp at hxi
        have hop_or : gs[w - 10].op = GateOp.and ∨ gs[w - 10].op = GateOp.or := by
          simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hgm.1
        rcases hop_or with hop | hop
        · rw [hop] at htrue ⊢
          simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq, forall_exists_index,
            and_imp, forall_apply_eq_imp_iff₂] at htrue ⊢
          intro i hi
          exact hstep_i i hi (htrue i hi)
        · rw [hop] at htrue ⊢
          simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at htrue ⊢
          rcases htrue with ⟨_, ⟨i, hi, rfl⟩, hxi⟩
          exact ⟨_, ⟨i, hi, rfl⟩, hstep_i i hi hxi⟩
      · rw [foldl_gateStep_getD_ge gs x w (by omega)] at htrue
        simp at htrue

lemma oneEach_length (u v : Fin 5) : (oneEach u v).length = 10 := by
  simp [oneEach]

lemma oneEach_getD_true_iff (u v : Fin 5) (i : ℕ) :
    (oneEach u v).getD i false = true ↔ i = u.val ∨ i = 5 + v.val := by
  by_cases hi : i < 10
  · fin_cases u <;> fin_cases v <;> interval_cases i <;> decide
  · have hnone : (oneEach u v).getD i false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
      · rfl
      · rw [oneEach_length]; omega
    rw [hnone]
    constructor
    · intro h; simp at h
    · intro h; omega

lemma mem_reachInputs_of_pair (C : Circuit) (hm : Monotone2 C) (hrep : Represents target C)
    (u1 v1 u2 v2 : Fin 5) (k : ℕ)
    (ht1 : target u1 v1 = true) (ht2 : target u2 v2 = false)
    (hdiff : ∀ i, i ≠ k → (oneEach u1 v1).getD i false = true → (oneEach u2 v2).getD i false = true) :
    k ∈ reachInputs C.gates C.output := by
  by_contra hk
  have h1 : (C.gates.foldl gateStep (oneEach u1 v1)).getD C.output false = true := by
    have := hrep u1 v1
    rw [Circuit.eval, wires_eq_foldl] at this
    rw [this, ht1]
  have h2 : (C.gates.foldl gateStep (oneEach u2 v2)).getD C.output false = true :=
    eval_mono C.gates hm (oneEach u1 v1) (oneEach u2 v2) (oneEach_length u1 v1)
      (oneEach_length u2 v2) C.output (fun i hi => hdiff i (fun heq => hk (heq ▸ hi))) h1
  have h3 := hrep u2 v2
  rw [Circuit.eval, wires_eq_foldl] at h3
  rw [h2, ht2] at h3
  simp at h3

lemma essential_subset (C : Circuit) (hm : Monotone2 C) (hrep : Represents target C) :
    ({3, 4, 5, 6, 7, 8, 9} : Finset ℕ) ⊆ reachInputs C.gates C.output := by
  have h3 : 3 ∈ reachInputs C.gates C.output :=
    mem_reachInputs_of_pair C hm hrep 3 1 0 1 3 (by decide) (by decide) (by
      intro i hne hi
      rw [oneEach_getD_true_iff] at hi ⊢
      omega)
  have h4 : 4 ∈ reachInputs C.gates C.output :=
    mem_reachInputs_of_pair C hm hrep 4 0 0 0 4 (by decide) (by decide) (by
      intro i hne hi
      rw [oneEach_getD_true_iff] at hi ⊢
      omega)
  have h5 : 5 ∈ reachInputs C.gates C.output :=
    mem_reachInputs_of_pair C hm hrep 3 0 3 3 5 (by decide) (by decide) (by
      intro i hne hi
      rw [oneEach_getD_true_iff] at hi ⊢
      omega)
  have h6 : 6 ∈ reachInputs C.gates C.output :=
    mem_reachInputs_of_pair C hm hrep 3 1 3 3 6 (by decide) (by decide) (by
      intro i hne hi
      rw [oneEach_getD_true_iff] at hi ⊢
      omega)
  have h7 : 7 ∈ reachInputs C.gates C.output :=
    mem_reachInputs_of_pair C hm hrep 3 2 3 3 7 (by decide) (by decide) (by
      intro i hne hi
      rw [oneEach_getD_true_iff] at hi ⊢
      omega)
  have h8 : 8 ∈ reachInputs C.gates C.output :=
    mem_reachInputs_of_pair C hm hrep 4 3 4 1 8 (by decide) (by decide) (by
      intro i hne hi
      rw [oneEach_getD_true_iff] at hi ⊢
      omega)
  have h9 : 9 ∈ reachInputs C.gates C.output :=
    mem_reachInputs_of_pair C hm hrep 4 4 4 1 9 (by decide) (by decide) (by
      intro i hne hi
      rw [oneEach_getD_true_iff] at hi ⊢
      omega)
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

lemma children_card_le_two (gs : List Gate)
    (hm : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (w : ℕ) : (children gs w).card ≤ 2 := by
  unfold children
  split_ifs with h
  · calc ((gs[w - 10].inputs.filter (· < w)).toFinset).card
        ≤ (gs[w - 10].inputs.filter (· < w)).length := List.toFinset_card_le _
      _ ≤ gs[w - 10].inputs.length := List.length_filter_le _ _
      _ ≤ 2 := (hm gs[w - 10] (List.getElem_mem h.2)).2
  · simp

lemma pairwiseDisjoint_of_card_biUnion_eq_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → Finset β)
    (heq : (s.biUnion f).card = ∑ a ∈ s, (f a).card) :
    ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (f a) (f b) := by
  intro a ha b hb hne
  rw [Finset.disjoint_left]
  intro x hxa hxb
  have hsub : f b ⊆ (s.erase a).biUnion f := by
    intro y hy
    exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_erase.mpr ⟨hne.symm, hb⟩, hy⟩
  have hmem : x ∈ (s.erase a).biUnion f := hsub hxb
  have huni : s.biUnion f = f a ∪ (s.erase a).biUnion f := by
    rw [← Finset.biUnion_insert, Finset.insert_erase ha]
  have hlt : (f a ∪ (s.erase a).biUnion f).card < (f a).card + ((s.erase a).biUnion f).card := by
    have h1 := Finset.card_union_add_card_inter (f a) ((s.erase a).biUnion f)
    have hpos : 0 < (f a ∩ (s.erase a).biUnion f).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxa, hmem⟩⟩
    omega
  have hle : ((s.erase a).biUnion f).card ≤ ∑ c ∈ s.erase a, (f c).card :=
    Finset.card_biUnion_le
  have hsum : (f a).card + ∑ c ∈ s.erase a, (f c).card = ∑ c ∈ s, (f c).card :=
    Finset.add_sum_erase s (fun c => (f c).card) ha
  rw [huni] at heq
  omega

lemma gate_inputs_pair_of_children_card_two (gs : List Gate)
    (hm : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (w : ℕ) (hc : (children gs w).card = 2) :
    ∃ (_ : 10 ≤ w) (hw2 : w - 10 < gs.length) (a b : ℕ),
      gs[w - 10].inputs = [a, b] ∧ a < w ∧ b < w ∧ a ≠ b ∧ children gs w = {a, b} := by
  have hcond : 10 ≤ w ∧ w - 10 < gs.length := by
    by_contra h
    unfold children at hc
    simp only [h, ↓reduceDIte, Finset.card_empty] at hc
    omega
  refine ⟨hcond.1, hcond.2, ?_⟩
  have hlen_le : gs[w - 10].inputs.length ≤ 2 := (hm gs[w - 10] (List.getElem_mem hcond.2)).2
  have hcard : ((gs[w - 10].inputs.filter (· < w)).toFinset).card = 2 := by
    simpa [children, hcond] using hc
  have hflen : (gs[w - 10].inputs.filter (· < w)).length = 2 := by
    have h1 := List.toFinset_card_le (gs[w - 10].inputs.filter (· < w))
    have h2 := List.length_filter_le (fun x => decide (x < w)) gs[w - 10].inputs
    omega
  have hlen : gs[w - 10].inputs.length = 2 := by
    have h2 := List.length_filter_le (fun x => decide (x < w)) gs[w - 10].inputs
    omega
  cases hlist : gs[w - 10].inputs with
  | nil => simp [hlist] at hlen
  | cons a rest =>
    cases rest with
    | nil => simp [hlist] at hlen
    | cons b rest2 =>
      cases rest2 with
      | cons c rest3 => simp [hlist] at hlen
      | nil =>
        rw [hlist] at hflen hcard
        have ha : a < w := by
          by_contra hna
          have : ([b].filter (· < w)).length = 2 := by simpa [hna] using hflen
          have hle1 : ([b].filter (· < w)).length ≤ 1 := by
            simpa using List.length_filter_le (fun x => decide (x < w)) [b]
          omega
        have hb : b < w := by
          by_contra hnb
          have : ([a, b].filter (· < w)).length = 1 := by simp [ha, hnb]
          omega
        have hch_eq : children gs w = {a, b} := by
          unfold children
          simp [hcond, hlist, ha, hb]
        have hne : a ≠ b := by
          intro hab
          subst hab
          rw [hch_eq] at hc
          simp at hc
        exact ⟨a, b, rfl, ha, hb, hne, hch_eq⟩

lemma reachWires_subset_of_mem (gs : List Gate) :
    ∀ out w, w ∈ reachWires gs out → reachWires gs w ⊆ reachWires gs out := by
  intro out
  induction out using Nat.strongRecOn with
  | ind o ih =>
    intro w hw
    by_cases ho1 : o < 10
    · rw [reachWires_lt_ten gs ho1] at hw
      simp only [Finset.mem_singleton] at hw
      subst hw
      exact Finset.Subset.rfl
    · by_cases ho2 : o - 10 < gs.length
      · rw [reachWires_gate gs (by omega) ho2, Finset.mem_insert, Finset.mem_biUnion] at hw
        rcases hw with rfl | ⟨j, hj, hwj⟩
        · exact Finset.Subset.rfl
        · exact Finset.Subset.trans (ih j (mem_children_lt hj) w hwj)
            (reachWires_subset_of_child gs (by omega) ho2 hj)
      · rw [reachWires_ge gs (by omega)] at hw
        simp at hw

lemma reachInputs_nonempty_of_all_two (gs : List Gate) (out : ℕ)
    (hcard : ∀ g ∈ reachGates gs out, (children gs g).card = 2) :
    ∀ w ∈ reachWires gs out, (reachInputs gs w).Nonempty := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw
    by_cases hw1 : w < 10
    · refine ⟨w, ?_⟩
      rw [reachInputs, Finset.mem_filter, reachWires_lt_ten gs hw1]
      exact ⟨Finset.mem_singleton_self w, hw1⟩
    · have hw2 : w - 10 < gs.length := by
        have := mem_reachWires_lt_len gs out w hw
        omega
      have hwg : w ∈ reachGates gs out := by
        rw [reachGates, Finset.mem_filter]
        exact ⟨hw, by omega⟩
      have hc2 : (children gs w).card = 2 := hcard w hwg
      have hne : (children gs w).Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨i, hi⟩
      have hilt : i < w := mem_children_lt hi
      have hi_mem : i ∈ reachWires gs out := by
        exact reachWires_subset_of_mem gs out w hw (reachWires_subset_of_child gs (by omega) hw2 hi (by
          by_cases hi1 : i < 10
          · rw [reachWires_lt_ten gs hi1]; exact Finset.mem_singleton_self i
          · rw [reachWires_gate gs (by omega) (by omega)]; exact Finset.mem_insert_self i _))
      rcases ih i hilt hi_mem with ⟨k, hk⟩
      exact ⟨k, reachInputs_subset_of_child gs (by omega) hw2 hi hk⟩

lemma eval_allFalse (gs : List Gate) (out : ℕ)
    (hm : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hcard : ∀ g ∈ reachGates gs out, (children gs g).card = 2) :
    ∀ w ∈ reachWires gs out,
      (gs.foldl gateStep (List.replicate 10 false)).getD w false = false := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw
    by_cases hw1 : w < 10
    · rw [foldl_gateStep_getD_prefix gs (List.replicate 10 false) w (by simp; omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      simp [hw1]
    · have hwg : w ∈ reachGates gs out := Finset.mem_filter.mpr ⟨hw, by omega⟩
      rcases gate_inputs_pair_of_children_card_two gs hm w (hcard w hwg) with
        ⟨hw1', hw2', a, b, hlist, ha, hb, _, hch⟩
      rw [foldl_gateStep_getD_gate gs (List.replicate 10 false) (by simp) w hw1' hw2', hlist]
      have ha_in : a ∈ reachWires gs out := by
        have hsub := reachWires_subset_of_mem gs out w hw
        have hach : a ∈ children gs w := by rw [hch]; simp
        apply hsub
        apply reachWires_subset_of_child gs hw1' hw2' hach
        by_cases ha1 : a < 10
        · rw [reachWires_lt_ten gs ha1]; exact Finset.mem_singleton_self a
        · rw [reachWires_gate gs (by omega) (by omega)]; exact Finset.mem_insert_self a _
      have hb_in : b ∈ reachWires gs out := by
        have hsub := reachWires_subset_of_mem gs out w hw
        have hbch : b ∈ children gs w := by rw [hch]; simp
        apply hsub
        apply reachWires_subset_of_child gs hw1' hw2' hbch
        by_cases hb1 : b < 10
        · rw [reachWires_lt_ten gs hb1]; exact Finset.mem_singleton_self b
        · rw [reachWires_gate gs (by omega) (by omega)]; exact Finset.mem_insert_self b _
      have hfa := ih a ha ha_in
      have hfb := ih b hb hb_in
      simp only [List.map_cons, List.map_nil, ha, hb, ↓reduceIte, hfa, hfb]
      have hop_or : gs[w - 10].op = GateOp.and ∨ gs[w - 10].op = GateOp.or := by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
          (hm gs[w - 10] (List.getElem_mem hw2')).1
      rcases hop_or with hop | hop <;> simp [hop, GateOp.eval]

lemma exists_true_input_of_eval_true (gs : List Gate) (out : ℕ)
    (hm : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hcard : ∀ g ∈ reachGates gs out, (children gs g).card = 2)
    (x : List Bool) (hx : x.length = 10)
    (w : ℕ) (hw : w ∈ reachWires gs out)
    (htrue : (gs.foldl gateStep x).getD w false = true) :
    ∃ i ∈ reachInputs gs w, x.getD i false = true := by
  by_contra hnone
  have hfalse : (gs.foldl gateStep (List.replicate 10 false)).getD w false = true := by
    apply eval_mono gs hm x (List.replicate 10 false) hx (by simp) w
    · intro i hi hxi
      exact absurd ⟨i, hi, hxi⟩ hnone
    · exact htrue
  have hall := eval_allFalse gs out hm hcard w hw
  rw [hall] at hfalse
  simp at hfalse

lemma main_refute : ¬ RepSizeAtMost target 6 := by
  rintro ⟨C, hm, hsz, hrep⟩
  have hess : ({3, 4, 5, 6, 7, 8, 9} : Finset ℕ) ⊆ reachInputs C.gates C.output :=
    essential_subset C hm hrep
  have hI_ge : 7 ≤ (reachInputs C.gates C.output).card := by
    have := Finset.card_le_card hess
    simpa using this
  have hG_le : (reachGates C.gates C.output).card ≤ 6 := by
    have h1 := reachGates_card_le C.gates C.output
    have h2 : C.gates.length ≤ 6 := hsz
    omega
  have hout_in : C.output ∈ reachWires C.gates C.output := by
    by_cases h1 : C.output < 10
    · rw [reachWires_lt_ten C.gates h1]; exact Finset.mem_singleton_self _
    · by_cases h2 : C.output - 10 < C.gates.length
      · rw [reachWires_gate C.gates (by omega) h2]; exact Finset.mem_insert_self _ _
      · have hemp : reachInputs C.gates C.output = ∅ := by
          rw [reachInputs, reachWires_ge C.gates (by omega)]; rfl
        rw [hemp] at hI_ge
        simp at hI_ge
  have hV_card : (reachWires C.gates C.output).card =
      (reachInputs C.gates C.output).card + (reachGates C.gates C.output).card := by
    have hdj : Disjoint (reachInputs C.gates C.output) (reachGates C.gates C.output) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [reachInputs, reachGates, Finset.mem_filter] at hx1 hx2
      omega
    rw [← Finset.card_union_of_disjoint hdj]
    congr 1
    ext x
    simp only [reachInputs, reachGates, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      by_cases hlt : x < 10
      · exact Or.inl ⟨hx, hlt⟩
      · exact Or.inr ⟨hx, by omega⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have herase_card : ((reachWires C.gates C.output).erase C.output).card =
      (reachInputs C.gates C.output).card + (reachGates C.gates C.output).card - 1 := by
    rw [Finset.card_erase_of_mem hout_in, hV_card]
  have hbi_ge : (reachInputs C.gates C.output).card + (reachGates C.gates C.output).card - 1 ≤
      ((reachGates C.gates C.output).biUnion (children C.gates)).card := by
    rw [← herase_card]
    exact Finset.card_le_card (reachWires_erase_subset C.gates C.output)
  have hbi_le_sum : ((reachGates C.gates C.output).biUnion (children C.gates)).card ≤
      ∑ g ∈ reachGates C.gates C.output, (children C.gates g).card :=
    Finset.card_biUnion_le
  have hsum_le : ∑ g ∈ reachGates C.gates C.output, (children C.gates g).card ≤
      2 * (reachGates C.gates C.output).card := by
    calc ∑ g ∈ reachGates C.gates C.output, (children C.gates g).card
        ≤ ∑ _g ∈ reachGates C.gates C.output, 2 :=
          Finset.sum_le_sum (fun g _ => children_card_le_two C.gates hm g)
      _ = 2 * (reachGates C.gates C.output).card := by
          simp [Nat.mul_comm]
  have hI_eq_7 : (reachInputs C.gates C.output).card = 7 := by omega
  have hG_eq_6 : (reachGates C.gates C.output).card = 6 := by omega
  have hbi_eq_sum : ((reachGates C.gates C.output).biUnion (children C.gates)).card =
      ∑ g ∈ reachGates C.gates C.output, (children C.gates g).card := by omega
  have hsum_eq : ∑ g ∈ reachGates C.gates C.output, (children C.gates g).card =
      ∑ _g ∈ reachGates C.gates C.output, 2 := by
    have : ∑ _g ∈ reachGates C.gates C.output, 2 = 2 * (reachGates C.gates C.output).card := by
      simp [Nat.mul_comm]
    omega
  have hch_two : ∀ g ∈ reachGates C.gates C.output, (children C.gates g).card = 2 := by
    intro g hg
    by_contra hne
    have hlt : (children C.gates g).card < 2 :=
      lt_of_le_of_ne (children_card_le_two C.gates hm g) hne
    have hslt : ∑ x ∈ reachGates C.gates C.output, (children C.gates x).card <
        ∑ _x ∈ reachGates C.gates C.output, 2 :=
      Finset.sum_lt_sum (fun x _ => children_card_le_two C.gates hm x) ⟨g, hg, hlt⟩
    omega
  have hdisj_ch : ∀ g1 ∈ reachGates C.gates C.output, ∀ g2 ∈ reachGates C.gates C.output,
      g1 ≠ g2 → Disjoint (children C.gates g1) (children C.gates g2) :=
    pairwiseDisjoint_of_card_biUnion_eq_sum (reachGates C.gates C.output) (children C.gates) hbi_eq_sum
  have hI_eq : reachInputs C.gates C.output = {3, 4, 5, 6, 7, 8, 9} :=
    (Finset.eq_of_subset_of_card_le hess (by simp [hI_eq_7])).symm
  have hout_ge : 10 ≤ C.output := by
    by_contra hlt
    have hlt' : C.output < 10 := by omega
    have : reachInputs C.gates C.output = {C.output} := by
      rw [reachInputs, reachWires_lt_ten C.gates hlt']
      simp [hlt']
    rw [this] at hI_eq_7
    simp at hI_eq_7
  have hout_g : C.output ∈ reachGates C.gates C.output :=
    Finset.mem_filter.mpr ⟨hout_in, hout_ge⟩
  rcases gate_inputs_pair_of_children_card_two C.gates hm C.output (hch_two C.output hout_g) with
    ⟨hout1, hout2, a, b, hlist, ha_lt, hb_lt, hab_ne, hch_out⟩
  have ha_ch : a ∈ children C.gates C.output := by rw [hch_out]; simp
  have hb_ch : b ∈ children C.gates C.output := by rw [hch_out]; simp
  have ha_in : a ∈ reachWires C.gates C.output := by
    apply reachWires_subset_of_child C.gates hout1 hout2 ha_ch
    by_cases ha1 : a < 10
    · rw [reachWires_lt_ten C.gates ha1]; exact Finset.mem_singleton_self a
    · rw [reachWires_gate C.gates (by omega) (by omega)]; exact Finset.mem_insert_self a _
  have hb_in : b ∈ reachWires C.gates C.output := by
    apply reachWires_subset_of_child C.gates hout1 hout2 hb_ch
    by_cases hb1 : b < 10
    · rw [reachWires_lt_ten C.gates hb1]; exact Finset.mem_singleton_self b
    · rw [reachWires_gate C.gates (by omega) (by omega)]; exact Finset.mem_insert_self b _
  have hdisj_wires : Disjoint (reachWires C.gates a) (reachWires C.gates b) := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hnon : (reachWires C.gates a ∩ reachWires C.gates b).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr hne
    set v := (reachWires C.gates a ∩ reachWires C.gates b).max' hnon with hv_def
    have hv_mem : v ∈ reachWires C.gates a ∩ reachWires C.gates b := Finset.max'_mem _ hnon
    have hva : v ∈ reachWires C.gates a := (Finset.mem_inter.mp hv_mem).1
    have hvb : v ∈ reachWires C.gates b := (Finset.mem_inter.mp hv_mem).2
    have hpar_a : ∃ g1 ∈ reachGates C.gates C.output, v ∈ children C.gates g1 ∧
        (g1 = C.output ∧ v = a ∨ g1 ∈ reachGates C.gates a) := by
      by_cases hva_eq : v = a
      · exact ⟨C.output, hout_g, hva_eq ▸ ha_ch, Or.inl ⟨rfl, hva_eq⟩⟩
      · have hmem := reachWires_erase_subset C.gates a (Finset.mem_erase.mpr ⟨hva_eq, hva⟩)
        rw [Finset.mem_biUnion] at hmem
        rcases hmem with ⟨g1, hg1, hv1⟩
        exact ⟨g1, reachGates_subset_of_child C.gates hout1 hout2 ha_ch hg1, hv1, Or.inr hg1⟩
    have hpar_b : ∃ g2 ∈ reachGates C.gates C.output, v ∈ children C.gates g2 ∧
        (g2 = C.output ∧ v = b ∨ g2 ∈ reachGates C.gates b) := by
      by_cases hvb_eq : v = b
      · exact ⟨C.output, hout_g, hvb_eq ▸ hb_ch, Or.inl ⟨rfl, hvb_eq⟩⟩
      · have hmem := reachWires_erase_subset C.gates b (Finset.mem_erase.mpr ⟨hvb_eq, hvb⟩)
        rw [Finset.mem_biUnion] at hmem
        rcases hmem with ⟨g2, hg2, hv2⟩
        exact ⟨g2, reachGates_subset_of_child C.gates hout1 hout2 hb_ch hg2, hv2, Or.inr hg2⟩
    rcases hpar_a with ⟨g1, hg1_out, hvg1, hg1_case⟩
    rcases hpar_b with ⟨g2, hg2_out, hvg2, hg2_case⟩
    have hg_eq : g1 = g2 := by
      by_contra hne_g
      exact Finset.disjoint_left.mp (hdisj_ch g1 hg1_out g2 hg2_out hne_g) hvg1 hvg2
    subst hg_eq
    rcases hg1_case with ⟨hgo1, hva_eq⟩ | hg1_a
    · rcases hg2_case with ⟨_, hvb_eq⟩ | hg1_b
      · exact hab_ne (hva_eq.symm.trans hvb_eq)
      · have hle_b : g1 ≤ b := mem_reachWires_le C.gates b g1 (Finset.mem_filter.mp hg1_b).1
        omega
    · rcases hg2_case with ⟨hgo2, _⟩ | hg1_b
      · have hle_a : g1 ≤ a := mem_reachWires_le C.gates a g1 (Finset.mem_filter.mp hg1_a).1
        omega
      · have hlt_g : v < g1 := mem_children_lt hvg1
        have hg_inter : g1 ∈ reachWires C.gates a ∩ reachWires C.gates b :=
          Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hg1_a).1, (Finset.mem_filter.mp hg1_b).1⟩
        have hg_le : g1 ≤ v := Finset.le_max' _ g1 hg_inter
        omega
  set S1 := reachInputs C.gates a with hS1
  set S2 := reachInputs C.gates b with hS2
  have hdisj_S : Disjoint S1 S2 :=
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_wires
  have hunion_S : S1 ∪ S2 = {3, 4, 5, 6, 7, 8, 9} := by
    rw [← hI_eq]
    ext i
    simp only [hS1, hS2, Finset.mem_union, reachInputs, Finset.mem_filter]
    constructor
    · rintro (⟨hi, hlt⟩ | ⟨hi, hlt⟩)
      · exact ⟨reachWires_subset_of_child C.gates hout1 hout2 ha_ch hi, hlt⟩
      · exact ⟨reachWires_subset_of_child C.gates hout1 hout2 hb_ch hi, hlt⟩
    · rintro ⟨hi, hlt⟩
      rw [reachWires_gate C.gates hout1 hout2, hch_out, Finset.mem_insert, Finset.mem_biUnion] at hi
      rcases hi with rfl | ⟨j, hj, hij⟩
      · omega
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact Or.inl ⟨hij, hlt⟩
        · exact Or.inr ⟨hij, hlt⟩
  have hS1_non : S1.Nonempty := reachInputs_nonempty_of_all_two C.gates C.output hch_two a ha_in
  have hS2_non : S2.Nonempty := reachInputs_nonempty_of_all_two C.gates C.output hch_two b hb_in
  have hroot_eval : ∀ u v : Fin 5,
      target u v = C.gates[C.output - 10].op.eval
        [(C.gates.foldl gateStep (oneEach u v)).getD a false,
         (C.gates.foldl gateStep (oneEach u v)).getD b false] := by
    intro u v
    have hr := (hrep u v).symm
    rw [Circuit.eval, wires_eq_foldl,
      foldl_gateStep_getD_gate C.gates (oneEach u v) (oneEach_length u v) C.output hout1 hout2,
      hlist] at hr
    simpa only [List.map_cons, List.map_nil, ha_lt, hb_lt, ↓reduceIte] using hr
  have hroot_op : C.gates[C.output - 10].op = GateOp.and ∨ C.gates[C.output - 10].op = GateOp.or := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
      (hm C.gates[C.output - 10] (List.getElem_mem hout2)).1
  rcases hroot_op with hop | hop
  · have hand_eval : ∀ u v : Fin 5,
        target u v = ((C.gates.foldl gateStep (oneEach u v)).getD a false &&
          (C.gates.foldl gateStep (oneEach u v)).getD b false) := by
      intro u v
      have := hroot_eval u v
      rw [hop] at this
      simpa [GateOp.eval] using this
    have hedge : ∀ u v : Fin 5, target u v = true →
        (u.val ∈ S1 ∨ 5 + v.val ∈ S1) ∧ (u.val ∈ S2 ∨ 5 + v.val ∈ S2) := by
      intro u v huv
      have h := hand_eval u v
      rw [huv, eq_comm, Bool.and_eq_true] at h
      rcases exists_true_input_of_eval_true C.gates C.output hm hch_two (oneEach u v)
        (oneEach_length u v) a ha_in h.1 with ⟨i1, hi1, hxi1⟩
      rcases exists_true_input_of_eval_true C.gates C.output hm hch_two (oneEach u v)
        (oneEach_length u v) b hb_in h.2 with ⟨i2, hi2, hxi2⟩
      rw [oneEach_getD_true_iff] at hxi1 hxi2
      constructor
      · rcases hxi1 with rfl | rfl <;> [exact Or.inl hi1; exact Or.inr hi1]
      · rcases hxi2 with rfl | rfl <;> [exact Or.inl hi2; exact Or.inr hi2]
    have h3_mem : 3 ∈ S1 ∪ S2 := by rw [hunion_S]; simp
    have hcase : ∀ (wa wb : ℕ) (SA SB : Finset ℕ),
        SA = reachInputs C.gates wa → SB = reachInputs C.gates wb →
        Disjoint SA SB →
        (∀ u v : Fin 5, target u v =
          ((C.gates.foldl gateStep (oneEach u v)).getD wa false &&
           (C.gates.foldl gateStep (oneEach u v)).getD wb false)) →
        (∀ u v : Fin 5, target u v = true →
          (u.val ∈ SA ∨ 5 + v.val ∈ SA) ∧ (u.val ∈ SB ∨ 5 + v.val ∈ SB)) →
        3 ∈ SA → False := by
      intro wa wb SA SB hSA hSB hdj hev hed h3A
      have h3nB : 3 ∉ SB := Finset.disjoint_left.mp hdj h3A
      have h5B : 5 ∈ SB := by
        have := (hed 3 0 (by decide)).2
        simpa [h3nB] using this
      have h5nA : 5 ∉ SA := Finset.disjoint_right.mp hdj h5B
      have h4A : 4 ∈ SA := by
        have := (hed 4 0 (by decide)).1
        simpa [h5nA] using this
      have h4nB : 4 ∉ SB := Finset.disjoint_left.mp hdj h4A
      have h8B : 8 ∈ SB := by
        have := (hed 4 3 (by decide)).2
        simpa [h4nB] using this
      have h30 : (C.gates.foldl gateStep (oneEach (3 : Fin 5) (0 : Fin 5))).getD wa false = true := by
        have h := hev 3 0
        have ht : target 3 0 = true := by decide
        rw [ht, eq_comm, Bool.and_eq_true] at h
        exact h.1
      have h43 : (C.gates.foldl gateStep (oneEach (4 : Fin 5) (3 : Fin 5))).getD wb false = true := by
        have h := hev 4 3
        have ht : target 4 3 = true := by decide
        rw [ht, eq_comm, Bool.and_eq_true] at h
        exact h.2
      have h33a : (C.gates.foldl gateStep (oneEach (3 : Fin 5) (3 : Fin 5))).getD wa false = true := by
        apply eval_mono C.gates hm (oneEach (3 : Fin 5) (0 : Fin 5)) (oneEach (3 : Fin 5) (3 : Fin 5))
          (oneEach_length 3 0) (oneEach_length 3 3) wa _ h30
        intro i hi hxi
        rw [← hSA] at hi
        rw [oneEach_getD_true_iff] at hxi ⊢
        rcases hxi with rfl | rfl
        · exact Or.inl rfl
        · exact absurd hi h5nA
      have h33b : (C.gates.foldl gateStep (oneEach (3 : Fin 5) (3 : Fin 5))).getD wb false = true := by
        apply eval_mono C.gates hm (oneEach (4 : Fin 5) (3 : Fin 5)) (oneEach (3 : Fin 5) (3 : Fin 5))
          (oneEach_length 4 3) (oneEach_length 3 3) wb _ h43
        intro i hi hxi
        rw [← hSB] at hi
        rw [oneEach_getD_true_iff] at hxi ⊢
        rcases hxi with rfl | rfl
        · exact absurd hi h4nB
        · exact Or.inr rfl
      have h33 := hev 3 3
      have ht33 : target 3 3 = false := by decide
      rw [ht33, h33a, h33b] at h33
      simp at h33
    rcases Finset.mem_union.mp h3_mem with h31 | h32
    · exact hcase a b S1 S2 hS1 hS2 hdisj_S hand_eval hedge h31
    · exact hcase b a S2 S1 hS2 hS1 hdisj_S.symm
        (fun u v => by rw [hand_eval u v, Bool.and_comm])
        (fun u v huv => (hedge u v huv).symm) h32
  · have hor_eval : ∀ u v : Fin 5,
        target u v = ((C.gates.foldl gateStep (oneEach u v)).getD a false ||
          (C.gates.foldl gateStep (oneEach u v)).getD b false) := by
      intro u v
      have := hroot_eval u v
      rw [hop] at this
      simpa [GateOp.eval] using this
    have hzero_row : ∀ v : Fin 5,
        (C.gates.foldl gateStep (oneEach (0 : Fin 5) v)).getD a false = false ∧
        (C.gates.foldl gateStep (oneEach (0 : Fin 5) v)).getD b false = false := by
      intro v
      have h := hor_eval 0 v
      have ht : target 0 v = false := by fin_cases v <;> decide
      rw [ht, eq_comm, Bool.or_eq_false_iff] at h
      exact h
    have hzero_pt : ∀ u v' : Fin 5, target u v' = false →
        (C.gates.foldl gateStep (oneEach u v')).getD a false = false ∧
        (C.gates.foldl gateStep (oneEach u v')).getD b false = false := by
      intro u v' ht
      have h := hor_eval u v'
      rw [ht, eq_comm, Bool.or_eq_false_iff] at h
      exact h
    have hedge_iff : ∀ u v v' : Fin 5, target u v = true → target u v' = false →
        (u.val ∈ S1 ↔ 5 + v.val ∈ S1) := by
      intro u v v' huv huv'
      have h := hor_eval u v
      rw [huv, eq_comm, Bool.or_eq_true] at h
      have hboth : ∀ (w : ℕ) (S : Finset ℕ), S = reachInputs C.gates w →
          (C.gates.foldl gateStep (oneEach (0 : Fin 5) v)).getD w false = false →
          (C.gates.foldl gateStep (oneEach u v')).getD w false = false →
          (C.gates.foldl gateStep (oneEach u v)).getD w false = true →
          u.val ∈ S ∧ 5 + v.val ∈ S := by
        intro w S hS hz0 hz4 htr
        constructor
        · by_contra hnu
          have h0 : (C.gates.foldl gateStep (oneEach (0 : Fin 5) v)).getD w false = true := by
            apply eval_mono C.gates hm (oneEach u v) (oneEach (0 : Fin 5) v) (oneEach_length u v)
              (oneEach_length 0 v) w _ htr
            intro i hi hxi
            rw [← hS] at hi
            rw [oneEach_getD_true_iff] at hxi ⊢
            rcases hxi with rfl | rfl
            · exact absurd hi hnu
            · exact Or.inr rfl
          rw [hz0] at h0; simp at h0
        · by_contra hnv
          have h4 : (C.gates.foldl gateStep (oneEach u v')).getD w false = true := by
            apply eval_mono C.gates hm (oneEach u v) (oneEach u v') (oneEach_length u v)
              (oneEach_length u v') w _ htr
            intro i hi hxi
            rw [← hS] at hi
            rw [oneEach_getD_true_iff] at hxi ⊢
            rcases hxi with rfl | rfl
            · exact Or.inl rfl
            · exact absurd hi hnv
          rw [hz4] at h4; simp at h4
      rcases h with ha_t | hb_t
      · have ⟨hu1, hv1⟩ := hboth a S1 hS1 (hzero_row v).1 (hzero_pt u v' huv').1 ha_t
        exact ⟨fun _ => hv1, fun _ => hu1⟩
      · have ⟨hu2, hv2⟩ := hboth b S2 hS2 (hzero_row v).2 (hzero_pt u v' huv').2 hb_t
        have hu1 : u.val ∉ S1 := Finset.disjoint_right.mp hdisj_S hu2
        have hv1 : 5 + v.val ∉ S1 := Finset.disjoint_right.mp hdisj_S hv2
        exact ⟨fun h => absurd h hu1, fun h => absurd h hv1⟩
    have e30 : 3 ∈ S1 ↔ 5 ∈ S1 := hedge_iff 3 0 3 (by decide) (by decide)
    have e31 : 3 ∈ S1 ↔ 6 ∈ S1 := hedge_iff 3 1 3 (by decide) (by decide)
    have e32 : 3 ∈ S1 ↔ 7 ∈ S1 := hedge_iff 3 2 3 (by decide) (by decide)
    have e40 : 4 ∈ S1 ↔ 5 ∈ S1 := hedge_iff 4 0 1 (by decide) (by decide)
    have e43 : 4 ∈ S1 ↔ 8 ∈ S1 := hedge_iff 4 3 1 (by decide) (by decide)
    have e44 : 4 ∈ S1 ↔ 9 ∈ S1 := hedge_iff 4 4 1 (by decide) (by decide)
    by_cases h5 : 5 ∈ S1
    · rcases hS2_non with ⟨x, hx⟩
      have hx_u : x ∈ ({3, 4, 5, 6, 7, 8, 9} : Finset ℕ) := by
        rw [← hunion_S]; exact Finset.mem_union_right S1 hx
      have hxn1 : x ∉ S1 := Finset.disjoint_right.mp hdisj_S hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_u
      rcases hx_u with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hxn1 (e30.mpr h5)
      · exact hxn1 (e40.mpr h5)
      · exact hxn1 h5
      · exact hxn1 (e31.mp (e30.mpr h5))
      · exact hxn1 (e32.mp (e30.mpr h5))
      · exact hxn1 (e43.mp (e40.mpr h5))
      · exact hxn1 (e44.mp (e40.mpr h5))
    · rcases hS1_non with ⟨x, hx⟩
      have hx_u : x ∈ ({3, 4, 5, 6, 7, 8, 9} : Finset ℕ) := by
        rw [← hunion_S]; exact Finset.mem_union_left S2 hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_u
      rcases hx_u with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h5 (e30.mp hx)
      · exact h5 (e40.mp hx)
      · exact h5 hx
      · exact h5 (e30.mp (e31.mpr hx))
      · exact h5 (e30.mp (e32.mpr hx))
      · exact h5 (e40.mp (e43.mpr hx))
      · exact h5 (e40.mp (e44.mpr hx))

end PEqualNP.Outside.L_meta_20744

theorem PEqualNP.Outside.L_meta_20744 : ¬ (PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 5 => (26443776 : ℕ).testBit (5 * u.val + v.val)) 6) :=
  PEqualNP.Outside.L_meta_20744.main_refute
