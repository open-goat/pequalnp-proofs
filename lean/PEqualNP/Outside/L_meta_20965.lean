import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_20965

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def target : Fin 4 → Fin 5 → Bool :=
  fun u v => (112127 : ℕ).testBit (5 * u.val + v.val)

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

lemma foldl_gateStep_getD_gate (gs : List Gate) (x : List Bool) (hx : x.length = 9)
    (w : ℕ) (hw1 : 9 ≤ w) (hw2 : w - 9 < gs.length) :
    (gs.foldl gateStep x).getD w false =
      gs[w - 9].op.eval (gs[w - 9].inputs.map fun i =>
        if i < w then (gs.foldl gateStep x).getD i false else false) := by
  have hsplit : gs = gs.take (w - 9) ++ gs[w - 9] :: gs.drop (w - 9 + 1) := by
    have h1 := (List.take_append_drop (w - 9) gs).symm
    have h2 : gs.drop (w - 9) = gs[w - 9] :: gs.drop (w - 9 + 1) :=
      List.drop_eq_getElem_cons hw2
    rw [h2] at h1
    exact h1
  set ws := (gs.take (w - 9)).foldl gateStep x with hws
  have hws_len : ws.length = w := by
    rw [hws, foldl_gateStep_length, hx, List.length_take_of_le (by omega)]
    omega
  have hpref : ∀ i, i < w → (gs.foldl gateStep x).getD i false = ws.getD i false := by
    intro i hi
    conv_lhs => rw [hsplit, List.foldl_append]
    rw [foldl_gateStep_getD_prefix _ ws i (by omega)]
  have hval : (gs.foldl gateStep x).getD w false =
      gs[w - 9].op.eval (gs[w - 9].inputs.map fun i => ws.getD i false) := by
    conv_lhs => rw [hsplit, List.foldl_append, List.foldl_cons]
    have hlen2 : w < (gateStep ws gs[w - 9]).length := by
      simp only [gateStep, List.length_append, List.length_singleton, hws_len]
      omega
    rw [foldl_gateStep_getD_prefix _ (gateStep ws gs[w - 9]) w hlen2]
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
  if h : 9 ≤ w ∧ w - 9 < gs.length then
    (gs[w - 9].inputs.filter (· < w)).toFinset
  else ∅

lemma mem_children_lt {gs : List Gate} {w i : ℕ} (hi : i ∈ children gs w) : i < w := by
  unfold children at hi
  split_ifs at hi with h
  · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hi
    exact hi.2
  · simp at hi

def reachWires (gs : List Gate) (w : ℕ) : Finset ℕ :=
  if w < 9 then {w}
  else if w - 9 < gs.length then
    insert w ((children gs w).biUnion fun i =>
      if i < w then reachWires gs i else ∅)
  else ∅
termination_by w

def reachInputs (gs : List Gate) (w : ℕ) : Finset ℕ :=
  (reachWires gs w).filter (· < 9)

def reachGates (gs : List Gate) (w : ℕ) : Finset ℕ :=
  (reachWires gs w).filter (9 ≤ ·)

lemma reachWires_lt_nine (gs : List Gate) {w : ℕ} (hw : w < 9) :
    reachWires gs w = {w} := by
  rw [reachWires]
  simp [hw]

lemma reachWires_gate (gs : List Gate) {w : ℕ} (hw1 : 9 ≤ w) (hw2 : w - 9 < gs.length) :
    reachWires gs w = insert w ((children gs w).biUnion fun i => reachWires gs i) := by
  rw [reachWires]
  simp only [show ¬ w < 9 by omega, ↓reduceIte, hw2]
  congr 1
  apply Finset.biUnion_congr rfl
  intro i hi
  simp [mem_children_lt hi]

lemma reachWires_ge (gs : List Gate) {w : ℕ} (hw : 9 + gs.length ≤ w) :
    reachWires gs w = ∅ := by
  rw [reachWires]
  simp [show ¬ w < 9 by omega, show ¬ w - 9 < gs.length by omega]

lemma mem_reachWires_le (gs : List Gate) : ∀ w v, v ∈ reachWires gs w → v ≤ w := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro v hv
    by_cases hw1 : w < 9
    · rw [reachWires_lt_nine gs hw1] at hv
      simp only [Finset.mem_singleton] at hv
      omega
    · by_cases hw2 : w - 9 < gs.length
      · rw [reachWires_gate gs (by omega) hw2, Finset.mem_insert, Finset.mem_biUnion] at hv
        rcases hv with rfl | ⟨i, hi, hvi⟩
        · exact le_rfl
        · have hilt : i < w := mem_children_lt hi
          exact le_trans (ih i hilt v hvi) (le_of_lt hilt)
      · rw [reachWires_ge gs (by omega)] at hv
        simp at hv

lemma mem_reachWires_lt_len (gs : List Gate) : ∀ w v, v ∈ reachWires gs w → v < 9 + gs.length := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro v hv
    by_cases hw1 : w < 9
    · rw [reachWires_lt_nine gs hw1] at hv
      simp only [Finset.mem_singleton] at hv
      omega
    · by_cases hw2 : w - 9 < gs.length
      · rw [reachWires_gate gs (by omega) hw2, Finset.mem_insert, Finset.mem_biUnion] at hv
        rcases hv with rfl | ⟨i, hi, hvi⟩
        · omega
        · exact ih i (mem_children_lt hi) v hvi
      · rw [reachWires_ge gs (by omega)] at hv
        simp at hv

lemma reachWires_subset_of_child (gs : List Gate) {w i : ℕ} (hw1 : 9 ≤ w) (hw2 : w - 9 < gs.length)
    (hi : i ∈ children gs w) : reachWires gs i ⊆ reachWires gs w := by
  intro v hv
  rw [reachWires_gate gs hw1 hw2, Finset.mem_insert, Finset.mem_biUnion]
  exact Or.inr ⟨i, hi, hv⟩

lemma reachInputs_subset_of_child (gs : List Gate) {w i : ℕ} (hw1 : 9 ≤ w)
    (hw2 : w - 9 < gs.length) (hi : i ∈ children gs w) :
    reachInputs gs i ⊆ reachInputs gs w :=
  Finset.filter_subset_filter _ (reachWires_subset_of_child gs hw1 hw2 hi)

lemma reachGates_subset_of_child (gs : List Gate) {w i : ℕ} (hw1 : 9 ≤ w)
    (hw2 : w - 9 < gs.length) (hi : i ∈ children gs w) :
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
    by_cases hw1 : w < 9
    · rw [reachWires_lt_nine gs hw1] at hv
      simp only [Finset.mem_singleton] at hv
      exact absurd hv hne
    · by_cases hw2 : w - 9 < gs.length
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
  have hsub : reachGates gs w ⊆ Finset.Ico 9 (9 + gs.length) := by
    intro g hg
    rw [reachGates, Finset.mem_filter] at hg
    rw [Finset.mem_Ico]
    exact ⟨hg.2, mem_reachWires_lt_len gs w g hg.1⟩
  have hc := Finset.card_le_card hsub
  simp only [Nat.card_Ico, Nat.add_sub_cancel_left] at hc
  exact hc

lemma reachWires_subset_of_mem (gs : List Gate) :
    ∀ out w, w ∈ reachWires gs out → reachWires gs w ⊆ reachWires gs out := by
  intro out
  induction out using Nat.strongRecOn with
  | ind o ih =>
    intro w hw
    by_cases ho1 : o < 9
    · rw [reachWires_lt_nine gs ho1] at hw
      simp only [Finset.mem_singleton] at hw
      subst hw
      exact Finset.Subset.rfl
    · by_cases ho2 : o - 9 < gs.length
      · rw [reachWires_gate gs (by omega) ho2, Finset.mem_insert, Finset.mem_biUnion] at hw
        rcases hw with rfl | ⟨j, hj, hwj⟩
        · exact Finset.Subset.rfl
        · exact Finset.Subset.trans (ih j (mem_children_lt hj) w hwj)
            (reachWires_subset_of_child gs (by omega) ho2 hj)
      · rw [reachWires_ge gs (by omega)] at hw
        simp at hw

lemma reachInputs_subset_of_mem (gs : List Gate) {out w : ℕ} (hw : w ∈ reachWires gs out) :
    reachInputs gs w ⊆ reachInputs gs out :=
  Finset.filter_subset_filter _ (reachWires_subset_of_mem gs out w hw)

lemma reachGates_subset_of_mem (gs : List Gate) {out w : ℕ} (hw : w ∈ reachWires gs out) :
    reachGates gs w ⊆ reachGates gs out :=
  Finset.filter_subset_filter _ (reachWires_subset_of_mem gs out w hw)

lemma eval_mono (gs : List Gate)
    (hm : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (x y : List Bool) (hx : x.length = 9) (hy : y.length = 9) :
    ∀ w, (∀ i ∈ reachInputs gs w, x.getD i false = true → y.getD i false = true) →
      (gs.foldl gateStep x).getD w false = true →
      (gs.foldl gateStep y).getD w false = true := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hxy htrue
    by_cases hw1 : w < 9
    · rw [foldl_gateStep_getD_prefix gs x w (by omega)] at htrue
      rw [foldl_gateStep_getD_prefix gs y w (by omega)]
      apply hxy w
      rw [reachInputs, Finset.mem_filter, reachWires_lt_nine gs hw1]
      exact ⟨Finset.mem_singleton_self w, hw1⟩
      exact htrue
    · by_cases hw2 : w - 9 < gs.length
      · rw [foldl_gateStep_getD_gate gs x hx w (by omega) hw2] at htrue
        rw [foldl_gateStep_getD_gate gs y hy w (by omega) hw2]
        have hgm := hm gs[w - 9] (List.getElem_mem hw2)
        have hstep_i : ∀ i ∈ gs[w - 9].inputs,
            (if i < w then (gs.foldl gateStep x).getD i false else false) = true →
            (if i < w then (gs.foldl gateStep y).getD i false else false) = true := by
          intro i hi hxi
          by_cases hilt : i < w
          · simp only [hilt, ↓reduceIte] at hxi ⊢
            have hich : i ∈ children gs w := by
              simp [children, show 9 ≤ w by omega, hw2, hi, hilt]
            exact ih i hilt (fun k hk => hxy k (reachInputs_subset_of_child gs (by omega) hw2 hich hk)) hxi
          · simp only [hilt, ↓reduceIte] at hxi
            simp at hxi
        have hop_or : gs[w - 9].op = GateOp.and ∨ gs[w - 9].op = GateOp.or := by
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

lemma oneEach_length (u : Fin 4) (v : Fin 5) : (oneEach u v).length = 9 := by
  simp [oneEach]

lemma oneEach_getD_true_iff (u : Fin 4) (v : Fin 5) (i : ℕ) :
    (oneEach u v).getD i false = true ↔ i = u.val ∨ i = 4 + v.val := by
  by_cases hi : i < 9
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
    (u1 : Fin 4) (v1 : Fin 5) (u2 : Fin 4) (v2 : Fin 5) (k : ℕ)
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
    ({0, 1, 2, 3, 4, 5, 6, 7} : Finset ℕ) ⊆ reachInputs C.gates C.output := by
  have h0 : 0 ∈ reachInputs C.gates C.output :=
    mem_reachInputs_of_pair C hm hrep 0 4 1 4 0 (by decide) (by decide) (by
      intro i hne hi; rw [oneEach_getD_true_iff] at hi ⊢; omega)
  have h1 : 1 ∈ reachInputs C.gates C.output :=
    mem_reachInputs_of_pair C hm hrep 1 1 2 1 1 (by decide) (by decide) (by
      intro i hne hi; rw [oneEach_getD_true_iff] at hi ⊢; omega)
  have h2 : 2 ∈ reachInputs C.gates C.output :=
    mem_reachInputs_of_pair C hm hrep 2 2 3 2 2 (by decide) (by decide) (by
      intro i hne hi; rw [oneEach_getD_true_iff] at hi ⊢; omega)
  have h3 : 3 ∈ reachInputs C.gates C.output :=
    mem_reachInputs_of_pair C hm hrep 3 1 2 1 3 (by decide) (by decide) (by
      intro i hne hi; rw [oneEach_getD_true_iff] at hi ⊢; omega)
  have h4 : 4 ∈ reachInputs C.gates C.output :=
    mem_reachInputs_of_pair C hm hrep 3 0 3 4 4 (by decide) (by decide) (by
      intro i hne hi; rw [oneEach_getD_true_iff] at hi ⊢; omega)
  have h5 : 5 ∈ reachInputs C.gates C.output :=
    mem_reachInputs_of_pair C hm hrep 3 1 3 4 5 (by decide) (by decide) (by
      intro i hne hi; rw [oneEach_getD_true_iff] at hi ⊢; omega)
  have h6 : 6 ∈ reachInputs C.gates C.output :=
    mem_reachInputs_of_pair C hm hrep 2 2 2 4 6 (by decide) (by decide) (by
      intro i hne hi; rw [oneEach_getD_true_iff] at hi ⊢; omega)
  have h7 : 7 ∈ reachInputs C.gates C.output :=
    mem_reachInputs_of_pair C hm hrep 2 3 2 4 7 (by decide) (by decide) (by
      intro i hne hi; rw [oneEach_getD_true_iff] at hi ⊢; omega)
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

lemma children_card_le_two (gs : List Gate)
    (hm : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (w : ℕ) : (children gs w).card ≤ 2 := by
  unfold children
  split_ifs with h
  · calc ((gs[w - 9].inputs.filter (· < w)).toFinset).card
        ≤ (gs[w - 9].inputs.filter (· < w)).length := List.toFinset_card_le _
      _ ≤ gs[w - 9].inputs.length := List.length_filter_le _ _
      _ ≤ 2 := (hm gs[w - 9] (List.getElem_mem h.2)).2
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
    ∃ (_ : 9 ≤ w) (hw2 : w - 9 < gs.length) (a b : ℕ),
      gs[w - 9].inputs = [a, b] ∧ a < w ∧ b < w ∧ a ≠ b ∧ children gs w = {a, b} := by
  have hcond : 9 ≤ w ∧ w - 9 < gs.length := by
    by_contra h
    unfold children at hc
    simp only [h, ↓reduceDIte, Finset.card_empty] at hc
    omega
  refine ⟨hcond.1, hcond.2, ?_⟩
  have hlen_le : gs[w - 9].inputs.length ≤ 2 := (hm gs[w - 9] (List.getElem_mem hcond.2)).2
  have hcard : ((gs[w - 9].inputs.filter (· < w)).toFinset).card = 2 := by
    simpa [children, hcond] using hc
  have hflen : (gs[w - 9].inputs.filter (· < w)).length = 2 := by
    have h1 := List.toFinset_card_le (gs[w - 9].inputs.filter (· < w))
    have h2 := List.length_filter_le (fun x => decide (x < w)) gs[w - 9].inputs
    omega
  have hlen : gs[w - 9].inputs.length = 2 := by
    have h2 := List.length_filter_le (fun x => decide (x < w)) gs[w - 9].inputs
    omega
  cases hlist : gs[w - 9].inputs with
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

lemma eval_allFalse (gs : List Gate) (out : ℕ)
    (hm : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hcard : ∀ g ∈ reachGates gs out, (children gs g).card = 2) :
    ∀ w ∈ reachWires gs out,
      (gs.foldl gateStep (List.replicate 9 false)).getD w false = false := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw
    by_cases hw1 : w < 9
    · rw [foldl_gateStep_getD_prefix gs (List.replicate 9 false) w (by simp; omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      simp [hw1]
    · have hwg : w ∈ reachGates gs out := Finset.mem_filter.mpr ⟨hw, by omega⟩
      rcases gate_inputs_pair_of_children_card_two gs hm w (hcard w hwg) with
        ⟨hw1', hw2', a, b, hlist, ha, hb, _, hch⟩
      rw [foldl_gateStep_getD_gate gs (List.replicate 9 false) (by simp) w hw1' hw2', hlist]
      have ha_in : a ∈ reachWires gs out := by
        have hach : a ∈ children gs w := by rw [hch]; simp
        apply reachWires_subset_of_mem gs out w hw
        apply reachWires_subset_of_child gs hw1' hw2' hach
        by_cases ha1 : a < 9
        · rw [reachWires_lt_nine gs ha1]; exact Finset.mem_singleton_self a
        · rw [reachWires_gate gs (by omega) (by omega)]; exact Finset.mem_insert_self a _
      have hb_in : b ∈ reachWires gs out := by
        have hbch : b ∈ children gs w := by rw [hch]; simp
        apply reachWires_subset_of_mem gs out w hw
        apply reachWires_subset_of_child gs hw1' hw2' hbch
        by_cases hb1 : b < 9
        · rw [reachWires_lt_nine gs hb1]; exact Finset.mem_singleton_self b
        · rw [reachWires_gate gs (by omega) (by omega)]; exact Finset.mem_insert_self b _
      have hfa := ih a ha ha_in
      have hfb := ih b hb hb_in
      simp only [List.map_cons, List.map_nil, ha, hb, ↓reduceIte, hfa, hfb]
      have hop_or : gs[w - 9].op = GateOp.and ∨ gs[w - 9].op = GateOp.or := by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
          (hm gs[w - 9] (List.getElem_mem hw2')).1
      rcases hop_or with hop | hop <;> simp [hop, GateOp.eval]

lemma exists_true_input_of_eval_true (gs : List Gate) (out : ℕ)
    (hm : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hcard : ∀ g ∈ reachGates gs out, (children gs g).card = 2)
    (x : List Bool) (hx : x.length = 9)
    (w : ℕ) (hw : w ∈ reachWires gs out)
    (htrue : (gs.foldl gateStep x).getD w false = true) :
    ∃ i ∈ reachInputs gs w, x.getD i false = true := by
  by_contra hnone
  have hfalse : (gs.foldl gateStep (List.replicate 9 false)).getD w false = true := by
    apply eval_mono gs hm x (List.replicate 9 false) hx (by simp) w
    · intro i hi hxi
      exact absurd ⟨i, hi, hxi⟩ hnone
    · exact htrue
  have hall := eval_allFalse gs out hm hcard w hw
  rw [hall] at hfalse
  simp at hfalse

lemma disjoint_reachWires_children (gs : List Gate) (out : ℕ)
    (hdisj_ch : ∀ g1 ∈ reachGates gs out, ∀ g2 ∈ reachGates gs out,
      g1 ≠ g2 → Disjoint (children gs g1) (children gs g2))
    (w : ℕ) (hw_g : w ∈ reachGates gs out) (hw1 : 9 ≤ w) (hw2 : w - 9 < gs.length)
    (a b : ℕ) (ha_lt : a < w) (hb_lt : b < w) (hab_ne : a ≠ b) (hch_w : children gs w = {a, b}) :
    Disjoint (reachWires gs a) (reachWires gs b) := by
  have hw_in : w ∈ reachWires gs out := (Finset.mem_filter.mp hw_g).1
  have ha_ch : a ∈ children gs w := by rw [hch_w]; simp
  have hb_ch : b ∈ children gs w := by rw [hch_w]; simp
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hne
  have hnon : (reachWires gs a ∩ reachWires gs b).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr hne
  set v := (reachWires gs a ∩ reachWires gs b).max' hnon with hv_def
  have hv_mem : v ∈ reachWires gs a ∩ reachWires gs b := Finset.max'_mem _ hnon
  have hva : v ∈ reachWires gs a := (Finset.mem_inter.mp hv_mem).1
  have hvb : v ∈ reachWires gs b := (Finset.mem_inter.mp hv_mem).2
  have hpar_a : ∃ g1 ∈ reachGates gs out, v ∈ children gs g1 ∧
      (g1 = w ∧ v = a ∨ g1 ∈ reachGates gs a) := by
    by_cases hva_eq : v = a
    · exact ⟨w, hw_g, hva_eq ▸ ha_ch, Or.inl ⟨rfl, hva_eq⟩⟩
    · have hmem := reachWires_erase_subset gs a (Finset.mem_erase.mpr ⟨hva_eq, hva⟩)
      rw [Finset.mem_biUnion] at hmem
      rcases hmem with ⟨g1, hg1, hv1⟩
      exact ⟨g1, reachGates_subset_of_mem gs hw_in (reachGates_subset_of_child gs hw1 hw2 ha_ch hg1),
        hv1, Or.inr hg1⟩
  have hpar_b : ∃ g2 ∈ reachGates gs out, v ∈ children gs g2 ∧
      (g2 = w ∧ v = b ∨ g2 ∈ reachGates gs b) := by
    by_cases hvb_eq : v = b
    · exact ⟨w, hw_g, hvb_eq ▸ hb_ch, Or.inl ⟨rfl, hvb_eq⟩⟩
    · have hmem := reachWires_erase_subset gs b (Finset.mem_erase.mpr ⟨hvb_eq, hvb⟩)
      rw [Finset.mem_biUnion] at hmem
      rcases hmem with ⟨g2, hg2, hv2⟩
      exact ⟨g2, reachGates_subset_of_mem gs hw_in (reachGates_subset_of_child gs hw1 hw2 hb_ch hg2),
        hv2, Or.inr hg2⟩
  rcases hpar_a with ⟨g1, hg1_out, hvg1, hg1_case⟩
  rcases hpar_b with ⟨g2, hg2_out, hvg2, hg2_case⟩
  have hg_eq : g1 = g2 := by
    by_contra hne_g
    exact Finset.disjoint_left.mp (hdisj_ch g1 hg1_out g2 hg2_out hne_g) hvg1 hvg2
  subst hg_eq
  rcases hg1_case with ⟨hgo1, hva_eq⟩ | hg1_a
  · rcases hg2_case with ⟨_, hvb_eq⟩ | hg1_b
    · exact hab_ne (hva_eq.symm.trans hvb_eq)
    · have hle_b : g1 ≤ b := mem_reachWires_le gs b g1 (Finset.mem_filter.mp hg1_b).1
      omega
  · rcases hg2_case with ⟨hgo2, _⟩ | hg1_b
    · have hle_a : g1 ≤ a := mem_reachWires_le gs a g1 (Finset.mem_filter.mp hg1_a).1
      omega
    · have hlt_g : v < g1 := mem_children_lt hvg1
      have hg_inter : g1 ∈ reachWires gs a ∩ reachWires gs b :=
        Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hg1_a).1, (Finset.mem_filter.mp hg1_b).1⟩
      have hg_le : g1 ≤ v := Finset.le_max' _ g1 hg_inter
      omega

def coreSet : Finset ℕ := {1, 2, 3, 5, 6}

structure Good (gs : List Gate) (out w : ℕ) : Prop where
  mem : w ∈ reachWires gs out
  sub : coreSet ⊆ reachInputs gs w
  e31 : (gs.foldl gateStep (oneEach (3 : Fin 4) (1 : Fin 5))).getD w false = true
  e11 : (gs.foldl gateStep (oneEach (1 : Fin 4) (1 : Fin 5))).getD w false = true
  e12 : (gs.foldl gateStep (oneEach (1 : Fin 4) (2 : Fin 5))).getD w false = true
  e22 : (gs.foldl gateStep (oneEach (2 : Fin 4) (2 : Fin 5))).getD w false = true
  e21 : (gs.foldl gateStep (oneEach (2 : Fin 4) (1 : Fin 5))).getD w false = false
  e32 : (gs.foldl gateStep (oneEach (3 : Fin 4) (2 : Fin 5))).getD w false = false
  e14 : (gs.foldl gateStep (oneEach (1 : Fin 4) (4 : Fin 5))).getD w false = false
  e24 : (gs.foldl gateStep (oneEach (2 : Fin 4) (4 : Fin 5))).getD w false = false
  e34 : (gs.foldl gateStep (oneEach (3 : Fin 4) (4 : Fin 5))).getD w false = false

lemma eval_false_of_disj_core (gs : List Gate) (out : ℕ)
    (hm : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hcard : ∀ g ∈ reachGates gs out, (children gs g).card = 2)
    (hI_eq : reachInputs gs out = {0, 1, 2, 3, 4, 5, 6, 7})
    (c : ℕ) (hc_in : c ∈ reachWires gs out)
    (hdisj : Disjoint coreSet (reachInputs gs c))
    (u : Fin 4) (v : Fin 5)
    (hu : u.val = 1 ∨ u.val = 2 ∨ u.val = 3)
    (hv : v.val = 1 ∨ v.val = 2 ∨ v.val = 4) :
    (gs.foldl gateStep (oneEach u v)).getD c false = false := by
  by_contra hne
  have htr : (gs.foldl gateStep (oneEach u v)).getD c false = true := by
    cases h : (gs.foldl gateStep (oneEach u v)).getD c false
    · exact absurd h hne
    · rfl
  rcases exists_true_input_of_eval_true gs out hm hcard (oneEach u v) (oneEach_length u v) c hc_in htr with
    ⟨i, hi, hxi⟩
  rw [oneEach_getD_true_iff] at hxi
  have hi_out : i ∈ ({0, 1, 2, 3, 4, 5, 6, 7} : Finset ℕ) := by
    rw [← hI_eq]
    exact reachInputs_subset_of_mem gs hc_in hi
  have hi_not_core : i ∉ coreSet := Finset.disjoint_right.mp hdisj hi
  simp only [coreSet, Finset.mem_insert, Finset.mem_singleton] at hi_not_core hi_out
  omega

lemma not_good (gs : List Gate) (out : ℕ)
    (hm : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hI_eq : reachInputs gs out = {0, 1, 2, 3, 4, 5, 6, 7})
    (hch_two : ∀ g ∈ reachGates gs out, (children gs g).card = 2)
    (hdisj_ch : ∀ g1 ∈ reachGates gs out, ∀ g2 ∈ reachGates gs out,
      g1 ≠ g2 → Disjoint (children gs g1) (children gs g2)) :
    ∀ w, Good gs out w → False := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hg
    have hw_ge : 9 ≤ w := by
      by_contra hlt
      have hlt' : w < 9 := by omega
      have hcard_le : coreSet.card ≤ (reachInputs gs w).card := Finset.card_le_card hg.sub
      have hri : reachInputs gs w = {w} := by
        rw [reachInputs, reachWires_lt_nine gs hlt']
        simp [hlt']
      rw [hri] at hcard_le
      have hcore : coreSet.card = 5 := by decide
      simp [hcore] at hcard_le
    have hw_g : w ∈ reachGates gs out := Finset.mem_filter.mpr ⟨hg.mem, hw_ge⟩
    rcases gate_inputs_pair_of_children_card_two gs hm w (hch_two w hw_g) with
      ⟨hw1, hw2, a, b, hlist, ha_lt, hb_lt, hab_ne, hch_w⟩
    have ha_ch : a ∈ children gs w := by rw [hch_w]; simp
    have hb_ch : b ∈ children gs w := by rw [hch_w]; simp
    have ha_in : a ∈ reachWires gs out := by
      apply reachWires_subset_of_mem gs out w hg.mem
      apply reachWires_subset_of_child gs hw1 hw2 ha_ch
      by_cases ha1 : a < 9
      · rw [reachWires_lt_nine gs ha1]; exact Finset.mem_singleton_self a
      · rw [reachWires_gate gs (by omega) (by omega)]; exact Finset.mem_insert_self a _
    have hb_in : b ∈ reachWires gs out := by
      apply reachWires_subset_of_mem gs out w hg.mem
      apply reachWires_subset_of_child gs hw1 hw2 hb_ch
      by_cases hb1 : b < 9
      · rw [reachWires_lt_nine gs hb1]; exact Finset.mem_singleton_self b
      · rw [reachWires_gate gs (by omega) (by omega)]; exact Finset.mem_insert_self b _
    have hdisj_w : Disjoint (reachWires gs a) (reachWires gs b) :=
      disjoint_reachWires_children gs out hdisj_ch w hw_g hw1 hw2 a b ha_lt hb_lt hab_ne hch_w
    set A := reachInputs gs a with hA
    set B := reachInputs gs b with hB
    have hdisj_AB : Disjoint A B :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_w
    have hunion_AB : reachInputs gs w = A ∪ B := by
      ext i
      simp only [hA, hB, Finset.mem_union, reachInputs, Finset.mem_filter]
      constructor
      · rintro ⟨hi, hlt⟩
        rw [reachWires_gate gs hw1 hw2, hch_w, Finset.mem_insert, Finset.mem_biUnion] at hi
        rcases hi with rfl | ⟨j, hj, hij⟩
        · omega
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · exact Or.inl ⟨hij, hlt⟩
          · exact Or.inr ⟨hij, hlt⟩
      · rintro (⟨hi, hlt⟩ | ⟨hi, hlt⟩)
        · exact ⟨reachWires_subset_of_child gs hw1 hw2 ha_ch hi, hlt⟩
        · exact ⟨reachWires_subset_of_child gs hw1 hw2 hb_ch hi, hlt⟩
    have hcore_sub : coreSet ⊆ A ∪ B := by rw [← hunion_AB]; exact hg.sub
    have hev_w : ∀ u : Fin 4, ∀ v : Fin 5,
        (gs.foldl gateStep (oneEach u v)).getD w false =
          gs[w - 9].op.eval
            [(gs.foldl gateStep (oneEach u v)).getD a false,
             (gs.foldl gateStep (oneEach u v)).getD b false] := by
      intro u v
      rw [foldl_gateStep_getD_gate gs (oneEach u v) (oneEach_length u v) w hw1 hw2, hlist]
      simp [ha_lt, hb_lt]
    have hop_or : gs[w - 9].op = GateOp.and ∨ gs[w - 9].op = GateOp.or := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
        (hm gs[w - 9] (List.getElem_mem hw2)).1
    have hstep_side : ∀ (c d : ℕ), c < w → c ∈ reachWires gs out → d ∈ reachWires gs out →
        coreSet ⊆ reachInputs gs c → Disjoint (reachInputs gs c) (reachInputs gs d) →
        (∀ u : Fin 4, ∀ v : Fin 5,
          (gs.foldl gateStep (oneEach u v)).getD w false =
            gs[w - 9].op.eval
              [(gs.foldl gateStep (oneEach u v)).getD c false,
               (gs.foldl gateStep (oneEach u v)).getD d false]) → False := by
      intro c d hc_lt hc_in hd_in hsub_c hdj_cd hev_cd
      have hdj_core : Disjoint coreSet (reachInputs gs d) :=
        Disjoint.mono_left hsub_c hdj_cd
      have hd_zero : ∀ (u : Fin 4) (v : Fin 5),
          (u.val = 1 ∨ u.val = 2 ∨ u.val = 3) → (v.val = 1 ∨ v.val = 2 ∨ v.val = 4) →
          (gs.foldl gateStep (oneEach u v)).getD d false = false :=
        fun u v hu hv => eval_false_of_disj_core gs out hm hch_two hI_eq d hd_in hdj_core u v hu hv
      rcases hop_or with hop | hop
      · have h11 := hev_cd 1 1
        rw [hg.e11, hop, hd_zero 1 1 (Or.inl rfl) (Or.inl rfl)] at h11
        simp [GateOp.eval] at h11
      · have heq_c : ∀ (u : Fin 4) (v : Fin 5),
            (u.val = 1 ∨ u.val = 2 ∨ u.val = 3) → (v.val = 1 ∨ v.val = 2 ∨ v.val = 4) →
            (gs.foldl gateStep (oneEach u v)).getD c false =
              (gs.foldl gateStep (oneEach u v)).getD w false := by
          intro u v hu hv
          have h := hev_cd u v
          rw [hop, hd_zero u v hu hv] at h
          simpa [GateOp.eval] using h.symm
        exact ih c hc_lt {
          mem := hc_in
          sub := hsub_c
          e31 := by rw [heq_c 3 1 (by omega) (by omega), hg.e31]
          e11 := by rw [heq_c 1 1 (by omega) (by omega), hg.e11]
          e12 := by rw [heq_c 1 2 (by omega) (by omega), hg.e12]
          e22 := by rw [heq_c 2 2 (by omega) (by omega), hg.e22]
          e21 := by rw [heq_c 2 1 (by omega) (by omega), hg.e21]
          e32 := by rw [heq_c 3 2 (by omega) (by omega), hg.e32]
          e14 := by rw [heq_c 1 4 (by omega) (by omega), hg.e14]
          e24 := by rw [heq_c 2 4 (by omega) (by omega), hg.e24]
          e34 := by rw [heq_c 3 4 (by omega) (by omega), hg.e34]
        }
    by_cases hsubA : coreSet ⊆ A
    · exact hstep_side a b ha_lt ha_in hb_in hsubA hdisj_AB hev_w
    · by_cases hsubB : coreSet ⊆ B
      · exact hstep_side b a hb_lt hb_in ha_in hsubB hdisj_AB.symm (fun u v => by
          rw [hev_w u v]
          rcases hop_or with hop | hop <;> simp [hop, GateOp.eval, Bool.and_comm, Bool.or_comm])
      · rcases hop_or with hop | hop
        · have hand_ev : ∀ (u : Fin 4) (v : Fin 5),
              (gs.foldl gateStep (oneEach u v)).getD w false =
                ((gs.foldl gateStep (oneEach u v)).getD a false &&
                 (gs.foldl gateStep (oneEach u v)).getD b false) := by
            intro u v
            have h := hev_w u v
            rw [hop] at h
            simpa [GateOp.eval] using h
          have hand_contra : ∀ (wa wb : ℕ) (SA SB : Finset ℕ),
              SA = reachInputs gs wa → SB = reachInputs gs wb →
              wa ∈ reachWires gs out → wb ∈ reachWires gs out →
              Disjoint SA SB →
              (∀ (u : Fin 4) (v : Fin 5),
                (gs.foldl gateStep (oneEach u v)).getD w false =
                  ((gs.foldl gateStep (oneEach u v)).getD wa false &&
                   (gs.foldl gateStep (oneEach u v)).getD wb false)) →
              1 ∈ SA → False := by
            intro wa wb SA SB hSA hSB hwa_in hwb_in hdj hev h1A
            have hedge : ∀ (u : Fin 4) (v : Fin 5),
                (gs.foldl gateStep (oneEach u v)).getD w false = true →
                (u.val ∈ SA ∨ 4 + v.val ∈ SA) ∧ (u.val ∈ SB ∨ 4 + v.val ∈ SB) := by
              intro u v huv
              have h := hev u v
              rw [huv, eq_comm, Bool.and_eq_true] at h
              rcases exists_true_input_of_eval_true gs out hm hch_two (oneEach u v)
                (oneEach_length u v) wa hwa_in h.1 with ⟨i1, hi1, hxi1⟩
              rcases exists_true_input_of_eval_true gs out hm hch_two (oneEach u v)
                (oneEach_length u v) wb hwb_in h.2 with ⟨i2, hi2, hxi2⟩
              rw [← hSA] at hi1
              rw [← hSB] at hi2
              rw [oneEach_getD_true_iff] at hxi1 hxi2
              constructor
              · rcases hxi1 with rfl | rfl <;> [exact Or.inl hi1; exact Or.inr hi1]
              · rcases hxi2 with rfl | rfl <;> [exact Or.inl hi2; exact Or.inr hi2]
            have h1nB : 1 ∉ SB := Finset.disjoint_left.mp hdj h1A
            have h5B : 5 ∈ SB := by
              have := (hedge 1 1 hg.e11).2
              simpa [h1nB] using this
            have h5nA : 5 ∉ SA := Finset.disjoint_right.mp hdj h5B
            have h3A : 3 ∈ SA := by
              have := (hedge 3 1 hg.e31).1
              simpa [h5nA] using this
            have h3nB : 3 ∉ SB := Finset.disjoint_left.mp hdj h3A
            have h6B : 6 ∈ SB := by
              have := (hedge 1 2 hg.e12).2
              simpa [h1nB] using this
            have h6nA : 6 ∉ SA := Finset.disjoint_right.mp hdj h6B
            have h22a : (gs.foldl gateStep (oneEach (2 : Fin 4) (2 : Fin 5))).getD wa false = true := by
              have h := hev 2 2
              rw [hg.e22, eq_comm, Bool.and_eq_true] at h
              exact h.1
            have h31b : (gs.foldl gateStep (oneEach (3 : Fin 4) (1 : Fin 5))).getD wb false = true := by
              have h := hev 3 1
              rw [hg.e31, eq_comm, Bool.and_eq_true] at h
              exact h.2
            have h21a : (gs.foldl gateStep (oneEach (2 : Fin 4) (1 : Fin 5))).getD wa false = true := by
              apply eval_mono gs hm (oneEach (2 : Fin 4) (2 : Fin 5)) (oneEach (2 : Fin 4) (1 : Fin 5))
                (oneEach_length 2 2) (oneEach_length 2 1) wa _ h22a
              intro i hi hxi
              rw [← hSA] at hi
              rw [oneEach_getD_true_iff] at hxi ⊢
              rcases hxi with rfl | rfl
              · exact Or.inl rfl
              · exact absurd hi h6nA
            have h21b : (gs.foldl gateStep (oneEach (2 : Fin 4) (1 : Fin 5))).getD wb false = true := by
              apply eval_mono gs hm (oneEach (3 : Fin 4) (1 : Fin 5)) (oneEach (2 : Fin 4) (1 : Fin 5))
                (oneEach_length 3 1) (oneEach_length 2 1) wb _ h31b
              intro i hi hxi
              rw [← hSB] at hi
              rw [oneEach_getD_true_iff] at hxi ⊢
              rcases hxi with rfl | rfl
              · exact absurd hi h3nB
              · exact Or.inr rfl
            have h21 := hev 2 1
            rw [hg.e21, h21a, h21b] at h21
            simp at h21
          have h1_mem : 1 ∈ A ∪ B := hcore_sub (by simp [coreSet])
          rcases Finset.mem_union.mp h1_mem with h1A | h1B
          · exact hand_contra a b A B hA hB ha_in hb_in hdisj_AB hand_ev h1A
          · exact hand_contra b a B A hB hA hb_in ha_in hdisj_AB.symm
              (fun u v => by rw [hand_ev u v, Bool.and_comm]) h1B
        · have hor_ev : ∀ (u : Fin 4) (v : Fin 5),
              (gs.foldl gateStep (oneEach u v)).getD w false =
                ((gs.foldl gateStep (oneEach u v)).getD a false ||
                 (gs.foldl gateStep (oneEach u v)).getD b false) := by
            intro u v
            have h := hev_w u v
            rw [hop] at h
            simpa [GateOp.eval] using h
          have hcross_contra : ∀ (u : Fin 4) (v : Fin 5),
              (u.val = 1 ∨ u.val = 2 ∨ u.val = 3) → (v.val = 1 ∨ v.val = 2) →
              (gs.foldl gateStep (oneEach u v)).getD w false = true →
              (gs.foldl gateStep (oneEach u (4 : Fin 5))).getD w false = false →
              (u.val ∈ A ↔ 4 + v.val ∉ A) → False := by
            intro u v hu hv huv hu4 hdiff
            have htr := hor_ev u v
            rw [huv, eq_comm, Bool.or_eq_true] at htr
            have hside : ∀ (c : ℕ) (SC : Finset ℕ),
                SC = reachInputs gs c →
                (gs.foldl gateStep (oneEach u v)).getD c false = true →
                (∀ (u' : Fin 4) (v' : Fin 5),
                  (gs.foldl gateStep (oneEach u' v')).getD c false = true →
                  (gs.foldl gateStep (oneEach u' v')).getD w false = true) →
                (u.val ∈ SC ↔ 4 + v.val ∉ SC) → False := by
              intro c SC hSC hc_tr hc_to_w hsplit
              by_cases huC : u.val ∈ SC
              · have hvC : 4 + v.val ∉ SC := hsplit.mp huC
                have h4c : (gs.foldl gateStep (oneEach u (4 : Fin 5))).getD c false = true := by
                  apply eval_mono gs hm (oneEach u v) (oneEach u (4 : Fin 5))
                    (oneEach_length u v) (oneEach_length u 4) c _ hc_tr
                  intro i hi hxi
                  rw [← hSC] at hi
                  rw [oneEach_getD_true_iff] at hxi ⊢
                  rcases hxi with rfl | rfl
                  · exact Or.inl rfl
                  · exact absurd hi hvC
                have h4w := hc_to_w u 4 h4c
                rw [hu4] at h4w
                simp at h4w
              · rcases hv with hv1 | hv2
                · have hv_eq : v = (1 : Fin 5) := Fin.ext hv1
                  subst hv_eq
                  have h21c : (gs.foldl gateStep (oneEach (2 : Fin 4) (1 : Fin 5))).getD c false = true := by
                    apply eval_mono gs hm (oneEach u (1 : Fin 5)) (oneEach (2 : Fin 4) (1 : Fin 5))
                      (oneEach_length u 1) (oneEach_length 2 1) c _ hc_tr
                    intro i hi hxi
                    rw [← hSC] at hi
                    rw [oneEach_getD_true_iff] at hxi ⊢
                    rcases hxi with rfl | rfl
                    · exact absurd hi huC
                    · exact Or.inr rfl
                  have h21w := hc_to_w 2 1 h21c
                  rw [hg.e21] at h21w
                  simp at h21w
                · have hv_eq : v = (2 : Fin 5) := Fin.ext hv2
                  subst hv_eq
                  have h32c : (gs.foldl gateStep (oneEach (3 : Fin 4) (2 : Fin 5))).getD c false = true := by
                    apply eval_mono gs hm (oneEach u (2 : Fin 5)) (oneEach (3 : Fin 4) (2 : Fin 5))
                      (oneEach_length u 2) (oneEach_length 3 2) c _ hc_tr
                    intro i hi hxi
                    rw [← hSC] at hi
                    rw [oneEach_getD_true_iff] at hxi ⊢
                    rcases hxi with rfl | rfl
                    · exact absurd hi huC
                    · exact Or.inr rfl
                  have h32w := hc_to_w 3 2 h32c
                  rw [hg.e32] at h32w
                  simp at h32w
            rcases htr with ha_tr | hb_tr
            · exact hside a A hA ha_tr (fun u' v' h => by rw [hor_ev u' v', h]; rfl) hdiff
            · have hdiffB : u.val ∈ B ↔ 4 + v.val ∉ B := by
                have hu_mem : u.val ∈ A ∪ B := by
                  apply hcore_sub
                  rcases hu with h | h | h <;> simp [coreSet, h]
                have hv_mem : 4 + v.val ∈ A ∪ B := by
                  apply hcore_sub
                  rcases hv with h | h <;> simp [coreSet, h]
                constructor
                · intro huB hvB
                  have huA : u.val ∉ A := Finset.disjoint_right.mp hdisj_AB huB
                  have hvA : 4 + v.val ∉ A := Finset.disjoint_right.mp hdisj_AB hvB
                  exact huA (hdiff.mpr hvA)
                · intro hvB
                  have hvA : 4 + v.val ∈ A := by
                    rcases Finset.mem_union.mp hv_mem with h | h
                    · exact h
                    · exact absurd h hvB
                  have huA : u.val ∉ A := fun huA => hdiff.mp huA hvA
                  rcases Finset.mem_union.mp hu_mem with h | h
                  · exact absurd h huA
                  · exact h
              exact hside b B hB hb_tr (fun u' v' h => by rw [hor_ev u' v', h]; simp) hdiffB
          have hsame : ∀ (u : Fin 4) (v : Fin 5),
              (u.val = 1 ∨ u.val = 2 ∨ u.val = 3) → (v.val = 1 ∨ v.val = 2) →
              (gs.foldl gateStep (oneEach u v)).getD w false = true →
              (gs.foldl gateStep (oneEach u (4 : Fin 5))).getD w false = false →
              (u.val ∈ A ↔ 4 + v.val ∈ A) := by
            intro u v hu hv huv hu4
            by_cases huA : u.val ∈ A <;> by_cases hvA : 4 + v.val ∈ A
            · exact ⟨fun _ => hvA, fun _ => huA⟩
            · exact False.elim (hcross_contra u v hu hv huv hu4 ⟨fun _ => hvA, fun _ => huA⟩)
            · exact False.elim (hcross_contra u v hu hv huv hu4 ⟨fun h => absurd h huA, fun h => absurd hvA h⟩)
            · exact ⟨fun h => absurd h huA, fun h => absurd h hvA⟩
          have e31 : 3 ∈ A ↔ 5 ∈ A := hsame 3 1 (by omega) (by omega) hg.e31 hg.e34
          have e11 : 1 ∈ A ↔ 5 ∈ A := hsame 1 1 (by omega) (by omega) hg.e11 hg.e14
          have e12 : 1 ∈ A ↔ 6 ∈ A := hsame 1 2 (by omega) (by omega) hg.e12 hg.e14
          have e22 : 2 ∈ A ↔ 6 ∈ A := hsame 2 2 (by omega) (by omega) hg.e22 hg.e24
          by_cases h1A : 1 ∈ A
          · apply hsubA
            intro x hx
            simp only [coreSet, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl
            · exact h1A
            · exact e22.mpr (e12.mp h1A)
            · exact e31.mpr (e11.mp h1A)
            · exact e11.mp h1A
            · exact e12.mp h1A
          · apply hsubB
            intro x hx
            have hx_nA : x ∉ A := by
              simp only [coreSet, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl
              · exact h1A
              · intro h; exact h1A (e12.mpr (e22.mp h))
              · intro h; exact h1A (e11.mpr (e31.mp h))
              · intro h; exact h1A (e11.mpr h)
              · intro h; exact h1A (e12.mpr h)
            rcases Finset.mem_union.mp (hcore_sub hx) with h | h
            · exact absurd h hx_nA
            · exact h

lemma main_refute : ¬ RepSizeAtMost target 7 := by
  rintro ⟨C, hm, hsz, hrep⟩
  have hess : ({0, 1, 2, 3, 4, 5, 6, 7} : Finset ℕ) ⊆ reachInputs C.gates C.output :=
    essential_subset C hm hrep
  have hI_ge : 8 ≤ (reachInputs C.gates C.output).card := by
    have := Finset.card_le_card hess
    simpa using this
  have hG_le : (reachGates C.gates C.output).card ≤ 7 := by
    have h1 := reachGates_card_le C.gates C.output
    have h2 : C.gates.length ≤ 7 := hsz
    omega
  have hout_in : C.output ∈ reachWires C.gates C.output := by
    by_cases h1 : C.output < 9
    · rw [reachWires_lt_nine C.gates h1]; exact Finset.mem_singleton_self _
    · by_cases h2 : C.output - 9 < C.gates.length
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
      by_cases hlt : x < 9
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
  have hI_eq_8 : (reachInputs C.gates C.output).card = 8 := by omega
  have hG_eq_7 : (reachGates C.gates C.output).card = 7 := by omega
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
  have hI_eq : reachInputs C.gates C.output = {0, 1, 2, 3, 4, 5, 6, 7} :=
    (Finset.eq_of_subset_of_card_le hess (by simp [hI_eq_8])).symm
  have hcore_out : coreSet ⊆ reachInputs C.gates C.output := by
    rw [hI_eq]
    decide
  have hev_out : ∀ (u : Fin 4) (v : Fin 5),
      (C.gates.foldl gateStep (oneEach u v)).getD C.output false = target u v := by
    intro u v
    exact hrep u v
  exact not_good C.gates C.output hm hI_eq hch_two hdisj_ch C.output {
    mem := hout_in
    sub := hcore_out
    e31 := by rw [hev_out]; decide
    e11 := by rw [hev_out]; decide
    e12 := by rw [hev_out]; decide
    e22 := by rw [hev_out]; decide
    e21 := by rw [hev_out]; decide
    e32 := by rw [hev_out]; decide
    e14 := by rw [hev_out]; decide
    e24 := by rw [hev_out]; decide
    e34 := by rw [hev_out]; decide
  }

end PEqualNP.Outside.L_meta_20965

theorem PEqualNP.Outside.L_meta_20965 : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (112127 : ℕ).testBit (5 * u.val + v.val)) 7) :=
  PEqualNP.Outside.L_meta_20965.main_refute
