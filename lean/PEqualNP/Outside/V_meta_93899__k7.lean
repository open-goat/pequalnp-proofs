import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_93899__k7_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target (x : Fin 7 → Bool) : Bool :=
  (116262492984309693685238785367053131775 : ℕ).testBit (tableIndex x)

def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [1, 9]⟩,
    ⟨.or, [7, 10]⟩, ⟨.and, [0, 11]⟩, ⟨.not, [12]⟩], 13⟩

theorem witness_fan : FanInTwo witness := by
  simp [FanInTwo, witness]

theorem witness_size : witness.size ≤ 7 := by
  decide

theorem witness_eval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by
  decide +kernel

theorem upper : HasCircuitSize 7 target 7 :=
  ⟨witness, witness_fan, witness_size, witness_eval⟩

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

lemma bool_le_all {l1 l2 : List Bool} (hlen : l1.length = l2.length)
    (hle : ∀ i, l1.getD i false ≤ l2.getD i false) :
    l1.all id ≤ l2.all id := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => exact le_rfl
    | cons _ _ => simp at hlen
  | cons a t1 ih =>
    cases l2 with
    | nil => simp at hlen
    | cons b t2 =>
      have hab : a ≤ b := by simpa using hle 0
      have ht : t1.all id ≤ t2.all id := ih (by simpa using hlen) (fun i => by simpa using hle (i + 1))
      cases a <;> cases b <;> first | exact absurd hab (by decide) | simp_all

lemma bool_le_any {l1 l2 : List Bool} (hlen : l1.length = l2.length)
    (hle : ∀ i, l1.getD i false ≤ l2.getD i false) :
    l1.any id ≤ l2.any id := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => exact le_rfl
    | cons _ _ => simp at hlen
  | cons a t1 ih =>
    cases l2 with
    | nil => simp at hlen
    | cons b t2 =>
      have hab : a ≤ b := by simpa using hle 0
      have ht : t1.any id ≤ t2.any id := ih (by simpa using hlen) (fun i => by simpa using hle (i + 1))
      cases a <;> cases b <;> first | exact absurd hab (by decide) | simp_all

lemma step_mono (g : Gate) (hg : g.op = .and ∨ g.op = .or) {w1 w2 : List Bool}
    (hlen : w1.length = w2.length) (hle : ∀ i, w1.getD i false ≤ w2.getD i false) :
    ∀ i, (w1 ++ [g.op.eval (g.inputs.map fun k => w1.getD k false)]).getD i false ≤
         (w2 ++ [g.op.eval (g.inputs.map fun k => w2.getD k false)]).getD i false := by
  intro i
  have hmap : ∀ j, (g.inputs.map fun k => w1.getD k false).getD j false ≤
                   (g.inputs.map fun k => w2.getD k false).getD j false := by
    intro j
    by_cases hj : j < g.inputs.length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
        Option.map_some, Option.getD_some]
      exact hle g.inputs[j]
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_none (Nat.le_of_not_lt hj), Option.map_none, Option.getD_none]
      exact le_rfl
  have hval : g.op.eval (g.inputs.map fun k => w1.getD k false) ≤
              g.op.eval (g.inputs.map fun k => w2.getD k false) := by
    rcases hg with h | h <;> rw [h]
    · exact bool_le_all (by simp) hmap
    · exact bool_le_any (by simp) hmap
  by_cases hi : i < w1.length
  · have hi2 : i < w2.length := hlen ▸ hi
    rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ hi2]
    exact hle i
  · by_cases heq : i = w1.length
    · subst heq
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      rw [hlen]
      simp only [List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]
      exact hval
    · have hgt1 : (w1 ++ [g.op.eval (g.inputs.map fun k => w1.getD k false)]).length ≤ i := by
        simp; omega
      have hgt2 : (w2 ++ [g.op.eval (g.inputs.map fun k => w2.getD k false)]).length ≤ i := by
        simp; omega
      rw [List.getD_eq_default _ _ hgt1, List.getD_eq_default _ _ hgt2]

lemma wiresFrom_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    {w1 w2 : List Bool} (hlen : w1.length = w2.length)
    (hle : ∀ i, w1.getD i false ≤ w2.getD i false) :
    ∀ i, (wiresFrom gs w1).getD i false ≤ (wiresFrom gs w2).getD i false := by
  induction gs generalizing w1 w2 with
  | nil => exact hle
  | cons g gs ih =>
    have hg := hgs g (List.mem_cons_self ..)
    have hrest : ∀ g' ∈ gs, g'.op = .and ∨ g'.op = .or :=
      fun g' hm => hgs g' (List.mem_cons_of_mem _ hm)
    exact ih hrest (by simp [hlen]) (step_mono g hg hlen hle)

theorem target_nonmono : target (fun _ => false) = true ∧ target (fun _ => true) = false := by
  decide +kernel

theorem has_not_gate (C : Circuit) (hf : FanInTwo C)
    (he : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ g ∈ C.gates, g.op = .not := by
  by_contra hno
  push_neg at hno
  have hgs : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or := by
    intro g hg
    rcases (hf g hg).1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hno g hg h).elim
  have hle : ∀ i, (List.ofFn (fun _ : Fin 7 => false)).getD i false ≤
                  (List.ofFn (fun _ : Fin 7 => true)).getD i false := by
    intro i
    by_cases hi : i < 7
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, dite_true, Option.getD_some]
      exact Bool.false_le true
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, dite_false, Option.getD_none]
      exact le_rfl
  have hmono := wiresFrom_mono C.gates hgs (by simp) hle C.output
  change C.eval (List.ofFn (fun _ : Fin 7 => false)) ≤ C.eval (List.ofFn (fun _ : Fin 7 => true)) at hmono
  rw [he, he, target_nonmono.1, target_nonmono.2] at hmono
  exact absurd hmono (by decide)

def isNot (g : Gate) : Bool :=
  match g.op with
  | .not => true
  | _ => false

def usedInputs (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

lemma usedInputs_eval_eq (g : Gate) {w1 w2 : List Bool}
    (h : ∀ i ∈ usedInputs g, w1.getD i false = w2.getD i false) :
    g.op.eval (g.inputs.map fun i => w1.getD i false) =
    g.op.eval (g.inputs.map fun i => w2.getD i false) := by
  cases hop : g.op with
  | not =>
    cases hin : g.inputs with
    | nil => simp [GateOp.eval]
    | cons a t =>
      simp only [GateOp.eval, List.map_cons, List.headD_cons]
      have ha : a ∈ usedInputs g := by simp [usedInputs, hop, hin]
      rw [h a ha]
  | _ =>
    have hmap : g.inputs.map (fun i => w1.getD i false) = g.inputs.map (fun i => w2.getD i false) := by
      apply List.map_congr_left
      intro a ha
      exact h a (by simp [usedInputs, hop, ha])
    rw [hmap]

def backStep (m : ℕ) (g : Gate) (A : Finset ℕ) : Finset ℕ :=
  if m ∈ A then (A.erase m) ∪ (usedInputs g).toFinset else A

lemma backStep_card_not (m : ℕ) (g : Gate) (hg : isNot g = true) (A : Finset ℕ) :
    (backStep m g A).card ≤ A.card := by
  have hop : g.op = .not := by
    unfold isNot at hg
    cases h : g.op <;> simp [h] at hg ⊢
  unfold backStep
  split_ifs with hm
  · have h1 := Finset.card_union_le (A.erase m) (usedInputs g).toFinset
    have h2 : (A.erase m).card + 1 = A.card := Finset.card_erase_add_one hm
    have h3 : (usedInputs g).toFinset.card ≤ 1 := by
      calc (usedInputs g).toFinset.card ≤ (usedInputs g).length := List.toFinset_card_le _
        _ ≤ 1 := by simp [usedInputs, hop]
    omega
  · exact le_rfl

lemma backStep_card_bin (m : ℕ) (g : Gate) (hlen : g.inputs.length ≤ 2) (A : Finset ℕ) :
    (backStep m g A).card ≤ A.card + 1 := by
  unfold backStep
  split_ifs with hm
  · have h1 := Finset.card_union_le (A.erase m) (usedInputs g).toFinset
    have h2 : (A.erase m).card + 1 = A.card := Finset.card_erase_add_one hm
    have h3 : (usedInputs g).toFinset.card ≤ 2 := by
      calc (usedInputs g).toFinset.card ≤ (usedInputs g).length := List.toFinset_card_le _
        _ ≤ 2 := by
          unfold usedInputs
          cases g.op <;> simp <;> omega
    omega
  · omega

lemma backStep_agree (m : ℕ) (g : Gate) (A : Finset ℕ) {w1 w2 : List Bool}
    (h1 : w1.length = m) (h2 : w2.length = m)
    (hag : ∀ i ∈ backStep m g A, w1.getD i false = w2.getD i false) :
    ∀ i ∈ A, (w1 ++ [g.op.eval (g.inputs.map fun k => w1.getD k false)]).getD i false =
             (w2 ++ [g.op.eval (g.inputs.map fun k => w2.getD k false)]).getD i false := by
  intro i hi
  by_cases him : i = m
  · subst him
    have hsub : ∀ k ∈ usedInputs g, w1.getD k false = w2.getD k false := by
      intro k hk
      apply hag
      simp [backStep, hi, hk]
    have hev := usedInputs_eval_eq g hsub
    simp only [List.getD_eq_getElem?_getD]
    rw [← h1, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    rw [h1, ← h2, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    exact hev
  · have hmem : i ∈ backStep m g A := by
      unfold backStep
      split_ifs with hm
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨him, hi⟩)
      · exact hi
    by_cases hlt : i < m
    · rw [List.getD_append _ _ _ _ (h1 ▸ hlt), List.getD_append _ _ _ _ (h2 ▸ hlt)]
      exact hag i hmem
    · have hgt1 : (w1 ++ [g.op.eval (g.inputs.map fun k => w1.getD k false)]).length ≤ i := by
        simp [h1]; omega
      have hgt2 : (w2 ++ [g.op.eval (g.inputs.map fun k => w2.getD k false)]).length ≤ i := by
        simp [h2]; omega
      rw [List.getD_eq_default _ _ hgt1, List.getD_eq_default _ _ hgt2]

def backWalk (m : ℕ) : List Gate → Finset ℕ → Finset ℕ
  | [], A => A
  | g :: gs, A => backStep m g (backWalk (m + 1) gs A)

lemma backWalk_card (m : ℕ) (gs : List Gate) (hgs : ∀ g ∈ gs, g.inputs.length ≤ 2) (A : Finset ℕ) :
    (backWalk m gs A).card ≤ A.card + (gs.filter fun g => !isNot g).length := by
  induction gs generalizing m with
  | nil => simp [backWalk]
  | cons g gs ih =>
    have hg := hgs g (List.mem_cons_self ..)
    have hrest : ∀ g' ∈ gs, g'.inputs.length ≤ 2 := fun g' hm => hgs g' (List.mem_cons_of_mem _ hm)
    have hih := ih (m + 1) hrest
    simp only [backWalk, List.filter_cons]
    cases hnot : isNot g
    · simp only [Bool.not_false, ↓reduceIte, List.length_cons]
      have hb := backStep_card_bin m g hg (backWalk (m + 1) gs A)
      omega
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact (backStep_card_not m g hnot _).trans hih

lemma backWalk_agree (m : ℕ) (gs : List Gate) (A : Finset ℕ) {w1 w2 : List Bool}
    (h1 : w1.length = m) (h2 : w2.length = m)
    (hag : ∀ i ∈ backWalk m gs A, w1.getD i false = w2.getD i false) :
    ∀ i ∈ A, (wiresFrom gs w1).getD i false = (wiresFrom gs w2).getD i false := by
  induction gs generalizing m w1 w2 with
  | nil => exact hag
  | cons g gs ih =>
    exact ih (m + 1) (by simp [h1]) (by simp [h2]) (backStep_agree m g _ h1 h2 hag)

theorem all_inputs_relevant : ∀ i : Fin 7, ∃ x : Fin 7 → Bool, target x ≠ target (Function.update x i (!x i)) := by
  decide +kernel

theorem filter_not_add_nonnot (gs : List Gate) :
    (gs.filter isNot).length + (gs.filter fun g => !isNot g).length = gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.filter_cons, List.length_cons]
    cases isNot g <;> simp <;> omega

theorem lower (t : ℕ) (h : HasCircuitSize 7 target t) : 7 ≤ t := by
  obtain ⟨C, hf, hs, he⟩ := h
  obtain ⟨gn, hgn_mem, hgn_op⟩ := has_not_gate C hf he
  have hnot_pos : 1 ≤ (C.gates.filter isNot).length := by
    have : gn ∈ C.gates.filter isNot := List.mem_filter.mpr ⟨hgn_mem, by simp [isNot, hgn_op]⟩
    exact List.length_pos_of_mem this
  let S := backWalk 7 C.gates {C.output}
  have hsub : Finset.univ.image (fun i : Fin 7 => i.val) ⊆ S := by
    intro k hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
    by_contra hni
    obtain ⟨x, hne⟩ := all_inputs_relevant i
    have hag : ∀ j ∈ S, (List.ofFn x).getD j false = (List.ofFn (Function.update x i (!x i))).getD j false := by
      intro j hj
      by_cases hlt : j < 7
      · have hne_ij : (⟨j, hlt⟩ : Fin 7) ≠ i := by
          intro heq
          apply hni
          exact (congrArg Fin.val heq) ▸ hj
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, dite_true, Option.getD_some,
          Function.update_of_ne hne_ij]
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, dite_false, Option.getD_none]
    have heq := backWalk_agree 7 C.gates {C.output} (by simp) (by simp) hag C.output (Finset.mem_singleton_self _)
    change C.eval (List.ofFn x) = C.eval (List.ofFn (Function.update x i (!x i))) at heq
    rw [he, he] at heq
    exact hne heq
  have hcard_ge : 7 ≤ S.card := by
    calc 7 = (Finset.univ : Finset (Fin 7)).card := by simp
      _ = (Finset.univ.image (fun i : Fin 7 => i.val)).card := by
        rw [Finset.card_image_of_injective _ Fin.val_injective]
      _ ≤ S.card := Finset.card_le_card hsub
  have hcard_le : S.card ≤ 1 + (C.gates.filter fun g => !isNot g).length :=
    backWalk_card 7 C.gates (fun g hg => (hf g hg).2) {C.output}
  have htot := filter_not_add_nonnot C.gates
  have hsz : C.gates.length ≤ t := hs
  omega

end PEqualNP.Outside.V_meta_93899__k7_aux

theorem PEqualNP.Outside.V_meta_93899__k7 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (116262492984309693685238785367053131775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (116262492984309693685238785367053131775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_93899__k7_aux.upper, PEqualNP.Outside.V_meta_93899__k7_aux.lower⟩
