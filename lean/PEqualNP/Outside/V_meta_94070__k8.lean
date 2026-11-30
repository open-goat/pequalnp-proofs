import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_94070__k8_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target (x : Fin 7 → Bool) : Bool :=
  (116096337593264310150982965723592619903 : ℕ).testBit (tableIndex x)

def witness : Circuit :=
  ⟨[⟨.or, [3, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [1, 8]⟩,
    ⟨.or, [2, 9]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [0, 12]⟩, ⟨.not, [13]⟩], 14⟩

theorem witness_fan : FanInTwo witness := by
  simp [FanInTwo, witness]

theorem witness_size : witness.size ≤ 8 := by
  decide

theorem witness_eval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by
  decide +kernel

theorem upper : HasCircuitSize 7 target 8 :=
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
  have hgs : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or := by
    intro g hg
    rcases (hf g hg).1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hno ⟨g, hg, h⟩).elim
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

def IsRO : ℕ → Finset ℕ → ((Fin 7 → Bool) → Bool) → Prop
  | 0, S, f => (∃ c : Bool, ∀ x, f x = c) ∨
      ∃ i : Fin 7, i.val ∈ S ∧ ((∀ x, f x = x i) ∨ (∀ x, f x = !x i))
  | k + 1, S, f => IsRO k S f ∨
      ∃ (S1 S2 : Finset ℕ) (f1 f2 : (Fin 7 → Bool) → Bool),
        S1 ∪ S2 ⊆ S ∧ Disjoint S1 S2 ∧ IsRO k S1 f1 ∧ IsRO k S2 f2 ∧
        ((∀ x, f x = (f1 x && f2 x)) ∨ (∀ x, f x = (f1 x || f2 x)) ∨
         (∀ x, f x = !(f1 x && f2 x)) ∨ (∀ x, f x = !(f1 x || f2 x)))

lemma IsRO_mono {k : ℕ} {S T : Finset ℕ} {f : (Fin 7 → Bool) → Bool}
    (hsub : S ⊆ T) (h : IsRO k S f) : IsRO k T f := by
  induction k generalizing S T f with
  | zero =>
    rcases h with hc | ⟨i, hi, hf⟩
    · exact Or.inl hc
    · exact Or.inr ⟨i, hsub hi, hf⟩
  | succ k ih =>
    rcases h with h0 | ⟨S1, S2, f1, f2, hu, hd, h1, h2, hop⟩
    · exact Or.inl (ih hsub h0)
    · exact Or.inr ⟨S1, S2, f1, f2, hu.trans hsub, hd, h1, h2, hop⟩

lemma IsRO_not {k : ℕ} {S : Finset ℕ} {f : (Fin 7 → Bool) → Bool}
    (h : IsRO k S f) : IsRO k S (fun x => !f x) := by
  induction k generalizing S f with
  | zero =>
    rcases h with ⟨c, hc⟩ | ⟨i, hi, hf | hf⟩
    · exact Or.inl ⟨!c, fun x => by simp [hc x]⟩
    · exact Or.inr ⟨i, hi, Or.inr fun x => by simp [hf x]⟩
    · exact Or.inr ⟨i, hi, Or.inl fun x => by simp [hf x]⟩
  | succ k ih =>
    rcases h with h0 | ⟨S1, S2, f1, f2, hu, hd, h1, h2, hop⟩
    · exact Or.inl (ih h0)
    · refine Or.inr ⟨S1, S2, f1, f2, hu, hd, h1, h2, ?_⟩
      rcases hop with h' | h' | h' | h'
      · exact Or.inr (Or.inr (Or.inl fun x => by simp [h' x]))
      · exact Or.inr (Or.inr (Or.inr fun x => by simp [h' x]))
      · exact Or.inl fun x => by simp [h' x]
      · exact Or.inr (Or.inl fun x => by simp [h' x])

lemma IsRO_depends {k : ℕ} {S : Finset ℕ} {f : (Fin 7 → Bool) → Bool}
    (h : IsRO k S f) {x y : Fin 7 → Bool} (hxy : ∀ i : Fin 7, i.val ∈ S → x i = y i) :
    f x = f y := by
  induction k generalizing S f with
  | zero =>
    rcases h with ⟨c, hc⟩ | ⟨i, hi, hf | hf⟩
    · rw [hc, hc]
    · rw [hf, hf, hxy i hi]
    · rw [hf, hf, hxy i hi]
  | succ k ih =>
    rcases h with h0 | ⟨S1, S2, f1, f2, hu, _, h1, h2, hop⟩
    · exact ih h0 hxy
    · have e1 : f1 x = f1 y := ih h1 (fun i hi => hxy i (hu (Finset.mem_union_left _ hi)))
      have e2 : f2 x = f2 y := ih h2 (fun i hi => hxy i (hu (Finset.mem_union_right _ hi)))
      rcases hop with h' | h' | h' | h' <;> simp [h', e1, e2]

lemma getD_append_ne {l : List Bool} {v : Bool} {i : ℕ} (hne : i ≠ l.length) :
    (l ++ [v]).getD i false = l.getD i false := by
  by_cases hlt : i < l.length
  · exact List.getD_append _ _ _ _ hlt
  · have h1 : (l ++ [v]).length ≤ i := by simp; omega
    have h2 : l.length ≤ i := by omega
    rw [List.getD_eq_default _ _ h1, List.getD_eq_default _ _ h2]

lemma getD_append_eq {l : List Bool} {v : Bool} :
    (l ++ [v]).getD l.length false = v := by
  simp [List.getD_eq_getElem?_getD]

lemma tight_step_RO (m k : ℕ) (g : Gate)
    (hg_op : g.op = .and ∨ g.op = .or ∨ g.op = .not) (hg_len : g.inputs.length ≤ 2)
    (A : Finset ℕ) (ws : (Fin 7 → Bool) → List Bool) (hlen : ∀ x, (ws x).length = m)
    (S : ℕ → Finset ℕ)
    (hdisj : ∀ u ∈ backStep m g A, ∀ v ∈ backStep m g A, u ≠ v → Disjoint (S u) (S v))
    (hro : ∀ w ∈ backStep m g A, IsRO k (S w) (fun x => (ws x).getD w false))
    (htight : (backStep m g A).card = A.card + if !isNot g then 1 else 0) :
    ∃ S' : ℕ → Finset ℕ,
      (∀ u ∈ A, ∀ v ∈ A, u ≠ v → Disjoint (S' u) (S' v)) ∧
      (∀ w ∈ A, IsRO (k + 1) (S' w) (fun x => (ws x ++ [g.op.eval (g.inputs.map fun i => (ws x).getD i false)]).getD w false)) := by
  by_cases hnot : isNot g = true
  · have hop : g.op = .not := by unfold isNot at hnot; cases h : g.op <;> simp [h] at hnot ⊢
    by_cases hm : m ∈ A
    · have hcard : ((A.erase m) ∪ (usedInputs g).toFinset).card = A.card := by
        simpa [backStep, hm, hnot] using htight
      have her : (A.erase m).card + 1 = A.card := Finset.card_erase_add_one hm
      have hu_le : (usedInputs g).toFinset.card ≤ 1 :=
        (List.toFinset_card_le _).trans (by simp [usedInputs, hop])
      have hu_union := Finset.card_union_add_card_inter (A.erase m) (usedInputs g).toFinset
      have hu_eq : (usedInputs g).toFinset.card = 1 := by omega
      have hinter : ((A.erase m) ∩ (usedInputs g).toFinset).card = 0 := by omega
      obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hu_eq
      have ha_in : a ∈ usedInputs g := by
        have : a ∈ (usedInputs g).toFinset := by rw [ha_eq]; simp
        exact List.mem_toFinset.mp this
      have ha_not_er : a ∉ A.erase m := by
        intro hmem
        have : a ∈ (A.erase m) ∩ (usedInputs g).toFinset :=
          Finset.mem_inter.mpr ⟨hmem, by rw [ha_eq]; simp⟩
        have := Finset.card_pos.mpr ⟨a, this⟩
        omega
      have ha_bs : a ∈ backStep m g A := by simp [backStep, hm, ha_eq]
      have hhead : g.inputs.headD 0 = a ∧ g.inputs ≠ [] := by
        unfold usedInputs at ha_in
        rw [hop] at ha_in
        cases hin : g.inputs with
        | nil => simp [hin] at ha_in
        | cons x xs =>
          simp [hin] at ha_in
          exact ⟨ha_in.symm, by simp⟩
      refine ⟨fun w => if w = m then S a else S w, ?_, ?_⟩
      · intro u hu v hv huv
        have hmem_bs : ∀ w ∈ A, w ≠ m → w ∈ backStep m g A := fun w hw hwm => by
          simp [backStep, hm, Finset.mem_erase.mpr ⟨hwm, hw⟩]
        by_cases hum : u = m
        · subst hum
          have hvm : v ≠ u := Ne.symm huv
          simp only [↓reduceIte, hvm]
          exact hdisj a ha_bs v (hmem_bs v hv hvm) (fun he => ha_not_er (he ▸ Finset.mem_erase.mpr ⟨hvm, hv⟩))
        · by_cases hvm : v = m
          · subst hvm
            simp only [hum, ↓reduceIte]
            exact hdisj u (hmem_bs u hu hum) a ha_bs (fun he => ha_not_er (he ▸ Finset.mem_erase.mpr ⟨hum, hu⟩))
          · simp only [hum, hvm, ↓reduceIte]
            exact hdisj u (hmem_bs u hu hum) v (hmem_bs v hv hvm) huv
      · intro w hw
        by_cases hwm : w = m
        · subst hwm
          simp only [↓reduceIte]
          have hfn : (fun x => (ws x ++ [g.op.eval (g.inputs.map fun i => (ws x).getD i false)]).getD w false) =
                     (fun x => !(ws x).getD a false) := by
            funext x
            rw [← hlen x, getD_append_eq, hop]
            cases hin : g.inputs with
            | nil => exact (hhead.2 hin).elim
            | cons y ys =>
              have hy : y = a := by simpa [hin] using hhead.1
              simp [GateOp.eval, hy]
          rw [hfn]
          exact Or.inl (IsRO_not (hro a ha_bs))
        · simp only [hwm, ↓reduceIte]
          have hfn : (fun x => (ws x ++ [g.op.eval (g.inputs.map fun i => (ws x).getD i false)]).getD w false) =
                     (fun x => (ws x).getD w false) := by
            funext x; exact getD_append_ne (by rw [hlen x]; exact hwm)
          rw [hfn]
          have hw_bs : w ∈ backStep m g A := by simp [backStep, hm, Finset.mem_erase.mpr ⟨hwm, hw⟩]
          exact Or.inl (hro w hw_bs)
    · refine ⟨S, ?_, ?_⟩
      · simpa [backStep, hm] using hdisj
      · intro w hw
        have hwm : w ≠ m := fun he => hm (he ▸ hw)
        have hfn : (fun x => (ws x ++ [g.op.eval (g.inputs.map fun i => (ws x).getD i false)]).getD w false) =
                   (fun x => (ws x).getD w false) := by
          funext x; exact getD_append_ne (by rw [hlen x]; exact hwm)
        rw [hfn]
        exact Or.inl (hro w (by simpa [backStep, hm] using hw))
  · have hnotf : isNot g = false := Bool.eq_false_iff.mpr hnot
    have hop : g.op = .and ∨ g.op = .or := by
      rcases hg_op with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · simp [isNot, h] at hnotf
    have hm : m ∈ A := by
      by_contra hnm
      simp [backStep, hnm, hnotf] at htight
    have hcard : ((A.erase m) ∪ (usedInputs g).toFinset).card = A.card + 1 := by
      simpa [backStep, hm, hnotf] using htight
    have her : (A.erase m).card + 1 = A.card := Finset.card_erase_add_one hm
    have hu_used : usedInputs g = g.inputs := by
      unfold usedInputs; rcases hop with h | h <;> simp [h]
    have hu_le : g.inputs.toFinset.card ≤ 2 := (List.toFinset_card_le _).trans hg_len
    have hu_union := Finset.card_union_add_card_inter (A.erase m) (usedInputs g).toFinset
    rw [hu_used] at hcard hu_union
    have hu_eq : g.inputs.toFinset.card = 2 := by omega
    have hinter : ((A.erase m) ∩ g.inputs.toFinset).card = 0 := by omega
    have hlen2 : g.inputs.length = 2 := by
      have := List.toFinset_card_le g.inputs; omega
    obtain ⟨a, b, hab_eq⟩ : ∃ a b, g.inputs = [a, b] := by
      cases hin : g.inputs with
      | nil => simp [hin] at hlen2
      | cons x xs =>
        cases hxs : xs with
        | nil => simp [hin, hxs] at hlen2
        | cons y ys =>
          cases hys : ys with
          | nil => exact ⟨x, y, rfl⟩
          | cons z zs => simp [hin, hxs, hys] at hlen2
    have hab_ne : a ≠ b := by
      intro he; subst he; simp [hab_eq] at hu_eq
    have ha_not_er : a ∉ A.erase m := by
      intro hmem
      have : a ∈ (A.erase m) ∩ g.inputs.toFinset := Finset.mem_inter.mpr ⟨hmem, by simp [hab_eq]⟩
      have := Finset.card_pos.mpr ⟨a, this⟩
      omega
    have hb_not_er : b ∉ A.erase m := by
      intro hmem
      have : b ∈ (A.erase m) ∩ g.inputs.toFinset := Finset.mem_inter.mpr ⟨hmem, by simp [hab_eq]⟩
      have := Finset.card_pos.mpr ⟨b, this⟩
      omega
    have ha_bs : a ∈ backStep m g A := by simp [backStep, hm, hu_used, hab_eq]
    have hb_bs : b ∈ backStep m g A := by simp [backStep, hm, hu_used, hab_eq]
    have hmem_bs : ∀ w ∈ A, w ≠ m → w ∈ backStep m g A := fun w hw hwm => by
      simp [backStep, hm, Finset.mem_erase.mpr ⟨hwm, hw⟩]
    refine ⟨fun w => if w = m then S a ∪ S b else S w, ?_, ?_⟩
    · intro u hu v hv huv
      by_cases hum : u = m
      · subst hum
        have hvm : v ≠ u := Ne.symm huv
        simp only [↓reduceIte, hvm]
        exact Finset.disjoint_union_left.mpr
          ⟨hdisj a ha_bs v (hmem_bs v hv hvm) (fun he => ha_not_er (he ▸ Finset.mem_erase.mpr ⟨hvm, hv⟩)),
           hdisj b hb_bs v (hmem_bs v hv hvm) (fun he => hb_not_er (he ▸ Finset.mem_erase.mpr ⟨hvm, hv⟩))⟩
      · by_cases hvm : v = m
        · subst hvm
          simp only [hum, ↓reduceIte]
          exact Finset.disjoint_union_right.mpr
            ⟨hdisj u (hmem_bs u hu hum) a ha_bs (fun he => ha_not_er (he ▸ Finset.mem_erase.mpr ⟨hum, hu⟩)),
             hdisj u (hmem_bs u hu hum) b hb_bs (fun he => hb_not_er (he ▸ Finset.mem_erase.mpr ⟨hum, hu⟩))⟩
        · simp only [hum, hvm, ↓reduceIte]
          exact hdisj u (hmem_bs u hu hum) v (hmem_bs v hv hvm) huv
    · intro w hw
      by_cases hwm : w = m
      · subst hwm
        simp only [↓reduceIte]
        refine Or.inr ⟨S a, S b, fun x => (ws x).getD a false, fun x => (ws x).getD b false,
          Finset.Subset.refl _, hdisj a ha_bs b hb_bs hab_ne, hro a ha_bs, hro b hb_bs, ?_⟩
        rcases hop with h | h
        · left; intro x; dsimp only; rw [← hlen x, getD_append_eq, h, hab_eq]; simp [GateOp.eval]
        · right; left; intro x; dsimp only; rw [← hlen x, getD_append_eq, h, hab_eq]; simp [GateOp.eval]
      · simp only [hwm, ↓reduceIte]
        have hfn : (fun x => (ws x ++ [g.op.eval (g.inputs.map fun i => (ws x).getD i false)]).getD w false) =
                   (fun x => (ws x).getD w false) := by
          funext x; exact getD_append_ne (by rw [hlen x]; exact hwm)
        rw [hfn]
        exact Or.inl (hro w (hmem_bs w hw hwm))

lemma tight_walk_RO (m k : ℕ) (gs : List Gate)
    (hgs : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (A : Finset ℕ) (ws : (Fin 7 → Bool) → List Bool) (hlen : ∀ x, (ws x).length = m)
    (S : ℕ → Finset ℕ)
    (hdisj : ∀ u ∈ backWalk m gs A, ∀ v ∈ backWalk m gs A, u ≠ v → Disjoint (S u) (S v))
    (hro : ∀ w ∈ backWalk m gs A, IsRO k (S w) (fun x => (ws x).getD w false))
    (htight : (backWalk m gs A).card = A.card + (gs.filter fun g => !isNot g).length) :
    ∃ S' : ℕ → Finset ℕ,
      ∀ w ∈ A, IsRO (k + gs.length) (S' w) (fun x => (wiresFrom gs (ws x)).getD w false) := by
  induction gs generalizing m k ws S with
  | nil =>
    exact ⟨S, fun w hw => hro w hw⟩
  | cons g gs ih =>
    have hg := hgs g (List.mem_cons_self ..)
    have hrest : ∀ g' ∈ gs, (g'.op = .and ∨ g'.op = .or ∨ g'.op = .not) ∧ g'.inputs.length ≤ 2 :=
      fun g' hm => hgs g' (List.mem_cons_of_mem _ hm)
    let A1 := backWalk (m + 1) gs A
    have h1 : A1.card ≤ A.card + (gs.filter fun g => !isNot g).length :=
      backWalk_card (m + 1) gs (fun g' hm => (hrest g' hm).2) A
    have h2 : (backStep m g A1).card ≤ A1.card + if !isNot g then 1 else 0 := by
      cases hn : isNot g
      · simpa [hn] using backStep_card_bin m g hg.2 A1
      · simpa [hn] using backStep_card_not m g hn A1
    have hfilt : ((g :: gs).filter fun g => !isNot g).length =
        (if !isNot g then 1 else 0) + (gs.filter fun g => !isNot g).length := by
      simp only [List.filter_cons]
      cases isNot g <;> simp <;> omega
    have ht_step : (backStep m g A1).card = A1.card + if !isNot g then 1 else 0 := by
      change (backStep m g A1).card = _ at htight; omega
    have ht_rest : A1.card = A.card + (gs.filter fun g => !isNot g).length := by
      change (backStep m g A1).card = _ at htight; omega
    obtain ⟨S1, hdisj1, hro1⟩ :=
      tight_step_RO m k g hg.1 hg.2 A1 ws hlen S hdisj hro ht_step
    obtain ⟨S', hro'⟩ := ih (m + 1) (k + 1) hrest
      (fun x => ws x ++ [g.op.eval (g.inputs.map fun i => (ws x).getD i false)])
      (fun x => by simp [hlen x]) S1 hdisj1 hro1 ht_rest
    refine ⟨S', fun w hw => ?_⟩
    have hadd : k + 1 + gs.length = k + (g :: gs).length := by simp; omega
    rw [← hadd]
    exact hro' w hw

def emb4 (y : Fin 4 → Bool) : Fin 7 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => y 0
  | ⟨2, _⟩ => y 1
  | ⟨3, _⟩ => y 2
  | ⟨4, _⟩ => false
  | ⟨5, _⟩ => y 3
  | ⟨6, _⟩ => true

def freeIdx : Fin 4 → Fin 7
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨3, _⟩ => ⟨5, by decide⟩

def mix4 (T : Fin 4 → Bool) (x y : Fin 4 → Bool) : Fin 4 → Bool :=
  fun i => if T i then x i else y i

def isConst4 (h : (Fin 4 → Bool) → Bool) : Prop :=
  ∀ x1 x2 : Fin 4 → Bool, h x1 = h x2

def oneSideDecomp (h : (Fin 4 → Bool) → Bool) (T : Fin 4 → Bool) : Prop :=
  ∀ y1 y2 : Fin 4 → Bool,
    (∀ x : Fin 4 → Bool, h (mix4 T x y1) = h (mix4 T x y2)) ∨
    isConst4 (fun x => h (mix4 T x y1)) ∨
    isConst4 (fun x => h (mix4 T x y2))

def Decomp4 (h : (Fin 4 → Bool) → Bool) : Prop :=
  ∃ T : Fin 4 → Bool, (∃ i, T i = true) ∧ (∃ i, T i = false) ∧
    oneSideDecomp h T ∧ oneSideDecomp h (fun i => !T i)

lemma op_decomp {f1 f2 : (Fin 4 → Bool) → Bool} {T : Fin 4 → Bool}
    (h1 : ∀ x y : Fin 4 → Bool, (∀ i, T i = true → x i = y i) → f1 x = f1 y)
    (h2 : ∀ x y : Fin 4 → Bool, (∀ i, T i = false → x i = y i) → f2 x = f2 y)
    (op : Bool → Bool → Bool)
    (habsorb : ∃ c : Bool, ∀ a, op a c = op false c) :
    oneSideDecomp (fun z => op (f1 z) (f2 z)) T := by
  intro y1 y2
  have hf1 : ∀ x y, f1 (mix4 T x y) = f1 x := fun x y => h1 _ _ (fun i hi => by simp [mix4, hi])
  have hf2 : ∀ x y, f2 (mix4 T x y) = f2 y := fun x y => h2 _ _ (fun i hi => by simp [mix4, hi])
  by_cases heq : f2 y1 = f2 y2
  · left; intro x; dsimp only; rw [hf1, hf1, hf2, hf2, heq]
  · obtain ⟨c, hc⟩ := habsorb
    have hcases : f2 y1 = c ∨ f2 y2 = c := by
      cases h1' : f2 y1 <;> cases h2' : f2 y2 <;> cases c <;> simp_all
    rcases hcases with h1c | h2c
    · right; left; intro x1 x2; dsimp only; rw [hf1, hf1, hf2, hf2, h1c, hc (f1 x1), hc (f1 x2)]
    · right; right; intro x1 x2; dsimp only; rw [hf1, hf1, hf2, hf2, h2c, hc (f1 x1), hc (f1 x2)]

lemma IsRO_decomp4 {k : ℕ} {S : Finset ℕ} {f : (Fin 7 → Bool) → Bool}
    (hro : IsRO k S f)
    (hrel : ∀ j : Fin 4, ∃ y : Fin 4 → Bool, f (emb4 y) ≠ f (emb4 (Function.update y j (!y j)))) :
    Decomp4 (fun y => f (emb4 y)) := by
  induction k generalizing S f with
  | zero =>
    rcases hro with ⟨c, hc⟩ | ⟨i, _, hf | hf⟩
    · obtain ⟨y, hne⟩ := hrel 0
      exact (hne (by rw [hc, hc])).elim
    · have h0 : ∃ j : Fin 4, freeIdx j ≠ i := by
        fin_cases i <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩
      obtain ⟨j, hji⟩ := h0
      obtain ⟨y, hne⟩ := hrel j
      have hemb : emb4 (Function.update y j (!y j)) i = emb4 y i := by
        fin_cases j <;> fin_cases i <;> simp_all [emb4, freeIdx]
      exact (hne (by rw [hf, hf, hemb])).elim
    · have h0 : ∃ j : Fin 4, freeIdx j ≠ i := by
        fin_cases i <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩
      obtain ⟨j, hji⟩ := h0
      obtain ⟨y, hne⟩ := hrel j
      have hemb : emb4 (Function.update y j (!y j)) i = emb4 y i := by
        fin_cases j <;> fin_cases i <;> simp_all [emb4, freeIdx]
      exact (hne (by rw [hf, hf, hemb])).elim
  | succ k ih =>
    rcases hro with h0 | ⟨S1, S2, f1, f2, _, hd, h1, h2, hop⟩
    · exact ih h0 hrel
    · let T1 : Finset (Fin 4) := Finset.univ.filter fun j => (freeIdx j).val ∈ S1
      let T2 : Finset (Fin 4) := Finset.univ.filter fun j => (freeIdx j).val ∈ S2
      have hdisjT : Disjoint T1 T2 := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        exact Finset.disjoint_left.mp hd (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj2).2
      have hf1_dep : ∀ x y : Fin 4 → Bool, (∀ j ∈ T1, x j = y j) → f1 (emb4 x) = f1 (emb4 y) := by
        intro x y hxy
        apply IsRO_depends h1
        intro i hi
        fin_cases i
        · rfl
        · exact hxy 0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        · exact hxy 1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        · exact hxy 2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        · rfl
        · exact hxy 3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        · rfl
      have hf2_dep : ∀ x y : Fin 4 → Bool, (∀ j ∈ T1ᶜ, x j = y j) → f2 (emb4 x) = f2 (emb4 y) := by
        intro x y hxy
        apply IsRO_depends h2
        intro i hi
        fin_cases i
        · rfl
        · exact hxy 0 (Finset.mem_compl.mpr fun hm => Finset.disjoint_left.mp hd (Finset.mem_filter.mp hm).2 hi)
        · exact hxy 1 (Finset.mem_compl.mpr fun hm => Finset.disjoint_left.mp hd (Finset.mem_filter.mp hm).2 hi)
        · exact hxy 2 (Finset.mem_compl.mpr fun hm => Finset.disjoint_left.mp hd (Finset.mem_filter.mp hm).2 hi)
        · rfl
        · exact hxy 3 (Finset.mem_compl.mpr fun hm => Finset.disjoint_left.mp hd (Finset.mem_filter.mp hm).2 hi)
        · rfl
      by_cases hT1_emp : T1 = ∅
      · have hc1 : ∀ y : Fin 4 → Bool, f1 (emb4 y) = f1 (emb4 fun _ => false) :=
          fun y => hf1_dep y _ (by simp [hT1_emp])
        let c := f1 (emb4 fun _ => false)
        rcases hop with h' | h' | h' | h'
        · cases hc : c
          · obtain ⟨y, hne⟩ := hrel 0
            exact (hne (by simp [h', hc1, c, hc])).elim
          · have heq : ∀ y, f (emb4 y) = f2 (emb4 y) := fun y => by simp [h', hc1, c, hc]
            simpa only [heq] using ih h2 (by simpa only [heq] using hrel)
        · cases hc : c
          · have heq : ∀ y, f (emb4 y) = f2 (emb4 y) := fun y => by simp [h', hc1, c, hc]
            simpa only [heq] using ih h2 (by simpa only [heq] using hrel)
          · obtain ⟨y, hne⟩ := hrel 0
            exact (hne (by simp [h', hc1, c, hc])).elim
        · cases hc : c
          · obtain ⟨y, hne⟩ := hrel 0
            exact (hne (by simp [h', hc1, c, hc])).elim
          · have heq : ∀ y, f (emb4 y) = !f2 (emb4 y) := fun y => by simp [h', hc1, c, hc]
            simpa only [heq] using ih (IsRO_not h2) (by simpa only [heq] using hrel)
        · cases hc : c
          · have heq : ∀ y, f (emb4 y) = !f2 (emb4 y) := fun y => by simp [h', hc1, c, hc]
            simpa only [heq] using ih (IsRO_not h2) (by simpa only [heq] using hrel)
          · obtain ⟨y, hne⟩ := hrel 0
            exact (hne (by simp [h', hc1, c, hc])).elim
      · by_cases hT1_univ : T1 = Finset.univ
        · have hc2 : ∀ y : Fin 4 → Bool, f2 (emb4 y) = f2 (emb4 fun _ => false) :=
            fun y => hf2_dep y _ (by simp [hT1_univ])
          let c := f2 (emb4 fun _ => false)
          rcases hop with h' | h' | h' | h'
          · cases hc : c
            · obtain ⟨y, hne⟩ := hrel 0
              exact (hne (by simp [h', hc2, c, hc])).elim
            · have heq : ∀ y, f (emb4 y) = f1 (emb4 y) := fun y => by simp [h', hc2, c, hc]
              simpa only [heq] using ih h1 (by simpa only [heq] using hrel)
          · cases hc : c
            · have heq : ∀ y, f (emb4 y) = f1 (emb4 y) := fun y => by simp [h', hc2, c, hc]
              simpa only [heq] using ih h1 (by simpa only [heq] using hrel)
            · obtain ⟨y, hne⟩ := hrel 0
              exact (hne (by simp [h', hc2, c, hc])).elim
          · cases hc : c
            · obtain ⟨y, hne⟩ := hrel 0
              exact (hne (by simp [h', hc2, c, hc])).elim
            · have heq : ∀ y, f (emb4 y) = !f1 (emb4 y) := fun y => by simp [h', hc2, c, hc]
              simpa only [heq] using ih (IsRO_not h1) (by simpa only [heq] using hrel)
          · cases hc : c
            · have heq : ∀ y, f (emb4 y) = !f1 (emb4 y) := fun y => by simp [h', hc2, c, hc]
              simpa only [heq] using ih (IsRO_not h1) (by simpa only [heq] using hrel)
            · obtain ⟨y, hne⟩ := hrel 0
              exact (hne (by simp [h', hc2, c, hc])).elim
        · let Tfn : Fin 4 → Bool := fun j => decide (j ∈ T1)
          have hTfn_t : ∃ i, Tfn i = true := by
            obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hT1_emp
            exact ⟨i, by simp [Tfn, hi]⟩
          have hTfn_f : ∃ i, Tfn i = false := by
            by_contra h
            apply hT1_univ
            ext i
            simp only [Finset.mem_univ, iff_true]
            by_contra hni
            exact h ⟨i, by simp [Tfn, hni]⟩
          have hf1_dep' : ∀ x y : Fin 4 → Bool, (∀ j, Tfn j = true → x j = y j) → f1 (emb4 x) = f1 (emb4 y) :=
            fun x y hxy => hf1_dep x y (fun j hj => hxy j (by simp [Tfn, hj]))
          have hf2_dep' : ∀ x y : Fin 4 → Bool, (∀ j, Tfn j = false → x j = y j) → f2 (emb4 x) = f2 (emb4 y) :=
            fun x y hxy => hf2_dep x y (fun j hj => hxy j (by simp [Tfn, Finset.mem_compl.mp hj]))
          have hf2_dep'' : ∀ x y : Fin 4 → Bool, (∀ j, (!Tfn j) = true → x j = y j) → f2 (emb4 x) = f2 (emb4 y) :=
            fun x y hxy => hf2_dep' x y (fun j hj => hxy j (by simp [hj]))
          have hf1_dep'' : ∀ x y : Fin 4 → Bool, (∀ j, (!Tfn j) = false → x j = y j) → f1 (emb4 x) = f1 (emb4 y) :=
            fun x y hxy => hf1_dep' x y (fun j hj => hxy j (by simp [hj]))
          refine ⟨Tfn, hTfn_t, hTfn_f, ?_, ?_⟩
          · rcases hop with h' | h' | h' | h'
            · have heq : (fun y => f (emb4 y)) = (fun y => f1 (emb4 y) && f2 (emb4 y)) := funext fun y => h' (emb4 y)
              rw [heq]; exact op_decomp hf1_dep' hf2_dep' (· && ·) ⟨false, fun a => by simp⟩
            · have heq : (fun y => f (emb4 y)) = (fun y => f1 (emb4 y) || f2 (emb4 y)) := funext fun y => h' (emb4 y)
              rw [heq]; exact op_decomp hf1_dep' hf2_dep' (· || ·) ⟨true, fun a => by simp⟩
            · have heq : (fun y => f (emb4 y)) = (fun y => !(f1 (emb4 y) && f2 (emb4 y))) := funext fun y => h' (emb4 y)
              rw [heq]; exact op_decomp hf1_dep' hf2_dep' (fun a b => !(a && b)) ⟨false, fun a => by simp⟩
            · have heq : (fun y => f (emb4 y)) = (fun y => !(f1 (emb4 y) || f2 (emb4 y))) := funext fun y => h' (emb4 y)
              rw [heq]; exact op_decomp hf1_dep' hf2_dep' (fun a b => !(a || b)) ⟨true, fun a => by simp⟩
          · rcases hop with h' | h' | h' | h'
            · have heq : (fun y => f (emb4 y)) = (fun y => f2 (emb4 y) && f1 (emb4 y)) :=
                funext fun y => by rw [h', Bool.and_comm]
              rw [heq]; exact op_decomp hf2_dep'' hf1_dep'' (· && ·) ⟨false, fun a => by simp⟩
            · have heq : (fun y => f (emb4 y)) = (fun y => f2 (emb4 y) || f1 (emb4 y)) :=
                funext fun y => by rw [h', Bool.or_comm]
              rw [heq]; exact op_decomp hf2_dep'' hf1_dep'' (· || ·) ⟨true, fun a => by simp⟩
            · have heq : (fun y => f (emb4 y)) = (fun y => !(f2 (emb4 y) && f1 (emb4 y))) :=
                funext fun y => by rw [h', Bool.and_comm]
              rw [heq]; exact op_decomp hf2_dep'' hf1_dep'' (fun a b => !(a && b)) ⟨false, fun a => by simp⟩
            · have heq : (fun y => f (emb4 y)) = (fun y => !(f2 (emb4 y) || f1 (emb4 y))) :=
                funext fun y => by rw [h', Bool.or_comm]
              rw [heq]; exact op_decomp hf2_dep'' hf1_dep'' (fun a b => !(a || b)) ⟨true, fun a => by simp⟩

theorem target_emb4_rel : ∀ j : Fin 4, ∃ y : Fin 4 → Bool, target (emb4 y) ≠ target (emb4 (Function.update y j (!y j))) := by
  decide +kernel

def bits4 (n : ℕ) : Fin 4 → Bool := fun i => n.testBit i.val

def fin4ToNat (f : Fin 4 → Bool) : ℕ :=
  (if f 0 then 1 else 0) + (if f 1 then 2 else 0) + (if f 2 then 4 else 0) + (if f 3 then 8 else 0)

lemma fin4ToNat_lt (f : Fin 4 → Bool) : fin4ToNat f < 16 := by
  unfold fin4ToNat
  split_ifs <;> omega

lemma bits4_fin4ToNat (f : Fin 4 → Bool) : bits4 (fin4ToNat f) = f := by
  funext i
  fin_cases i <;> (dsimp [bits4, fin4ToNat]; cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> decide)

lemma fin4ToNat_ne_zero (f : Fin 4 → Bool) (i : Fin 4) (hi : f i = true) : fin4ToNat f ≠ 0 := by
  fin_cases i <;> (dsimp at hi; unfold fin4ToNat; cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> cases h3 : f 3 <;> simp_all)

lemma fin4ToNat_ne_fifteen (f : Fin 4 → Bool) (i : Fin 4) (hi : f i = false) : fin4ToNat f ≠ 15 := by
  fin_cases i <;> (dsimp at hi; unfold fin4ToNat; cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> cases h3 : f 3 <;> simp_all)

lemma not_oneSide_wit {h : (Fin 4 → Bool) → Bool} {U : Fin 4 → Bool}
    (y1 y2 xd xa1 xa2 xb1 xb2 : ℕ)
    (hdiff : h (mix4 U (bits4 xd) (bits4 y1)) ≠ h (mix4 U (bits4 xd) (bits4 y2)))
    (hnc1 : h (mix4 U (bits4 xa1) (bits4 y1)) ≠ h (mix4 U (bits4 xa2) (bits4 y1)))
    (hnc2 : h (mix4 U (bits4 xb1) (bits4 y2)) ≠ h (mix4 U (bits4 xb2) (bits4 y2))) :
    ¬ oneSideDecomp h U := by
  intro hd
  rcases hd (bits4 y1) (bits4 y2) with heq | hc1 | hc2
  · exact hdiff (heq (bits4 xd))
  · exact hnc1 (hc1 (bits4 xa1) (bits4 xa2))
  · exact hnc2 (hc2 (bits4 xb1) (bits4 xb2))

theorem target_emb4_not_decomp : ¬ Decomp4 (fun y => target (emb4 y)) := by
  rintro ⟨T, ⟨i1, hi1⟩, ⟨i2, hi2⟩, hd1, hd2⟩
  have hlt : fin4ToNat T < 16 := fin4ToNat_lt T
  have h0 : fin4ToNat T ≠ 0 := fin4ToNat_ne_zero T i1 hi1
  have h15 : fin4ToNat T ≠ 15 := fin4ToNat_ne_fifteen T i2 hi2
  have hT : T = bits4 (fin4ToNat T) := (bits4_fin4ToNat T).symm
  rw [hT] at hd1 hd2
  generalize hn : fin4ToNat T = n at hlt h0 h15 hd1 hd2
  match n with
  | 0 => exact h0 rfl
  | 1 => exact not_oneSide_wit 0 1 2 10 0 2 0 (by decide) (by decide) (by decide) hd2
  | 2 => exact not_oneSide_wit 0 2 1 5 0 1 0 (by decide) (by decide) (by decide) hd2
  | 3 => exact not_oneSide_wit 0 4 1 3 0 1 0 (by decide) (by decide) (by decide) hd1
  | 4 => exact not_oneSide_wit 0 4 1 3 0 1 0 (by decide) (by decide) (by decide) hd2
  | 5 => exact not_oneSide_wit 0 2 1 5 0 1 0 (by decide) (by decide) (by decide) hd1
  | 6 => exact not_oneSide_wit 1 8 4 2 0 2 0 (by decide) (by decide) (by decide) hd1
  | 7 => exact not_oneSide_wit 0 8 2 3 0 2 0 (by decide) (by decide) (by decide) hd1
  | 8 => exact not_oneSide_wit 0 8 2 3 0 2 0 (by decide) (by decide) (by decide) hd2
  | 9 => exact not_oneSide_wit 2 4 8 1 0 1 0 (by decide) (by decide) (by decide) hd1
  | 10 => exact not_oneSide_wit 0 1 2 10 0 2 0 (by decide) (by decide) (by decide) hd1
  | 11 => exact not_oneSide_wit 0 4 1 3 0 1 0 (by decide) (by decide) (by decide) hd1
  | 12 => exact not_oneSide_wit 1 2 4 4 0 8 0 (by decide) (by decide) (by decide) hd1
  | 13 => exact not_oneSide_wit 0 2 1 5 0 1 0 (by decide) (by decide) (by decide) hd1
  | 14 => exact not_oneSide_wit 0 1 2 10 0 2 0 (by decide) (by decide) (by decide) hd1
  | 15 => exact h15 rfl
  | _ + 16 => omega

theorem lower (t : ℕ) (h : HasCircuitSize 7 target t) : 8 ≤ t := by
  by_contra hlt
  have ht : t ≤ 7 := by omega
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
      by_cases hlt7 : j < 7
      · have hne_ij : (⟨j, hlt7⟩ : Fin 7) ≠ i := by
          intro heq; apply hni; exact (congrArg Fin.val heq) ▸ hj
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt7, dite_true, Option.getD_some,
          Function.update_of_ne hne_ij]
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt7, dite_false, Option.getD_none]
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
  have hsz : C.gates.length ≤ 7 := hs.trans ht
  have htight : S.card = ({C.output} : Finset ℕ).card + (C.gates.filter fun g => !isNot g).length := by
    simp only [Finset.card_singleton]; omega
  have hgs : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    obtain ⟨hop, hlen⟩ := hf g hg
    exact ⟨by simpa using hop, hlen⟩
  let S0 : ℕ → Finset ℕ := fun w => if w < 7 then {w} else ∅
  have hdisj0 : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Disjoint (S0 u) (S0 v) := by
    intro u _ v _ huv
    dsimp [S0]
    split_ifs <;> simp [huv]
  have hro0 : ∀ w ∈ S, IsRO 0 (S0 w) (fun x => (List.ofFn x).getD w false) := by
    intro w _
    by_cases hw : w < 7
    · right
      refine ⟨⟨w, hw⟩, by simp [S0, hw], Or.inl fun x => ?_⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hw, dite_true, Option.getD_some]
    · left
      refine ⟨false, fun x => ?_⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hw, dite_false, Option.getD_none]
  obtain ⟨S', hro'⟩ := tight_walk_RO 7 0 C.gates hgs {C.output} (fun x => List.ofFn x) (fun x => by simp) S0 hdisj0 hro0 htight
  have hro_target : IsRO (0 + C.gates.length) (S' C.output) target := by
    have h1 := hro' C.output (Finset.mem_singleton_self _)
    have hfun : (fun x : Fin 7 → Bool => (wiresFrom C.gates (List.ofFn x)).getD C.output false) = target :=
      funext he
    rwa [hfun] at h1
  exact target_emb4_not_decomp (IsRO_decomp4 hro_target target_emb4_rel)

end PEqualNP.Outside.V_meta_94070__k8_aux

theorem PEqualNP.Outside.V_meta_94070__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (116096337593264310150982965723592619903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (116096337593264310150982965723592619903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_94070__k8_aux.upper, PEqualNP.Outside.V_meta_94070__k8_aux.lower⟩
