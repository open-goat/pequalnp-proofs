import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115631_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def bit (w : List Bool) (i : ℕ) : Bool := w.getD i false

private def value (w : List Bool) (g : Gate) : Bool :=
  g.op.eval (g.inputs.map (bit w))

-- A wire whose reference values agree has one tag; otherwise it has two.
private def tag (w : Bool → List Bool) (b : Bool) (i : ℕ) : ℕ × Bool :=
  (i, if bit (w false) i = bit (w true) i then false else b)

private def marks (w : Bool → List Bool) (b : Bool) (pins : List ℕ) : Finset (ℕ × Bool) :=
  pins.toFinset.image (tag w b)

private lemma card_marks (w : Bool → List Bool) (b : Bool) (pins : List ℕ) :
    (marks w b pins).card ≤ pins.length :=
  Finset.card_image_le.trans (List.toFinset_card_le pins)

private lemma marks_shared (w : Bool → List Bool) (pins : List ℕ)
    (h : ∀ i ∈ pins, bit (w false) i = bit (w true) i) :
    marks w false pins = marks w true pins := by
  apply Finset.image_congr
  intro i hi
  simp [tag, h i (List.mem_toFinset.mp hi)]

private def binary (c : Bool) : GateOp := if c then .or else .and

private def binaryPick (c : Bool) (w : List Bool) (pins : List ℕ) : List ℕ :=
  match pins.find? (fun i => bit w i == c) with
  | none => pins
  | some i => [i]

private lemma value_control (c : Bool) (w : List Bool) (pins : List ℕ) :
    value w ⟨binary c, pins⟩ = c ↔ ∃ i ∈ pins, bit w i = c := by
  cases c <;> simp [value, binary, GateOp.eval, List.all_eq_false]

private lemma binaryPick_length (c : Bool) (w : List Bool) (pins : List ℕ)
    (h : pins.length ≤ 2) : (binaryPick c w pins).length ≤ 2 := by
  cases he : pins.find? (fun i => bit w i == c) <;> simp [binaryPick, he, h]

private lemma binaryPick_control {c : Bool} {w : List Bool} {pins : List ℕ}
    (h : value w ⟨binary c, pins⟩ = c) : (binaryPick c w pins).length ≤ 1 := by
  cases he : pins.find? (fun i => bit w i == c) with
  | none =>
    obtain ⟨i, hi, hc⟩ := (value_control c w pins).mp h
    have hn := List.find?_eq_none.mp he i hi
    simp [hc] at hn
  | some i => simp [binaryPick, he]

private lemma binaryPick_neutral {c : Bool} {w : List Bool} {pins : List ℕ}
    (h : value w ⟨binary c, pins⟩ ≠ c) :
    binaryPick c w pins = pins ∧ ∀ i ∈ pins, bit w i ≠ c := by
  have hn : ∀ i ∈ pins, bit w i ≠ c :=
    fun i hi e => h ((value_control c w pins).mpr ⟨i, hi, e⟩)
  have hf : pins.find? (fun i => bit w i == c) = none := by
    simpa only [List.find?_eq_none, beq_iff_eq] using hn
  exact ⟨by simp [binaryPick, hf], hn⟩

private lemma same_of_both_ne {a b c : Bool} (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma binaryPick_diff {c : Bool} {w v : List Bool} {pins : List ℕ}
    (h : value w ⟨binary c, pins⟩ ≠ value v ⟨binary c, pins⟩) :
    ∃ i ∈ binaryPick c w pins, bit w i ≠ bit v i := by
  cases he : pins.find? (fun i => bit w i == c) with
  | none =>
    have hn : ∀ i ∈ pins, bit w i ≠ c := by
      simpa only [List.find?_eq_none, beq_iff_eq] using he
    have hw : value w ⟨binary c, pins⟩ ≠ c := by
      intro hc
      obtain ⟨i, hi, hic⟩ := (value_control c w pins).mp hc
      exact hn i hi hic
    have hv : value v ⟨binary c, pins⟩ = c := by
      by_contra hv
      exact h (same_of_both_ne hw hv)
    obtain ⟨i, hi, hic⟩ := (value_control c v pins).mp hv
    exact ⟨i, by simpa [binaryPick, he] using hi, fun e => hn i hi (e.trans hic)⟩
  | some i =>
    have hi := List.mem_of_find?_eq_some he
    have hc : bit w i = c := by simpa only [beq_iff_eq] using List.find?_some he
    refine ⟨i, by simp [binaryPick, he], fun e => h ?_⟩
    exact ((value_control c w pins).mpr ⟨i, hi, hc⟩).trans
      ((value_control c v pins).mpr ⟨i, hi, e.symm.trans hc⟩).symm

private lemma notPick_diff {w v : List Bool} {pins : List ℕ}
    (h : value w ⟨.not, pins⟩ ≠ value v ⟨.not, pins⟩) :
    ∃ i ∈ pins.take 1, bit w i ≠ bit v i := by
  cases pins with
  | nil => exact False.elim (h rfl)
  | cons i pins =>
    exact ⟨i, by simp, fun e => h (by simp [value, GateOp.eval, e])⟩

private lemma notPick_shared (w : Bool → List Bool) {pins : List ℕ}
    (h : value (w false) ⟨.not, pins⟩ = value (w true) ⟨.not, pins⟩) :
    marks w false (pins.take 1) = marks w true (pins.take 1) := by
  apply marks_shared
  cases pins with
  | nil => simp
  | cons i pins =>
    have hi : bit (w false) i = bit (w true) i := by
      simpa [value, GateOp.eval] using h
    simpa using hi

private def allowed (g : Gate) : Prop := g.op = .and ∨ g.op = .or ∨ g.op = .not

private def pick (g : Gate) (w : List Bool) : List ℕ :=
  match g.op with
  | .and => binaryPick false w g.inputs
  | .or => binaryPick true w g.inputs
  | .not => g.inputs.take 1
  | _ => []

private lemma pick_binary (c : Bool) (w : List Bool) (pins : List ℕ) :
    pick ⟨binary c, pins⟩ w = binaryPick c w pins := by
  cases c <;> rfl

private lemma pick_diff {g : Gate} {w v : List Bool} (ha : allowed g)
    (h : value w g ≠ value v g) : ∃ i ∈ pick g w, bit w i ≠ bit v i := by
  rcases g with ⟨op, pins⟩
  rcases ha with ha | ha | ha <;> dsimp at ha <;> subst op
  · exact binaryPick_diff (c := false) h
  · exact binaryPick_diff (c := true) h
  · exact notPick_diff h

private def debit (g : Gate) : ℕ :=
  match g.op with
  | .not => 0
  | _ => 1

private def keep (j : ℕ) (s : Finset (ℕ × Bool)) : Finset (ℕ × Bool) :=
  (s.erase (j, false)).erase (j, true)

private def move (j : ℕ) (same : Bool) (a₀ a₁ s : Finset (ℕ × Bool)) :
    Finset (ℕ × Bool) :=
  keep j s ∪
    ((if (j, false) ∈ s then a₀ else ∅) ∪ (if (j, !same) ∈ s then a₁ else ∅))

private lemma card_keep (j : ℕ) (s : Finset (ℕ × Bool)) :
    (keep j s).card ≤ s.card :=
  Finset.card_le_card ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))

private lemma card_keep_one {j : ℕ} {b : Bool} {s : Finset (ℕ × Bool)}
    (h : (j, b) ∈ s) : (keep j s).card + 1 ≤ s.card := by
  have hs : keep j s ⊆ s.erase (j, b) := by
    intro p hp
    have hp' := Finset.mem_erase.mp hp
    have hp'' := Finset.mem_erase.mp hp'.2
    cases b
    · exact hp'.2
    · exact Finset.mem_erase.mpr ⟨hp'.1, hp''.2⟩
  have he := Finset.card_erase_add_one h
  have hc := Finset.card_le_card hs
  omega

private lemma card_keep_two {j : ℕ} {s : Finset (ℕ × Bool)}
    (h₀ : (j, false) ∈ s) (h₁ : (j, true) ∈ s) :
    (keep j s).card + 2 = s.card := by
  have he : (j, true) ∈ s.erase (j, false) := by
    exact Finset.mem_erase.mpr ⟨by simp, h₁⟩
  have hc₀ := Finset.card_erase_add_one h₀
  have hc₁ := Finset.card_erase_add_one he
  change (keep j s).card + 1 = _ at hc₁
  omega

private lemma card_move_shared {j k : ℕ} {a₀ a₁ s : Finset (ℕ × Bool)}
    (ha : (a₀ ∪ a₁).card ≤ k + 1) : (move j true a₀ a₁ s).card ≤ s.card + k := by
  by_cases h₀ : (j, false) ∈ s
  · have hk := card_keep_one h₀
    have hu := Finset.card_union_le (keep j s) (a₀ ∪ a₁)
    simp [move, h₀]
    omega
  · have hk := card_keep j s
    simp [move, h₀]
    omega

private lemma card_move_split {j k : ℕ} {a₀ a₁ s : Finset (ℕ × Bool)}
    (ha₀ : a₀.card ≤ k + 1) (ha₁ : a₁.card ≤ k + 1)
    (ha : (a₀ ∪ a₁).card ≤ k + 2) : (move j false a₀ a₁ s).card ≤ s.card + k := by
  by_cases h₀ : (j, false) ∈ s <;> by_cases h₁ : (j, true) ∈ s
  · have hk := card_keep_two h₀ h₁
    have hu := Finset.card_union_le (keep j s) (a₀ ∪ a₁)
    simp [move, h₀, h₁]
    omega
  · have hk := card_keep_one h₀
    have hu := Finset.card_union_le (keep j s) a₀
    simp [move, h₀, h₁]
    omega
  · have hk := card_keep_one h₁
    have hu := Finset.card_union_le (keep j s) a₁
    simp [move, h₀, h₁]
    omega
  · have hk := card_keep j s
    simp [move, h₀, h₁]
    omega

private def stable (w : Bool → List Bool) (g : Gate) : Bool :=
  value (w false) g == value (w true) g

private def pull (w : Bool → List Bool) (g : Gate) (j : ℕ) (s : Finset (ℕ × Bool)) :
    Finset (ℕ × Bool) :=
  move j (stable w g) (marks w false (pick g (w false))) (marks w true (pick g (w true))) s

-- A binary gate with two distinct tags controls at one baseline.
-- A shared neutral tag can use the same predecessor tags at both baselines.
private lemma card_pull_binary (w : Bool → List Bool) (c : Bool) (pins : List ℕ)
    (hlen : pins.length ≤ 2) (j : ℕ) (s : Finset (ℕ × Bool)) :
    (pull w ⟨binary c, pins⟩ j s).card ≤ s.card + 1 := by
  unfold pull
  rw [pick_binary, pick_binary]
  set g : Gate := ⟨binary c, pins⟩
  set a₀ := marks w false (binaryPick c (w false) pins)
  set a₁ := marks w true (binaryPick c (w true) pins)
  have ha₀ : a₀.card ≤ 2 :=
    (card_marks _ _ _).trans (binaryPick_length c _ _ hlen)
  have ha₁ : a₁.card ≤ 2 :=
    (card_marks _ _ _).trans (binaryPick_length c _ _ hlen)
  by_cases he : value (w false) g = value (w true) g
  · rw [show stable w g = true by simp [stable, he]]
    apply card_move_shared
    by_cases h₀ : value (w false) g = c
    · have h₁ := he.symm.trans h₀
      have hca₀ : a₀.card ≤ 1 := (card_marks _ _ _).trans (binaryPick_control h₀)
      have hca₁ : a₁.card ≤ 1 := (card_marks _ _ _).trans (binaryPick_control h₁)
      have hu := Finset.card_union_le a₀ a₁
      omega
    · have h₁ : value (w true) g ≠ c := fun e => h₀ (he.trans e)
      obtain ⟨hp₀, hn₀⟩ := binaryPick_neutral h₀
      obtain ⟨hp₁, hn₁⟩ := binaryPick_neutral h₁
      have hs : a₀ = a₁ := by
        dsimp only [a₀, a₁]
        rw [hp₀, hp₁]
        exact marks_shared w pins fun i hi => same_of_both_ne (hn₀ i hi) (hn₁ i hi)
      rw [← hs, Finset.union_self]
      exact ha₀
  · rw [show stable w g = false by simp [stable, he]]
    refine card_move_split ha₀ ha₁ ?_
    have hu := Finset.card_union_le a₀ a₁
    by_cases h₀ : value (w false) g = c
    · have hca₀ : a₀.card ≤ 1 := (card_marks _ _ _).trans (binaryPick_control h₀)
      omega
    · have h₁ : value (w true) g = c := by
        by_contra hn
        exact he (same_of_both_ne h₀ hn)
      have hca₁ : a₁.card ≤ 1 := (card_marks _ _ _).trans (binaryPick_control h₁)
      omega

private lemma card_pull_not (w : Bool → List Bool) (pins : List ℕ) (j : ℕ)
    (s : Finset (ℕ × Bool)) : (pull w ⟨.not, pins⟩ j s).card ≤ s.card + 0 := by
  let g : Gate := ⟨.not, pins⟩
  let a₀ := marks w false (pins.take 1)
  let a₁ := marks w true (pins.take 1)
  change (move j (stable w g) a₀ a₁ s).card ≤ s.card + 0
  have hlen : (pins.take 1).length ≤ 1 := by simp
  have ha₀ : a₀.card ≤ 1 := (card_marks _ _ _).trans hlen
  have ha₁ : a₁.card ≤ 1 := (card_marks _ _ _).trans hlen
  by_cases he : value (w false) g = value (w true) g
  · rw [show stable w g = true by simp [stable, he]]
    apply card_move_shared
    have hs : a₀ = a₁ := notPick_shared w he
    rw [← hs, Finset.union_self]
    exact ha₀
  · rw [show stable w g = false by simp [stable, he]]
    refine card_move_split ha₀ ha₁ ?_
    have hu := Finset.card_union_le a₀ a₁
    omega

private lemma card_pull {g : Gate} (ha : allowed g) (hlen : g.inputs.length ≤ 2)
    (w : Bool → List Bool) (j : ℕ) (s : Finset (ℕ × Bool)) :
    (pull w g j s).card ≤ s.card + debit g := by
  rcases g with ⟨op, pins⟩
  rcases ha with ha | ha | ha <;> dsimp at ha <;> subst op
  · exact card_pull_binary w false pins hlen j s
  · exact card_pull_binary w true pins hlen j s
  · exact card_pull_not w pins j s

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [value w g]

private lemma bit_step_eq {w : List Bool} {j : ℕ} (h : w.length = j) (g : Gate) :
    bit (step w g) j = value w g := by
  subst j
  simp [bit, step, List.getD_eq_getElem?_getD]

private lemma bit_step_ne {w : List Bool} {i j : ℕ} (h : w.length = j) (hi : i ≠ j) (g : Gate) :
    bit (step w g) i = bit w i := by
  subst j
  simp only [bit, step, List.getD_eq_getElem?_getD]
  by_cases hb : i < w.length
  · rw [List.getElem?_append_left hb]
  · have hlen : (w ++ [value w g]).length ≤ i := by
      simp
      omega
    rw [List.getElem?_eq_none_iff.mpr hlen, List.getElem?_eq_none_iff.mpr (by omega)]

private lemma tag_step_eq {w : Bool → List Bool} {j : ℕ}
    (hl : ∀ b, (w b).length = j) (g : Gate) (b : Bool) :
    tag (fun u => step (w u) g) b j = (j, if stable w g then false else b) := by
  simp only [tag, bit_step_eq (hl false), bit_step_eq (hl true), stable, beq_iff_eq]

private lemma tag_step_ne {w : Bool → List Bool} {i j : ℕ}
    (hl : ∀ b, (w b).length = j) (hi : i ≠ j) (g : Gate) (b : Bool) :
    tag (fun u => step (w u) g) b i = tag w b i := by
  simp only [tag, bit_step_ne (hl false) hi, bit_step_ne (hl true) hi]

private lemma mem_move_pick {j : ℕ} {same b : Bool} {p : ℕ × Bool}
    {a₀ a₁ s : Finset (ℕ × Bool)} (h : (j, if same then false else b) ∈ s)
    (hp : p ∈ (if b then a₁ else a₀)) : p ∈ move j same a₀ a₁ s := by
  cases same <;> cases b <;> simp_all [move]

private def detects (w : Bool → List Bool) (v : List Bool) (b : Bool)
    (s : Finset (ℕ × Bool)) : Prop :=
  ∃ i : ℕ, tag w b i ∈ s ∧ bit (w b) i ≠ bit v i

private lemma pull_sound {w : Bool → List Bool} {g : Gate} {j : ℕ}
    (ha : allowed g) (hl : ∀ b, (w b).length = j) {v : List Bool} (hv : v.length = j)
    (b : Bool) {s : Finset (ℕ × Bool)} :
    detects (fun u => step (w u) g) (step v g) b s → detects w v b (pull w g j s) := by
  rintro ⟨i, hm, hd⟩
  by_cases hi : i = j
  · subst i
    rw [tag_step_eq hl] at hm
    change bit (step (w b) g) j ≠ bit (step v g) j at hd
    rw [bit_step_eq (hl b), bit_step_eq hv] at hd
    obtain ⟨p, hp, hn⟩ := pick_diff ha hd
    refine ⟨p, mem_move_pick hm ?_, hn⟩
    have hmem : tag w b p ∈ marks w b (pick g (w b)) :=
      Finset.mem_image.mpr ⟨p, List.mem_toFinset.mpr hp, rfl⟩
    cases b <;> exact hmem
  · rw [tag_step_ne hl hi] at hm
    change bit (step (w b) g) i ≠ bit (step v g) i at hd
    rw [bit_step_ne (hl b) hi, bit_step_ne hv hi] at hd
    have hne : ∀ d : Bool, tag w b i ≠ (j, d) :=
      fun _ e => hi (congrArg Prod.fst e)
    have hk : tag w b i ∈ keep j s :=
      Finset.mem_erase.mpr ⟨hne true, Finset.mem_erase.mpr ⟨hne false, hm⟩⟩
    exact ⟨i, Finset.mem_union.mpr (Or.inl hk), hd⟩

private def run (gs : List Gate) (w : List Bool) : List Bool := gs.foldl step w

private lemma run_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    run (gs ++ [g]) w = step (run gs w) g := by
  simp [run]

private lemma run_length (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (step w g)).length = w.length + (g :: gs).length
    rw [ih]
    simp [step]; omega

private def cost (gs : List Gate) : ℕ := (gs.map debit).sum

private lemma debit_le_one (g : Gate) : debit g ≤ 1 := by
  cases h : g.op <;> simp [debit, h]

private lemma cost_le_length (gs : List Gate) : cost gs ≤ gs.length := by
  induction gs with
  | nil => simp [cost]
  | cons g gs ih =>
    have hg := debit_le_one g
    change debit g + cost gs ≤ gs.length + 1
    omega

private lemma cost_lt_length {gs : List Gate} (h : ∃ g ∈ gs, g.op = .not) :
    cost gs < gs.length := by
  induction gs with
  | nil => simp at h
  | cons g gs ih =>
    change debit g + cost gs < gs.length + 1
    by_cases hn : g.op = .not
    · have hd : debit g = 0 := by simp [debit, hn]
      have hcost := cost_le_length gs
      omega
    · have hh : ∃ u ∈ gs, u.op = .not := by
        obtain ⟨u, hu, he⟩ := h
        rcases List.mem_cons.mp hu with rfl | hu
        · exact False.elim (hn he)
        · exact ⟨u, hu, he⟩
      have hg := debit_le_one g
      have hcost := ih hh
      omega

private lemma gate_ok {C : Circuit} (hC : FanInTwo C) (g : Gate) (hg : g ∈ C.gates) :
    allowed g ∧ g.inputs.length ≤ 2 := by
  obtain ⟨ha, hl⟩ := hC g hg
  exact ⟨by simpa only [allowed, Set.mem_insert_iff, Set.mem_singleton_iff] using ha, hl⟩

-- A single set of input tags detects all output changes at either baseline.
private lemma certificate (gs : List Gate) (ok : ∀ g ∈ gs, allowed g ∧ g.inputs.length ≤ 2)
    (w : Bool → List Bool) (n : ℕ) (hw : ∀ b, (w b).length = n)
    (s : Finset (ℕ × Bool)) :
    ∃ t : Finset (ℕ × Bool), t.card ≤ s.card + cost gs ∧
      ∀ (b : Bool) (v : List Bool), v.length = n →
        detects (fun u => run gs (w u)) (run gs v) b s → detects w v b t := by
  induction gs using List.reverseRecOn generalizing s with
  | nil =>
    exact ⟨s, by simp [cost], fun _ _ _ h => h⟩
  | append_singleton gs g ih =>
    have hg := ok g (by simp)
    have hgs : ∀ u ∈ gs, allowed u ∧ u.inputs.length ≤ 2 :=
      fun u hu => ok u (List.mem_append_left [g] hu)
    let w' := fun b => run gs (w b)
    have hw' (b : Bool) : (w' b).length = n + gs.length := by
      simp [w', run_length, hw]
    let s' := pull w' g (n + gs.length) s
    obtain ⟨t, ht, hd⟩ := ih hgs s'
    refine ⟨t, ?_, ?_⟩
    · have hs' : s'.card ≤ s.card + debit g := card_pull hg.1 hg.2 w' _ s
      have hcost : cost (gs ++ [g]) = cost gs + debit g := by simp [cost]
      omega
    · intro b v hv h
      simp only [run_snoc] at h
      exact hd b v hv (pull_sound hg.1 hw' (by simp [run_length, hv]) b h)

private def preservesTrue (x y : List Bool) : Prop :=
  ∀ i : ℕ, bit x i = true → bit y i = true

private lemma binary_mono (c : Bool) (pins : List ℕ) {x y : List Bool}
    (h : preservesTrue x y) (hx : value x ⟨binary c, pins⟩ = true) :
    value y ⟨binary c, pins⟩ = true := by
  cases c
  · cases he : value y ⟨binary false, pins⟩ with
    | true => rfl
    | false =>
      exfalso
      obtain ⟨i, hi, hy⟩ := (value_control false y pins).mp he
      cases hb : bit x i with
      | true => exact (Bool.false_ne_true (hy.symm.trans (h i hb)))
      | false =>
        exact Bool.false_ne_true (((value_control false x pins).mpr ⟨i, hi, hb⟩).symm.trans hx)
  · obtain ⟨i, hi, hb⟩ := (value_control true x pins).mp hx
    exact (value_control true y pins).mpr ⟨i, hi, h i hb⟩

private lemma run_mono (gs : List Gate)
    (hm : ∀ g ∈ gs, g.op = .and ∨ g.op = .or) {x y : List Bool}
    (hl : x.length = y.length) (h : preservesTrue x y) :
    preservesTrue (run gs x) (run gs y) := by
  induction gs using List.reverseRecOn with
  | nil => exact h
  | append_singleton gs g ih =>
    have hprev : preservesTrue (run gs x) (run gs y) :=
      ih (fun u hu => hm u (List.mem_append_left [g] hu))
    have hlen : (run gs y).length = (run gs x).length := by simp [run_length, hl]
    intro i hi
    rw [run_snoc] at hi ⊢
    by_cases hj : i = (run gs x).length
    · subst i
      rw [bit_step_eq rfl] at hi
      rw [bit_step_eq hlen]
      have hg := hm g (by simp)
      rcases g with ⟨op, pins⟩
      rcases hg with he | he <;> dsimp at he <;> subst op
      · exact binary_mono false pins hprev hi
      · exact binary_mono true pins hprev hi
    · rw [bit_step_ne rfl hj] at hi
      rw [bit_step_ne hlen hj]
      exact hprev i hi

private def isEqual {n : ℕ} (x : Fin n → Bool) : Bool :=
  (List.ofFn x).all id || (List.ofFn x).all (fun b => !b)

private lemma isEqual_true {n : ℕ} (x : Fin n → Bool) :
    isEqual x = true ↔ (∀ i, x i = true) ∨ ∀ i, x i = false := by
  simp [isEqual, List.all_eq_true, List.mem_ofFn]

private def base (n : ℕ) (b : Bool) : Fin n → Bool := fun _ => b

private def flip {n : ℕ} (b : Bool) (i : Fin n) : Fin n → Bool :=
  fun j => if j = i then !b else b

private lemma equal_base (n : ℕ) (b : Bool) : isEqual (base n b) = true := by
  apply (isEqual_true _).mpr
  cases b <;> simp [base]

private lemma other_index {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : ∃ j : Fin n, j ≠ i := by
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  have hne : j₀ ≠ j₁ := by
    intro he
    have he' := congrArg Fin.val he
    change 0 = 1 at he'
    omega
  by_cases he : j₀ = i
  · exact ⟨j₁, fun e => hne (he.trans e.symm)⟩
  · exact ⟨j₀, he⟩

private lemma unequal_flip {n : ℕ} (hn : 2 ≤ n) (b : Bool) (i : Fin n) :
    isEqual (flip b i) = false := by
  obtain ⟨j, hj⟩ := other_index hn i
  have hne : flip b i i ≠ flip b i j := by cases b <;> simp [flip, hj]
  cases he : isEqual (flip b i) with
  | false => rfl
  | true =>
    rcases (isEqual_true _).mp he with hall | hall
    · exact False.elim (hne ((hall i).trans (hall j).symm))
    · exact False.elim (hne ((hall i).trans (hall j).symm))

private lemma bit_ofFn {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    bit (List.ofFn x) i.val = x i := by
  simp [bit, List.getD_eq_getElem?_getD, i.isLt]

private lemma bit_ofFn_outside {n j : ℕ} (x : Fin n → Bool) (hj : n ≤ j) :
    bit (List.ofFn x) j = false := by
  have hlen : (List.ofFn x).length ≤ j := by simpa using hj
  rw [bit, List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr hlen]
  rfl

private def inputWires (n : ℕ) (b : Bool) : List Bool := List.ofFn (base n b)

private lemma input_tag {n : ℕ} (b : Bool) (i : Fin n) :
    tag (inputWires n) b i.val = (i.val, b) := by
  simp [tag, inputWires, bit_ofFn, base]

private lemma detects_flip {n : ℕ} (b : Bool) (i : Fin n) {t : Finset (ℕ × Bool)}
    (h : detects (inputWires n) (List.ofFn (flip b i)) b t) : (i.val, b) ∈ t := by
  obtain ⟨j, hm, hd⟩ := h
  have hj : j < n := by
    by_contra H
    have hl : n ≤ j := by omega
    exact hd ((bit_ofFn_outside (base n b) hl).trans (bit_ofFn_outside (flip b i) hl).symm)
  let k : Fin n := ⟨j, hj⟩
  have hk : k = i := by
    by_contra H
    apply hd
    change bit (List.ofFn (base n b)) k.val = bit (List.ofFn (flip b i)) k.val
    rw [bit_ofFn, bit_ofFn]
    simp [base, flip, H]
  change tag (inputWires n) b k.val ∈ t at hm
  simpa only [hk, input_tag] using hm

private def inputEmbedding (n : ℕ) : (Fin n × Bool) ↪ (ℕ × Bool) :=
  ⟨fun p => (p.1.val, p.2), fun _ _ h =>
    Prod.ext (Fin.ext (congrArg Prod.fst h)) (congrArg (fun p : ℕ × Bool => p.2) h)⟩

private lemma card_inputs (n : ℕ) {t : Finset (ℕ × Bool)}
    (h : ∀ (i : Fin n) (b : Bool), (i.val, b) ∈ t) : 2 * n ≤ t.card := by
  have hs : Finset.univ.map (inputEmbedding n) ⊆ t := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp
    exact h q.1 q.2
  have hl := Finset.card_le_card hs
  simp only [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool] at hl
  omega

private lemma zero_bit (n j : ℕ) : bit (inputWires n false) j = false := by
  by_cases h : j < n
  · let i : Fin n := ⟨j, h⟩
    change bit (List.ofFn (base n false)) i.val = false
    exact bit_ofFn _ i
  · exact bit_ofFn_outside _ (by omega)

private lemma needs_not {n : ℕ} (hn : 2 ≤ n) (C : Circuit) (hC : FanInTwo C)
    (he : ∀ x : Fin n → Bool, bit (run C.gates (List.ofFn x)) C.output = isEqual x) :
    ∃ g ∈ C.gates, g.op = .not := by
  by_contra H
  have hm : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or := by
    intro g hg
    rcases (gate_ok hC g hg).1 with ha | ha | ha
    · exact Or.inl ha
    · exact Or.inr ha
    · exact False.elim (H ⟨g, hg, ha⟩)
  let i : Fin n := ⟨0, by omega⟩
  have hl : (inputWires n false).length = (List.ofFn (flip false i)).length := by
    simp [inputWires]
  have ht : preservesTrue (inputWires n false) (List.ofFn (flip false i)) := by
    intro j hj
    rw [zero_bit] at hj
    contradiction
  have hb : bit (run C.gates (inputWires n false)) C.output = true :=
    (he (base n false)).trans (equal_base n false)
  have hf := run_mono C.gates hm hl ht C.output hb
  rw [he, unequal_flip hn] at hf
  contradiction

private lemma floor : ∀ n : ℕ, 2 ≤ n → ¬ HasCircuitSize n (@isEqual n) (2 * n - 1) := by
  intro n hn
  rintro ⟨C, hC, hsize, hev⟩
  have he (x : Fin n → Bool) : bit (run C.gates (List.ofFn x)) C.output = isEqual x := hev x
  let w := fun b => run C.gates (inputWires n b)
  have hw (b : Bool) : bit (w b) C.output = true :=
    (he (base n b)).trans (equal_base n b)
  let s : Finset (ℕ × Bool) := {(C.output, false)}
  have hs (b : Bool) : tag w b C.output ∈ s := by simp [s, tag, hw]
  obtain ⟨t, ht, hd⟩ :=
    certificate C.gates (gate_ok hC) (inputWires n) n (by simp [inputWires]) s
  have hbound : 2 * n ≤ t.card := by
    apply card_inputs n
    intro i b
    have hv : bit (run C.gates (List.ofFn (flip b i))) C.output = false :=
      (he (flip b i)).trans (unequal_flip hn b i)
    refine detects_flip b i (hd b _ (by simp) ⟨C.output, hs b, ?_⟩)
    rw [hw b, hv]
    decide
  have hstart : s.card = 1 := Finset.card_singleton _
  have hnot := cost_lt_length (needs_not hn C hC he)
  change C.gates.length ≤ 2 * n - 1 at hsize
  omega

end PEqualNP.Outside.L_meta_115631_aux

theorem PEqualNP.Outside.L_meta_115631 :
    ∀ n : ℕ, 2 ≤ n →
      ¬ PEqualNP.MetaComplexity.HasCircuitSize n
        (fun v : Fin n → Bool => (List.ofFn v).all id || (List.ofFn v).all (fun b => !b))
        (2 * n - 1) := by
  exact PEqualNP.Outside.L_meta_115631_aux.floor
