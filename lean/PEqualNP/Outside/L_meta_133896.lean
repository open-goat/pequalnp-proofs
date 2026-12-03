import PEqualNP.Defs

-- The reverse substitution and list evaluation bridge are adapted from
-- lean/PEqualNP/Outside/L_meta_130826.lean at 2109d4215f8f8ce5d3e3b53c649fe0019cbc0224.
-- With only AND and OR, substitutions preserve ordinary coordinatewise order.
namespace PEqualNP.Outside.L_meta_133896

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents Finset

private abbrev Values := Nat → Bool

private def Controls (s : Finset Nat) (f : Values → Bool) : Prop :=
  ∀ x y, (∀ i ∈ s, x i ≤ y i) → f x ≤ f y

private def gateValue (g : Gate) (x : Values) : Bool := g.op.eval (g.inputs.map x)

private def update (k : Nat) (g : Gate) (x : Values) : Values :=
  fun i => if i = k then gateValue g x else x i

private def deps (g : Gate) : Finset Nat := g.inputs.toFinset

private def rewind (s : Finset Nat) (k : Nat) (g : Gate) : Finset Nat :=
  if k ∈ s then s.erase k ∪ deps g else s

private theorem gateValue_mono (g : Gate) (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    {x y : Values} (h : ∀ i ∈ deps g, x i ≤ y i) : gateValue g x ≤ gateValue g y := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rw [Bool.le_iff_imp]
  rcases hg with hg | hg <;> simp only [gateValue, hg, GateOp.eval]
  · intro hx
    apply List.all_eq_true.mpr
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact Bool.le_iff_imp.mp (h i (List.mem_toFinset.mpr hi))
      (List.all_eq_true.mp hx _ (List.mem_map.mpr ⟨i, hi, rfl⟩))
  · intro hx
    obtain ⟨b, hb, hb'⟩ := List.any_eq_true.mp hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact List.any_eq_true.mpr ⟨y i, List.mem_map.mpr ⟨i, hi, rfl⟩,
      Bool.le_iff_imp.mp (h i (List.mem_toFinset.mpr hi)) hb'⟩

private theorem rewind_controls {s : Finset Nat} {k : Nat} {g : Gate} {f : Values → Bool}
    (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) (hf : Controls s f) :
    Controls (rewind s k g) (fun x => f (update k g x)) := by
  intro x y h
  apply hf
  intro i hi
  by_cases hik : i = k
  · subst i
    simp only [update, if_pos rfl]
    exact gateValue_mono g hg (fun j hj => h j (by simp [rewind, hi, hj]))
  · simp only [update, if_neg hik]
    apply h i
    by_cases hk : k ∈ s <;> simp [rewind, hk, hik, hi]

private theorem rewind_card {s : Finset Nat} {k : Nat} {g : Gate} (hg : g.inputs.length ≤ 2) :
    (rewind s k g).card ≤ s.card + 1 := by
  by_cases hk : k ∈ s
  · rw [rewind, if_pos hk]
    have h₁ := card_union_le (s.erase k) (deps g)
    have h₂ := card_erase_add_one hk
    have h₃ : (deps g).card ≤ 2 := (List.toFinset_card_le g.inputs).trans hg
    omega
  · simp only [rewind, if_neg hk]
    omega

private def Back (n : Nat) (gs : List Gate) : Prop :=
  ∀ j (hj : j < gs.length), ∀ i ∈ gs[j].inputs, i < n + j

private def execute : Nat → List Gate → Values → Values
  | _, [], x => x
  | n, g :: rest, x => execute (n + 1) rest (update n g x)

private theorem execute_append (n : Nat) (gs hs : List Gate) (x : Values) :
    execute n (gs ++ hs) x = execute (n + gs.length) hs (execute n gs x) := by
  induction gs generalizing n x with
  | nil => simp [execute]
  | cons g gs ih =>
    simp only [List.cons_append, execute, List.length_cons]
    rw [ih, show n + 1 + gs.length = n + (gs.length + 1) by omega]

-- Eliminate the gates from last to first; one substitution adds at most one wire.
private theorem eliminate (n : Nat) (gs : List Gate) (hB : Back n gs)
    (hG : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (s : Finset Nat) (hs : ∀ i ∈ s, i < n + gs.length)
    (f : Values → Bool) (hf : Controls s f) :
    ∃ t : Finset Nat, (∀ i ∈ t, i < n) ∧ t.card ≤ s.card + gs.length ∧
      Controls t (fun x => f (execute n gs x)) := by
  induction gs using List.reverseRecOn generalizing s f with
  | nil => exact ⟨s, by simpa using hs, by simp, hf⟩
  | append_singleton gs g ih =>
    have hb₀ : Back n gs := by
      intro j hj i hi
      exact hB j (by simp; omega) i (by simpa [List.getElem_append_left hj] using hi)
    let k := n + gs.length
    have hb₁ : ∀ i ∈ deps g, i < k := by
      intro i hi
      apply hB gs.length (by simp) i
      simpa using (List.mem_toFinset.mp hi : i ∈ g.inputs)
    have hg := hG g (by simp)
    have hb₂ : ∀ i ∈ rewind s k g, i < k := by
      intro i hi
      have before (his : i ∈ s) (hne : i ≠ k) : i < k := by
        have hh := hs i his
        simp only [List.length_append, List.length_singleton] at hh
        dsimp [k] at hne ⊢
        omega
      by_cases hk : k ∈ s
      · rw [rewind, if_pos hk, mem_union] at hi
        rcases hi with hi | hi
        · exact before (mem_of_mem_erase hi) (ne_of_mem_erase hi)
        · exact hb₁ i hi
      · rw [rewind, if_neg hk] at hi
        exact before hi (by rintro rfl; exact hk hi)
    obtain ⟨t, ht, hc, hm⟩ := ih hb₀ (fun a ha => hG a (by simp [ha]))
      _ hb₂ _ (rewind_controls (k := k) hg.1 hf)
    refine ⟨t, ht, ?_, ?_⟩
    · have hcard := rewind_card (s := s) (k := k) hg.2
      simp only [List.length_append, List.length_singleton]
      omega
    · simpa only [execute_append, execute, k] using hm

private def listValues (xs : List Bool) : Values := fun i => xs.getD i false

private def addValue (xs : List Bool) (g : Gate) : List Bool := xs ++ [gateValue g (listValues xs)]

private theorem add_length (xs : List Bool) (g : Gate) :
    (addValue xs g).length = xs.length + 1 := by simp [addValue]

private theorem add_eval (xs : List Bool) (g : Gate) :
    listValues (addValue xs g) = update xs.length g (listValues xs) := by
  funext i
  by_cases hi : i < xs.length
  · have h₁ : i < (xs ++ [gateValue g (listValues xs)]).length := by simp; omega
    simp only [listValues, addValue, update, if_neg (show i ≠ xs.length by omega)]
    rw [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ hi, List.getElem_append_left hi]
  · by_cases he : i = xs.length
    · subst i
      simp [listValues, addValue, update, List.getD_eq_getElem _ _ (by simp :
        xs.length < (xs ++ [gateValue g (listValues xs)]).length), List.getElem_append_right]
    · have h₀ : xs.length ≤ i := by omega
      have h₁ : (xs ++ [gateValue g (listValues xs)]).length ≤ i := by simp; omega
      simp only [listValues, addValue, update, if_neg he]
      rw [List.getD_eq_default _ _ h₀, List.getD_eq_default _ _ h₁]

private theorem exec_eval (n : Nat) (gs : List Gate) (xs : List Bool) (hn : xs.length = n) :
    execute n gs (listValues xs) = listValues (gs.foldl addValue xs) := by
  induction gs generalizing n xs with
  | nil => rfl
  | cons g gs ih =>
    simp only [execute, List.foldl_cons]
    rw [← hn, ← add_eval, ih _ _ (add_length xs g)]

private theorem exec_length (gs : List Gate) (xs : List Bool) :
    (gs.foldl addValue xs).length = xs.length + gs.length := by
  induction gs generalizing xs with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons, ih, add_length, List.length_cons]; omega

private abbrev table (r c : Fin 6) : Bool := Nat.testBit 9281844448 (6 * r.val + c.val)

private def sample (r c : Fin 6) : Values := fun i => decide (i = r.val ∨ i = 6 + c.val)

private theorem sample_bits : ∀ (r c : Fin 6) (i : Fin 12),
    sample r c i.val = listValues (oneEach r c) i.val := by decide +kernel

private theorem sample_eq (r c : Fin 6) : sample r c = listValues (oneEach r c) := by
  funext i
  by_cases hi : i < 12
  · exact sample_bits r c ⟨i, hi⟩
  · have hl : (oneEach r c).length = 12 := by simp [oneEach]
    have hr : i ≠ r.val := by have := r.isLt; omega
    have hc : i ≠ 6 + c.val := by have := c.isLt; omega
    simp only [sample, listValues, hr, hc, or_false, decide_false]
    rw [List.getD_eq_default _ _ (show (oneEach r c).length ≤ i by omega)]

-- An omitted row or column would have to be below every peer on its side.
private theorem row_witness : ∀ r : Fin 6, ∃ s c : Fin 6,
    table r c = true ∧ table s c = false := by decide +kernel

private theorem col_witness : ∀ c : Fin 6, ∃ d r : Fin 6,
    table r c = true ∧ table r d = false := by decide +kernel

private theorem cover_inputs {t : Finset Nat} {f : Values → Bool} (hf : Controls t f)
    (correct : ∀ r c : Fin 6, f (sample r c) = table r c) : range 12 ⊆ t := by
  have rows (r : Fin 6) : r.val ∈ t := by
    by_contra h
    obtain ⟨s, c, hr, hs⟩ := row_witness r
    have hle := hf (sample r c) (sample s c) (fun i hi => by
      have hne : i ≠ r.val := fun he => h (he ▸ hi)
      simp only [sample, hne, false_or, Bool.le_iff_imp, decide_eq_true_eq]
      exact Or.inr)
    rw [correct, correct, hr, hs] at hle
    exact (by decide : ¬ true ≤ false) hle
  have cols (c : Fin 6) : 6 + c.val ∈ t := by
    by_contra h
    obtain ⟨d, r, hc, hd⟩ := col_witness c
    have hle := hf (sample r c) (sample r d) (fun i hi => by
      have hne : i ≠ 6 + c.val := fun he => h (he ▸ hi)
      simp only [sample, hne, or_false, Bool.le_iff_imp, decide_eq_true_eq]
      exact Or.inl)
    rw [correct, correct, hc, hd] at hle
    exact (by decide : ¬ true ≤ false) hle
  intro i hi
  have hlt := mem_range.mp hi
  by_cases h : i < 6
  · exact rows ⟨i, h⟩
  · let c : Fin 6 := ⟨i - 6, by omega⟩
    simpa [c, Nat.add_sub_of_le (show 6 ≤ i by omega)] using cols c

theorem lower (C : Circuit) (hm : Monotone2 C) (hb : NestedCover.ReadsBack 12 C)
    (hr : Represents table C) : 11 ≤ C.size := by
  have hB : Back 12 C.gates := by
    intro j hj i hi
    apply hb j hj i
    simpa only [NestedCover.gateAt, List.getD_eq_getElem _ _ hj] using hi
  have hout : C.output < 12 + C.gates.length := by
    by_contra! h
    have good := hr (0 : Fin 6) (5 : Fin 6)
    change (C.gates.foldl addValue (oneEach (0 : Fin 6) (5 : Fin 6))).getD C.output false = true at good
    have hlen : (C.gates.foldl addValue (oneEach (0 : Fin 6) (5 : Fin 6))).length ≤ C.output := by
      rw [exec_length]
      simpa [oneEach] using h
    rw [List.getD_eq_default _ _ hlen] at good
    exact Bool.false_ne_true good
  have hp : Controls {C.output} (fun x => x C.output) := fun x y h => h _ (by simp)
  obtain ⟨t, _, hcard, hmono⟩ := eliminate 12 C.gates hB hm {C.output}
    (by simpa using hout) _ hp
  have hsample (r c : Fin 6) : execute 12 C.gates (sample r c) C.output = table r c := by
    rw [sample_eq, exec_eval _ _ _ (by simp [oneEach])]
    exact hr r c
  have hcover := card_le_card (cover_inputs hmono hsample)
  simp only [card_range] at hcover
  simp only [card_singleton] at hcard
  change 11 ≤ C.gates.length
  omega

end PEqualNP.Outside.L_meta_133896

theorem PEqualNP.Outside.L_meta_133896 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9281844448 (6 * i.val + j.val)) C →
  11 ≤ C.size) := by
  exact PEqualNP.Outside.L_meta_133896.lower
