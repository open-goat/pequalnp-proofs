import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61413

def step {β : Type*} (pool : Set (Set β)) (g : Set β × Set β × Bool) : Set (Set β) :=
  pool ∪ {s | g.1 ∈ pool ∧ g.2.1 ∈ pool ∧
    s = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}

theorem sources {β : Type*} (gs : List (Set β × Set β × Bool)) (pool : Set (Set β))
    (t : Set β) (ht : t ∈ gs.foldl step pool) :
    ∃ s : Finset (Set β), s.card ≤ gs.length + 1 ∧ (∀ a ∈ s, a ∈ pool) ∧
    ∀ p q : β, (∀ a ∈ s, p ∈ a → q ∈ a) → p ∈ t → q ∈ t := by
  classical
  induction gs generalizing pool with
  | nil =>
    refine ⟨{t}, by simp, ?_, ?_⟩
    · simpa using ht
    · exact fun p q h => h t (by simp)
  | cons g tail ih =>
    obtain ⟨s, hs, hb, hm⟩ := ih (step pool g) ht
    let v := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1
    by_cases use : v ∈ s ∧ v ∉ pool
    · obtain ⟨ha, hb', _⟩ := (hb v use.1).resolve_left use.2
      let u := insert g.1 (insert g.2.1 (s.erase v))
      refine ⟨u, ?_, ?_, ?_⟩
      · have h₁ := Finset.card_insert_le g.1 (insert g.2.1 (s.erase v))
        have h₂ := Finset.card_insert_le g.2.1 (s.erase v)
        have h₃ := Finset.card_erase_add_one use.1
        dsimp [u]
        omega
      · intro a h
        rcases Finset.mem_insert.mp h with rfl | h
        · exact ha
        rcases Finset.mem_insert.mp h with rfl | h
        · exact hb'
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp h
        rcases hb a hmem with h | h
        · exact h
        · exact (hne h.2.2).elim
      · intro p q h
        apply hm
        intro a hmem
        by_cases eq : a = v
        · subst a
          have l := h g.1 (by simp [u])
          have r := h g.2.1 (by simp [u])
          dsimp [v]
          split
          · exact fun hp => ⟨l hp.1, r hp.2⟩
          · exact Or.imp l r
        · exact h a (by simp [u, eq, hmem])
    · refine ⟨s, by simp only [List.length_cons]; omega, ?_, hm⟩
      intro a ha
      rcases hb a ha with h | h
      · exact h
      · have eq : a = v := h.2.2
        subst a
        by_contra hn
        exact use ⟨ha, hn⟩

theorem splitSources {α ρ κ : Type*} [DecidableEq α] (L : ρ → α) (R : κ → α)
    (s : Finset α) (hs : ∀ a ∈ s, (∃ b, a = L b) ∨ (∃ c, a = R c)) :
    ∃ (rows : List ρ) (cols : List κ), rows.length + cols.length ≤ s.card ∧
      ∀ a ∈ s, a ∈ rows.map L ++ cols.map R := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[], [], by simp, by simp⟩
  | @insert a s hnot ih =>
    obtain ⟨r, c, hnum, hcover⟩ := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
    rcases hs a (Finset.mem_insert_self _ _) with ⟨v, hv⟩ | ⟨v, hv⟩
    · refine ⟨v::r, c, ?_, ?_⟩
      · simp only [List.length_cons, Finset.card_insert_of_notMem hnot]; omega
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · simp [hv]
        · simpa only [List.map_cons, List.cons_append, List.mem_cons] using
            (Or.inr (a := x = L v) (hcover x hx))
    · refine ⟨r, v::c, ?_, ?_⟩
      · simp only [List.length_cons, Finset.card_insert_of_notMem hnot]; omega
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · simp [hv]
        · rcases List.mem_append.mp (hcover x hx) with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

abbrev Point := Fin 5 × Fin 5

def row (r : Set (Fin 5)) : Set Point := {p | p.1 ∈ r}

def col (c : Set (Fin 5)) : Set Point := {p | p.2 ∈ c}

def MonotoneFrom (L : List (Set Point)) (t : Set Point) : Prop :=
  ∀ p q : Point, (∀ A ∈ L, p ∈ A → q ∈ A) → p ∈ t → q ∈ t

theorem rowMono (r c : List (Set (Fin 5))) {t : Set Point}
    (h : MonotoneFrom (r.map row ++ c.map col) t) :
    ∀ i j : Fin 5, (∀ k, i ∈ r.get k → j ∈ r.get k) →
    ∀ y, (i,y) ∈ t → (j,y) ∈ t := by
  intro i j hrow y hi
  apply h (i,y) (j,y) _ hi
  intro A hA hp
  rcases List.mem_append.mp hA with hA | hA
  · obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hA
    obtain ⟨k, hkr⟩ := List.mem_iff_get.mp hR
    subst R
    exact hrow k hp
  · obtain ⟨C, _, rfl⟩ := List.mem_map.mp hA
    exact hp

theorem colMono (r c : List (Set (Fin 5))) {t : Set Point}
    (h : MonotoneFrom (r.map row ++ c.map col) t) :
    ∀ i j : Fin 5, (∀ k, i ∈ c.get k → j ∈ c.get k) →
    ∀ x, (x,i) ∈ t → (x,j) ∈ t := by
  intro i j hcol x hi
  apply h (x,i) (x,j) _ hi
  intro A hA hp
  rcases List.mem_append.mp hA with hA | hA
  · obtain ⟨R, _, rfl⟩ := List.mem_map.mp hA
    exact hp
  · obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hA
    obtain ⟨k, hkc⟩ := List.mem_iff_get.mp hC
    subst C
    exact hcol k hp

private theorem pad3 {m : ℕ} (s : Fin m → Set (Fin 5)) (hm : m ≤ 3) :
    ∃ code : Fin 5 → Fin 3 → Bool,
      ∀ i j, (∀ k, code i k = true → code j k = true) →
      ∀ k, i ∈ s k → j ∈ s k := by
  classical
  refine ⟨fun i k => if hk : k.val < m then decide (i ∈ s ⟨k.val, hk⟩)
    else false, ?_⟩
  intro i j h k hi
  have hk : k.val < 3 := by have := k.isLt; omega
  simpa [k.isLt] using h ⟨k.val, hk⟩ (by simp [k.isLt, hi])

theorem rowCode3 (r c : List (Set (Fin 5))) {t : Set Point}
    (hr : r.length ≤ 3) (h : MonotoneFrom (r.map row ++ c.map col) t) :
    ∃ code : Fin 5 → Fin 3 → Bool,
      ∀ i j, (∀ k, code i k = true → code j k = true) →
      ∀ y, (i,y) ∈ t → (j,y) ∈ t := by
  obtain ⟨code, hcode⟩ := pad3 r.get hr
  exact ⟨code, fun i j hij => rowMono r c h i j (hcode i j hij)⟩

theorem colCode3 (r c : List (Set (Fin 5))) {t : Set Point}
    (hc : c.length ≤ 3) (h : MonotoneFrom (r.map row ++ c.map col) t) :
    ∃ code : Fin 5 → Fin 3 → Bool,
      ∀ i j, (∀ k, code i k = true → code j k = true) →
      ∀ x, (x,i) ∈ t → (x,j) ∈ t := by
  obtain ⟨code, hcode⟩ := pad3 c.get hc
  exact ⟨code, fun i j hij => colMono r c h i j (hcode i j hij)⟩

theorem oneSideCode3 (r c : List (Set (Fin 5))) {t : Set Point}
    (hlen : r.length + c.length ≤ 7)
    (h : MonotoneFrom (r.map row ++ c.map col) t) :
    (∃ code : Fin 5 → Fin 3 → Bool,
      ∀ i j, (∀ k, code i k = true → code j k = true) →
      ∀ y, (i,y) ∈ t → (j,y) ∈ t) ∨
    (∃ code : Fin 5 → Fin 3 → Bool,
      ∀ i j, (∀ k, code i k = true → code j k = true) →
      ∀ x, (x,i) ∈ t → (x,j) ∈ t) := by
  by_cases hr : r.length ≤ 3
  · exact Or.inl (rowCode3 r c hr h)
  · exact Or.inr (colCode3 r c (by omega) h)

private abbrev Cube := Fin 3 → Bool

private abbrev CubeLE (a b : Cube) : Prop := ∀ k, a k = true → b k = true

private def Opposite (a : Cube) : Finset Cube :=
  Finset.univ.filter fun b => ¬ CubeLE a b ∧ ¬ CubeLE b a

private theorem opposite_card : ∀ a : Cube, (Opposite a).card ≤ 3 := by decide

theorem noCodeOfIsolated (s : Fin 5 → Set (Fin 5)) (i : Fin 5)
    (hinj : Function.Injective s)
    (hiso : ∀ j, j ≠ i → ¬ (s i ⊆ s j) ∧ ¬ (s j ⊆ s i)) :
    ¬ ∃ code : Fin 5 → Fin 3 → Bool,
      ∀ a b, (∀ k, code a k = true → code b k = true) → s a ⊆ s b := by
  rintro ⟨code, href⟩
  have he : Function.Injective code := by
    intro a b hab
    apply hinj
    apply Set.Subset.antisymm
    · apply href
      simp only [hab, imp_self, implies_true]
    · apply href
      simp only [hab, imp_self, implies_true]
  let J := (Finset.univ : Finset (Fin 5)).erase i
  have hcard : (J.image code).card = 4 := by
    rw [Finset.card_image_of_injective _ he]
    simp [J, Finset.card_erase_of_mem]
  have hle : J.image code ⊆ Opposite (code i) := by
    intro b hb
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    have hji := (Finset.mem_erase.mp hj).1
    obtain ⟨h1,h2⟩ := hiso j hji
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hc => h1 (href i j hc),
      fun hc => h2 (href j i hc)⟩
  have hBound := (Finset.card_le_card hle).trans (opposite_card (code i))
  omega

def matrixMask (n : ℕ) (a b : Fin 5) : Bool := Nat.testBit n (5 * a.val + b.val)

def matrixTarget (m : Fin 5 → Fin 5 → Bool) : Set Point :=
  {p | m p.1 p.2 = true}

abbrev DistinctNeighborhoods (m : Fin 5 → Fin 5 → Bool) : Prop :=
  ∀ a b, a = b ∨ ∃ k, m a k ≠ m b k

abbrev IsolatedNeighborhood (m : Fin 5 → Fin 5 → Bool) (i : Fin 5) : Prop :=
  ∀ j, j = i ∨ (∃ k, m i k = true ∧ m j k = false) ∧
    (∃ k, m j k = true ∧ m i k = false)

theorem noCodeOfIsolatedMatrix (m : Fin 5 → Fin 5 → Bool) (i : Fin 5)
    (hdiff : DistinctNeighborhoods m) (hiso : IsolatedNeighborhood m i) :
    ¬ ∃ code : Fin 5 → Fin 3 → Bool,
      ∀ a b, (∀ k, code a k = true → code b k = true) →
      ∀ k, m a k = true → m b k = true := by
  apply noCodeOfIsolated (fun a => { k | m a k = true }) i
  · intro a b hab
    rcases hdiff a b with h | ⟨k, hk⟩
    · exact h
    · exfalso
      have hh := Set.ext_iff.mp hab k
      change (m a k = true ↔ m b k = true) at hh
      exact hk (Bool.eq_iff_iff.mpr hh)
  · intro j hj
    obtain ⟨⟨k, hik, hjk⟩, ⟨l, hjl, hil⟩⟩ := (hiso j).resolve_left hj
    constructor
    · intro h
      have := h hik
      exact Bool.noConfusion (hjk.symm.trans this)
    · intro h
      have := h hjl
      exact Bool.noConfusion (hil.symm.trans this)

theorem noSupport (m : Fin 5 → Fin 5 → Bool) (i j : Fin 5)
    (hr : DistinctNeighborhoods m) (hri : IsolatedNeighborhood m i)
    (hc : DistinctNeighborhoods (fun a b => m b a))
    (hcj : IsolatedNeighborhood (fun a b => m b a) j)
    (r c : List (Set (Fin 5))) (hlen : r.length + c.length ≤ 7)
    (hsupp : MonotoneFrom (r.map row ++
      c.map col) (matrixTarget m)) : False := by
  rcases oneSideCode3 r c hlen hsupp with h | h
  · exact noCodeOfIsolatedMatrix m i hr hri h
  · exact noCodeOfIsolatedMatrix (fun a b => m b a) j hc hcj h

end PEqualNP.Outside.L_meta_61413

open PEqualNP.Outside.L_meta_61413

theorem PEqualNP.Outside.L_meta_61413 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 30234019 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  classical
  rintro ⟨gs, hg, ht⟩
  let T : Set (Fin 5 × Fin 5) := {p | Nat.testBit 30234019 (5 * p.1.val + p.2.val) = true}
  let A : Set (Set (Fin 5 × Fin 5)) := {t |
    (∃ a : Set (Fin 5), t = row a) ∨
    (∃ a : Set (Fin 5), t = col a)}
  change T ∈ gs.foldl step A at ht
  obtain ⟨s, hs, hb, hm⟩ := sources gs A T ht
  obtain ⟨r, c, hr, hc⟩ :=
    splitSources row col s hb
  have hmono : MonotoneFrom (r.map row ++ c.map col) T :=
    fun p q h => hm p q (fun a ha => h a (hc a ha))
  exact noSupport (matrixMask 30234019) 0 0 (by decide) (by decide) (by decide) (by decide) r c (by omega) hmono
