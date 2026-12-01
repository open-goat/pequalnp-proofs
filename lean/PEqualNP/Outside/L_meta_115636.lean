import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115636_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private abbrev Bin (α : Type) := Bool → α → α → α
private abbrev Action (α : Type) := Bool × α × α

private def out {α : Type} (op : Bin α) (g : Action α) : α :=
  op g.1 g.2.1 g.2.2

private def reads {α : Type} (g : Action α) (a : α) : Prop :=
  g.2.1 = a ∨ g.2.2 = a

private def valid {α : Type} (op : Bin α) (fresh : Bool) :
    Set α → List (Action α) → Prop
  | _, [] => True
  | s, g :: gs =>
    g.2.1 ∈ s ∧ g.2.2 ∈ s ∧ (fresh = true → out op g ∉ s) ∧
      valid op fresh (insert (out op g) s) gs

private def pool {α : Type} (op : Bin α) (s : Set α) (gs : List (Action α)) : Set α :=
  {a | a ∈ s ∨ ∃ g ∈ gs, out op g = a}

private lemma pool_cons {α : Type} (op : Bin α) (s : Set α) (g : Action α)
    (gs : List (Action α)) :
    pool op s (g :: gs) = pool op (insert (out op g) s) gs := by
  ext a
  simp only [pool, Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff]
  aesop

private lemma valid_snoc {α : Type} {op : Bin α} {s : Set α} {gs : List (Action α)}
    (h : valid op false s gs) (g : Action α)
    (hu : g.2.1 ∈ pool op s gs) (hv : g.2.2 ∈ pool op s gs) :
    valid op false s (gs ++ [g]) := by
  induction gs generalizing s with
  | nil =>
    simpa [valid, pool] using And.intro hu hv
  | cons a gs ih =>
    rw [pool_cons] at hu hv
    exact ⟨h.1, h.2.1, h.2.2.1, ih h.2.2.2 hu hv⟩

private lemma pins_in_pool {α : Type} {op : Bin α} {fresh : Bool} {s : Set α}
    {gs : List (Action α)} (h : valid op fresh s gs) {g : Action α} (hg : g ∈ gs) :
    g.2.1 ∈ pool op s gs ∧ g.2.2 ∈ pool op s gs := by
  induction gs generalizing s with
  | nil => simp at hg
  | cons a gs ih =>
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨Or.inl h.1, Or.inl h.2.1⟩
    · rw [pool_cons]
      exact ih h.2.2.2 hg

-- A homomorphic image of a trace can omit every result already available.
private lemma map_trace {α β : Type} (op : Bin α) (op' : Bin β) (f : α → β)
    (hom : ∀ b u v, f (op b u v) = op' b (f u) (f v))
    (charge : Action α → Bool) (fresh : Bool) (gs : List (Action α))
    (s : Set α) (t : Set β) (h : valid op fresh s gs)
    (seedMap : ∀ a ∈ s, f a ∈ t)
    (skip : ∀ g ∈ gs, charge g = false → ∀ u : Set β, t ⊆ u →
      f g.2.1 ∈ u → f g.2.2 ∈ u → f (out op g) ∈ u) :
    ∃ qs, valid op' true t qs ∧ qs.length ≤ gs.countP charge ∧
      ∀ a ∈ pool op s gs, f a ∈ pool op' t qs := by
  classical
  induction gs generalizing s t with
  | nil =>
    refine ⟨[], trivial, Nat.zero_le _, ?_⟩
    simpa [pool] using seedMap
  | cons g gs ih =>
    let a := out op g
    let q : Action β := (g.1, f g.2.1, f g.2.2)
    have eq : out op' q = f a := (hom _ _ _).symm
    have hs {u : Set β} (ht : t ⊆ u) (ha : f a ∈ u) :
        ∀ x ∈ insert a s, f x ∈ u := by
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact ha
      · exact ht (seedMap x hx)
    have tailSkip {u : Set β} (ht : t ⊆ u) :
        ∀ g ∈ gs, charge g = false → ∀ v : Set β, u ⊆ v →
          f g.2.1 ∈ v → f g.2.2 ∈ v → f (out op g) ∈ v :=
      fun b hb hc v huv => skip b (List.mem_cons_of_mem _ hb) hc v (ht.trans huv)
    by_cases ha : f a ∈ t
    · obtain ⟨qs, hv, hl, hh⟩ :=
        ih (insert a s) t h.2.2.2 (hs (Set.Subset.rfl) ha) (tailSkip (Set.Subset.rfl))
      refine ⟨qs, hv, ?_, ?_⟩
      · cases hc : charge g <;> simp [hc] <;> omega
      · rw [pool_cons]
        exact hh
    · have hcharge : charge g = true := by
        cases hc : charge g with
        | true => rfl
        | false =>
          exact False.elim (ha (skip g (by simp) hc t (Set.Subset.rfl)
            (seedMap _ h.1) (seedMap _ h.2.1)))
      have hkeep : t ⊆ insert (out op' q) t := Set.subset_insert _ _
      have hn : f a ∈ insert (out op' q) t := by simp [← eq]
      obtain ⟨qs, hv, hl, hh⟩ :=
        ih (insert a s) (insert (out op' q) t) h.2.2.2 (hs hkeep hn) (tailSkip hkeep)
      refine ⟨q :: qs, ⟨seedMap _ h.1, seedMap _ h.2.1, fun _ => ?_, hv⟩, ?_, ?_⟩
      · rwa [eq]
      · simp [hcharge]
        omega
      · rw [pool_cons, pool_cons]
        exact hh

private abbrev Sig (n : ℕ) := (Fin n → Bool) → Bool

private def binary (b u v : Bool) : Bool := if b then u || v else u && v

private def bop (n : ℕ) : Bin (Sig n) := fun b u v x => binary b (u x) (v x)

private def fixed (n : ℕ) (b : Bool) : Sig n := fun _ => b

private def lit {n : ℕ} (i : Fin n) (b : Bool) : Sig n := fun x => x i == b

private def seed (n : ℕ) : Set (Sig n) :=
  {u | (∃ b, u = fixed n b) ∨ ∃ i b, u = lit i b}

private lemma fixed_mem (n : ℕ) (b : Bool) : fixed n b ∈ seed n :=
  Or.inl ⟨b, rfl⟩

private lemma lit_mem {n : ℕ} (i : Fin n) (b : Bool) : lit i b ∈ seed n :=
  Or.inr ⟨i, b, rfl⟩

private lemma binary_control (b u : Bool) :
    binary b b u = b ∧ binary b u b = b := by
  cases b <;> cases u <;> decide

private lemma binary_neutral (b u : Bool) :
    binary b (!b) u = u ∧ binary b u (!b) = u := by
  cases b <;> cases u <;> decide

private lemma binary_same (b u : Bool) : binary b u u = u := by
  cases b <;> cases u <;> decide

private lemma binary_compl (b u : Bool) : binary b u (!u) = b := by
  cases b <;> cases u <;> decide

private lemma fixed_pin {n : ℕ} {S : Set (Sig n)} (hS : seed n ⊆ S)
    (b d : Bool) (u : Sig n) (hu : u ∈ S) :
    bop n b (fixed n d) u ∈ S ∧ bop n b u (fixed n d) ∈ S := by
  by_cases h : d = b
  · subst d
    have h₁ : bop n b (fixed n b) u = fixed n b := funext fun x => (binary_control b (u x)).1
    have h₂ : bop n b u (fixed n b) = fixed n b := funext fun x => (binary_control b (u x)).2
    rw [h₁, h₂]
    exact ⟨hS (fixed_mem _ _), hS (fixed_mem _ _)⟩
  · have hd : d = !b := by cases b <;> cases d <;> simp_all
    subst d
    have h₁ : bop n b (fixed n (!b)) u = u := funext fun x => (binary_neutral b (u x)).1
    have h₂ : bop n b u (fixed n (!b)) = u := funext fun x => (binary_neutral b (u x)).2
    rw [h₁, h₂]
    exact ⟨hu, hu⟩

private lemma lit_compl {n : ℕ} (i : Fin n) (b : Bool) (x : Fin n → Bool) :
    lit i (!b) x = !(lit i b x) := by
  unfold lit
  cases b <;> cases x i <;> decide

private lemma out_lits_same_var {n : ℕ} (i : Fin n) (b c d : Bool) :
    out (bop n) (b, lit i c, lit i d) ∈ seed n := by
  by_cases h : c = d
  · subst d
    have e : out (bop n) (b, lit i c, lit i c) = lit i c :=
      funext fun x => binary_same b (lit i c x)
    rw [e]
    exact lit_mem i c
  · have hd : d = !c := by cases c <;> cases d <;> simp_all
    subst d
    have e : out (bop n) (b, lit i c, lit i (!c)) = fixed n b := by
      funext x
      change binary b (lit i c x) (lit i (!c) x) = b
      rw [lit_compl]
      exact binary_compl _ _
    rw [e]
    exact fixed_mem n b

private lemma fresh_outputs {α : Type} {op : Bin α} {S : Set α} {gs : List (Action α)}
    (h : valid op true S gs) :
    ∀ g ∈ gs, out op g ∉ S := by
  induction gs generalizing S with
  | nil => simp
  | cons a gs ih =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact h.2.2.1 rfl
    · intro he
      exact ih h.2.2.2 g hg (Set.mem_insert_of_mem _ he)

private lemma first_pins {n : ℕ} {g : Action (Sig n)} {gs : List (Action (Sig n))}
    (h : valid (bop n) true (seed n) (g :: gs)) :
    ∃ i j : Fin n, ∃ b c : Bool, i ≠ j ∧ g.2.1 = lit i b ∧ g.2.2 = lit j c := by
  rcases g with ⟨p, u, v⟩
  rcases h with ⟨hu, hv, hf, _⟩
  rcases hu with ⟨b, rfl⟩ | ⟨i, b, rfl⟩
  · exact False.elim (hf rfl ((fixed_pin (Set.Subset.rfl) p b v hv).1))
  rcases hv with ⟨c, rfl⟩ | ⟨j, c, rfl⟩
  · exact False.elim (hf rfl ((fixed_pin (Set.Subset.rfl) p c (lit i b) (lit_mem i b)).2))
  refine ⟨i, j, b, c, ?_, rfl, rfl⟩
  rintro rfl
  exact hf rfl (out_lits_same_var i p b c)

private lemma opposite_reads {n : ℕ} {gs : List (Action (Sig n))}
    (h : valid (bop n) true (seed n) gs) {g : Action (Sig n)} (hg : g ∈ gs)
    {i : Fin n} {b : Bool} (hr : reads g (lit i b)) :
    ¬ reads g (lit i (!b)) := by
  have hne : lit i b ≠ lit i (!b) := by
    intro he
    have hw := congrFun he (fun _ => b)
    cases b <;> simp [lit] at hw
  intro hs
  apply fresh_outputs h g hg
  rcases g with ⟨p, u, v⟩
  rcases hr with he | he <;> rcases hs with hf | hf
  · exact False.elim (hne (he.symm.trans hf))
  · dsimp at he hf
    subst u
    subst v
    exact out_lits_same_var i p b (!b)
  · dsimp at he hf
    subst u
    subst v
    exact out_lits_same_var i p (!b) b
  · exact False.elim (hne (he.symm.trans hf))

private def high {n : ℕ} : Sig n :=
  fun x => decide (2 ≤ (List.ofFn x).count true)

private def goalSig {n : ℕ} (b : Bool) : Sig n := fun x => high x == b

private lemma goal_true {n : ℕ} : goalSig (n := n) true = high := by
  funext x
  unfold goalSig
  cases high x <;> rfl

private lemma goal_false {n : ℕ} : goalSig (n := n) false = fun x => !(high x) := by
  funext x
  unfold goalSig
  cases high x <;> rfl

private lemma spare {n : ℕ} (s : Finset (Fin n)) (h : s.card < n) :
    ∃ i, i ∉ s := by
  by_contra! h'
  have he : (Finset.univ : Finset (Fin n)) ⊆ s := fun i _ => h' i
  have hc := Finset.card_le_card he
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  omega

private def edge {n : ℕ} (i k : Fin n) (b : Bool) : Fin n → Bool :=
  fun j => decide (j = k ∨ j = i ∧ b = true)

private lemma edge_at {n : ℕ} {i k : Fin n} (h : i ≠ k) (b : Bool) :
    edge i k b i = b := by cases b <;> simp [edge, h]

private lemma edge_away {n : ℕ} {i k j : Fin n} (h : j ≠ i) (b : Bool) :
    edge i k b j = decide (j = k) := by simp [edge, h]

private def rises {n : ℕ} (x y : Fin n → Bool) (u : Sig n) : Prop :=
  u x = false ∧ u y = true

private lemma rises_binary (b a₀ a₁ d₀ d₁ : Bool) :
    binary b a₀ d₀ = false → binary b a₁ d₁ = true →
      (a₀ = false ∧ a₁ = true) ∨ (d₀ = false ∧ d₁ = true) := by
  cases b <;> cases a₀ <;> cases a₁ <;> cases d₀ <;> cases d₁ <;> decide

private lemma rises_lit {n : ℕ} {i k : Fin n} (hik : i ≠ k) (b : Bool) :
    ∀ u ∈ seed n, rises (edge i k (!b)) (edge i k b) u → u = lit i b := by
  intro u hu hr
  rcases hu with ⟨c, rfl⟩ | ⟨j, c, rfl⟩
  · exact False.elim (Bool.false_ne_true (hr.1.symm.trans hr.2))
  · by_cases hi : j = i
    · subst j
      have ht := hr.2
      change (edge i k b i == c) = true at ht
      rw [edge_at hik] at ht
      rw [beq_iff_eq.mp ht]
    · obtain ⟨hx, hy⟩ := hr
      change (edge i k (!b) j == c) = false at hx
      change (edge i k b j == c) = true at hy
      rw [edge_away hi] at hx hy
      exact False.elim (Bool.false_ne_true (hx.symm.trans hy))

private lemma rising_read {n : ℕ} {gs : List (Action (Sig n))} {s : Set (Sig n)}
    {fresh : Bool} (h : valid (bop n) fresh s gs) (x y : Fin n → Bool) (lit₀ : Sig n)
    (hs : ∀ u ∈ s, rises x y u → u = lit₀) {t : Sig n}
    (ht : t ∈ pool (bop n) s gs) (hn : t ∉ s) (hr : rises x y t) :
    ∃ g ∈ gs, reads g lit₀ := by
  induction gs generalizing s with
  | nil => exact False.elim (hn (by simpa [pool] using ht))
  | cons g gs ih =>
    by_cases hg : rises x y (out (bop n) g)
    · have hh := rises_binary g.1 (g.2.1 x) (g.2.1 y) (g.2.2 x) (g.2.2 y) hg.1 hg.2
      exact ⟨g, by simp, hh.elim (fun e => Or.inl (hs _ h.1 e))
        (fun e => Or.inr (hs _ h.2.1 e))⟩
    · rw [pool_cons] at ht
      have hs' : ∀ u ∈ insert (out (bop n) g) s, rises x y u → u = lit₀ := by
        intro u hu hru
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · exact False.elim (hg hru)
        · exact hs _ hu hru
      have hn' : t ∉ insert (out (bop n) g) s := by
        intro he
        rcases Set.mem_insert_iff.mp he with rfl | he
        · exact hg hr
        · exact hn he
      obtain ⟨a, ha, hr⟩ := ih h.2.2.2 hs' ht hn'
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

private lemma high_edge {n : ℕ} {i k : Fin n} (hik : i ≠ k) (b : Bool) :
    high (edge i k b) = b := by
  unfold high
  rw [List.count_ofFn]
  cases b
  · have h : Finset.univ.filter (fun j => edge i k false j = true) = {k} := by
      ext j
      simp [edge]
    rw [h]
    simp
  · have h : Finset.univ.filter (fun j => edge i k true j = true) = {i, k} := by
      ext j
      simp [edge, or_comm]
    rw [h]
    simp [hik]

private lemma goal_rises {n : ℕ} {i k : Fin n} (hik : i ≠ k) (b : Bool) :
    rises (edge i k (!b)) (edge i k b) (goalSig b) := by
  simp only [rises, goalSig, high_edge hik]
  cases b <;> decide

private lemma second_index {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : ∃ k, i ≠ k := by
  obtain ⟨k, hk⟩ := spare {i} (by simp; omega)
  exact ⟨k, fun e => hk (by simp [e])⟩

private lemma goal_not_seed {n : ℕ} (hn : 2 ≤ n) (b : Bool) : goalSig b ∉ seed n := by
  rintro (⟨d, hd⟩ | ⟨i, d, hd⟩)
  · let i : Fin n := ⟨0, by omega⟩
    obtain ⟨k, hik⟩ := second_index hn i
    have h := goal_rises hik b
    rw [hd] at h
    exact Bool.false_ne_true (h.1.symm.trans h.2)
  · obtain ⟨j, hij⟩ := second_index hn i
    have h := goal_rises hij.symm b
    rw [hd] at h
    obtain ⟨hx, hy⟩ := h
    change (edge j i (!b) i == d) = false at hx
    change (edge j i b i == d) = true at hy
    rw [edge_away hij] at hx hy
    exact Bool.false_ne_true (hx.symm.trans hy)

private noncomputable def kept {n : ℕ} (i : Fin n) (g : Action (Sig n)) : Bool := by
  classical exact decide (¬ (reads g (lit i false) ∨ reads g (lit i true)))

private lemma kept_false {n : ℕ} {i : Fin n} {g : Action (Sig n)} :
    kept i g = false ↔ ∃ b, reads g (lit i b) := by
  classical
  simp only [kept, decide_eq_false_iff_not, not_not]
  constructor
  · rintro (h | h)
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  · rintro ⟨b, hb⟩
    cases b
    · exact Or.inl hb
    · exact Or.inr hb

private lemma length_of_two {α : Type} {s : List α} {a b : α}
    (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b) : 2 ≤ s.length := by
  cases s with
  | nil => simp at ha
  | cons c s =>
    cases s with
    | nil =>
      have ea : a = c := by simpa using ha
      have eb : b = c := by simpa using hb
      exact False.elim (hne (ea.trans eb.symm))
    | cons d s => simp

-- A first gate combining two different variables blocks one sensitive edge of
-- either of its literals. That literal must be read again; so must its opposite.
private lemma three_reads {n : ℕ} (hn : 3 ≤ n) {qs : List (Action (Sig n))}
    (hv : valid (bop n) true (seed n) qs)
    (ht : ∀ b, goalSig b ∈ pool (bop n) (seed n) qs) :
    ∃ i : Fin n, qs.countP (kept i) + 3 ≤ qs.length := by
  cases qs with
  | nil =>
    exact False.elim (goal_not_seed (n := n) (by omega) true (by simpa [pool] using ht true))
  | cons g gs =>
    obtain ⟨i, j, b, c, hij, hp, hq⟩ := first_pins hv
    have hg : reads g (lit i b) := Or.inl hp
    obtain ⟨r, hr⟩ := spare ({i, j} : Finset (Fin n)) (by simp [hij]; omega)
    have hr' : r ≠ i ∧ r ≠ j := by simpa using hr
    obtain ⟨k, hik, hk⟩ : ∃ k : Fin n, i ≠ k ∧ (decide (j = k) == c) = g.1 := by
      by_cases he : (true == c) = g.1
      · exact ⟨j, hij, by simpa using he⟩
      · have hb : (false == c) = g.1 := by
          generalize g.1 = p at he ⊢
          cases c <;> cases p <;> simp_all
        exact ⟨r, hr'.1.symm, by simpa [hr'.2.symm] using hb⟩
    have hconst (d : Bool) : out (bop n) g (edge i k d) = g.1 := by
      change binary g.1 (g.2.1 (edge i k d)) (g.2.2 (edge i k d)) = g.1
      have hpin : g.2.2 (edge i k d) = g.1 := by
        rw [hq]
        change (edge i k d j == c) = g.1
        rwa [edge_away hij.symm]
      rw [hpin]
      exact (binary_control g.1 _).2
    have hquiet : ¬ rises (edge i k (!b)) (edge i k b) (out (bop n) g) := by
      intro ⟨hx, hy⟩
      rw [hconst] at hx hy
      exact Bool.false_ne_true (hx.symm.trans hy)
    have ht' := ht b
    rw [pool_cons] at ht'
    have hrise := goal_rises hik b
    have hnew : goalSig b ∉ insert (out (bop n) g) (seed n) := by
      intro he
      rcases Set.mem_insert_iff.mp he with he | he
      · exact hquiet (he ▸ hrise)
      · exact goal_not_seed (by omega) b he
    have hsole : ∀ u ∈ insert (out (bop n) g) (seed n),
        rises (edge i k (!b)) (edge i k b) u → u = lit i b := by
      intro u hu hb
      rcases Set.mem_insert_iff.mp hu with rfl | hu
      · exact False.elim (hquiet hb)
      · exact rises_lit hik b u hu hb
    obtain ⟨a, ha, haread⟩ :=
      rising_read hv.2.2.2 _ _ _ hsole ht' hnew hrise
    obtain ⟨d, hd, hdread⟩ :=
      rising_read hv _ _ _ (rises_lit hik (!b)) (ht (!b)) (goal_not_seed (by omega) _)
        (goal_rises hik (!b))
    have hd' : d ∈ gs := by
      rcases List.mem_cons.mp hd with rfl | he
      · exact False.elim (opposite_reads hv (by simp) hg hdread)
      · exact he
    have hne : a ≠ d := by
      rintro rfl
      exact opposite_reads hv hd haread hdread
    have hcg : kept i g = false := kept_false.mpr ⟨b, hg⟩
    have hca : kept i a = false := kept_false.mpr ⟨b, haread⟩
    have hcd : kept i d = false := kept_false.mpr ⟨!b, hdread⟩
    have hlen : 2 ≤ (gs.filter fun a => ¬kept i a).length :=
      length_of_two (by simp [ha, hca]) (by simp [hd', hcd]) hne
    have hsum := List.length_eq_countP_add_countP (kept i) (l := gs)
    rw [List.countP_eq_length_filter (p := fun a => ¬kept i a)] at hsum
    refine ⟨i, ?_⟩
    simp [hcg]
    omega

private def extend {n : ℕ} (i : Fin (n + 1)) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.insertNth (α := fun _ => Bool) i false x

private def restrictSig {n : ℕ} (i : Fin (n + 1)) (f : Sig (n + 1)) : Sig n :=
  fun x => f (extend i x)

private lemma restrict_lit_at {n : ℕ} (i : Fin (n + 1)) (b : Bool) :
    restrictSig i (lit i b) = fixed n (false == b) := by
  funext x
  simp [restrictSig, lit, extend, fixed]

private lemma seed_restrict {n : ℕ} (i : Fin (n + 1)) :
    ∀ a ∈ seed (n + 1), restrictSig i a ∈ seed n := by
  rintro a (⟨b, rfl⟩ | ⟨j, b, rfl⟩)
  · exact fixed_mem n b
  · by_cases hj : j = i
    · subst j
      rw [restrict_lit_at]
      exact fixed_mem n _
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      have h : restrictSig i (lit (i.succAbove k) b) = lit k b := by
        funext x
        simp [restrictSig, lit, extend]
      exact h ▸ lit_mem k b

private lemma count_extend {n : ℕ} (i : Fin (n + 1)) (x : Fin n → Bool) :
    (List.ofFn (extend i x)).count true = (List.ofFn x).count true := by
  rw [List.count_ofFn, List.count_ofFn]
  have he : Finset.univ.filter (fun j => extend i x j = true) =
      (Finset.univ.filter (fun k => x k = true)).image i.succAbove := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hj
      have hne : j ≠ i := by
        rintro rfl
        simp [extend] at hj
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
      exact ⟨k, by simpa [extend] using hj, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      simpa [extend] using hk
  rw [he, Finset.card_image_of_injective]
  exact Fin.succAbove_right_injective

private lemma goal_restrict {n : ℕ} (i : Fin (n + 1)) (b : Bool) :
    restrictSig i (goalSig b) = goalSig b := by
  funext x
  simp only [restrictSig, goalSig, high, count_extend]

private lemma erase_three {n : ℕ} (hn : 3 ≤ n + 1)
    {gs : List (Action (Sig (n + 1)))} (hv : valid (bop (n + 1)) true (seed (n + 1)) gs)
    (ht : ∀ b, goalSig b ∈ pool (bop (n + 1)) (seed (n + 1)) gs) :
    ∃ qs, valid (bop n) true (seed n) qs ∧ qs.length + 3 ≤ gs.length ∧
      ∀ b, goalSig b ∈ pool (bop n) (seed n) qs := by
  obtain ⟨i, hi⟩ := three_reads hn hv ht
  have hs : ∀ g ∈ gs, kept i g = false → ∀ u : Set (Sig n), seed n ⊆ u →
      restrictSig i g.2.1 ∈ u → restrictSig i g.2.2 ∈ u → restrictSig i (out (bop (n + 1)) g) ∈ u := by
    intro g _ h u hu ha hb
    obtain ⟨b, hread⟩ := kept_false.mp h
    change bop n g.1 (restrictSig i g.2.1) (restrictSig i g.2.2) ∈ u
    rcases hread with h₁ | h₂
    · rw [h₁, restrict_lit_at]
      exact (fixed_pin hu _ _ _ hb).1
    · rw [h₂, restrict_lit_at]
      exact (fixed_pin hu _ _ _ ha).2
  obtain ⟨qs, hq, hl, hh⟩ :=
    map_trace (bop (n + 1)) (bop n) (restrictSig i) (fun _ _ _ => rfl)
      (kept i) true gs (seed (n + 1)) (seed n) hv (seed_restrict i) hs
  exact ⟨qs, hq, by omega, fun b => goal_restrict i b ▸ hh _ (ht b)⟩

private def bit (w : List Bool) (i : ℕ) : Bool := w.getD i false

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map (bit w))]

private def run (gs : List Gate) (w : List Bool) : List Bool := gs.foldl step w

private lemma run_snoc (gs : List Gate) (g : Gate) (w : List Bool) :
    run (gs ++ [g]) w = step (run gs w) g := by simp [run]

private lemma run_length (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (step w g)).length = w.length + (g :: gs).length
    rw [ih]
    simp [step]
    omega

private lemma bit_step_eq {w : List Bool} {j : ℕ} (h : w.length = j) (g : Gate) :
    bit (step w g) j = g.op.eval (g.inputs.map (bit w)) := by
  subst j
  simp [bit, step, List.getD_eq_getElem?_getD]

private lemma bit_step_ne {w : List Bool} {i j : ℕ} (h : w.length = j)
    (hi : i ≠ j) (g : Gate) : bit (step w g) i = bit w i := by
  subst j
  simp only [bit, step, List.getD_eq_getElem?_getD]
  by_cases hb : i < w.length
  · rw [List.getElem?_append_left hb]
  · have hl : (w ++ [g.op.eval (g.inputs.map (bit w))]).length ≤ i := by
      simp
      omega
    rw [List.getElem?_eq_none_iff.mpr hl, List.getElem?_eq_none_iff.mpr (by omega)]

private def inputs {n : ℕ} (x : Fin n → Bool) : List Bool :=
  List.ofFn x ++ List.ofFn fun i => !x i

private def wire {n : ℕ} (gs : List Gate) (i : ℕ) : Sig n :=
  fun x => bit (run gs (inputs x)) i

private lemma wire_nil {n i : ℕ} : wire (n := n) [] i ∈ seed n := by
  by_cases h : i < n
  · refine Or.inr ⟨⟨i, h⟩, true, ?_⟩
    funext x
    have hx : i < (List.ofFn x).length := by simpa using h
    simp [wire, run, bit, inputs, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hx, lit, h]
  · by_cases hi : i < n + n
    · have h' : i - n < n := by omega
      refine Or.inr ⟨⟨i - n, h'⟩, false, ?_⟩
      funext x
      have hx : (List.ofFn x).length ≤ i := by simp; omega
      simp [wire, run, bit, inputs, List.getD_eq_getElem?_getD,
        List.getElem?_append_right hx, lit, h']
    · refine Or.inl ⟨false, ?_⟩
      funext x
      have hx : (inputs x).length ≤ i := by simp [inputs]; omega
      simp [wire, run, bit, List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr hx, fixed]

private def gateSignal {n : ℕ} (gs : List Gate) (g : Gate) : Sig n :=
  fun x => g.op.eval (g.inputs.map fun i => wire gs i x)

private def kind (b : Bool) : GateOp := if b then .or else .and

private lemma pool_prefix {α : Type} (op : Bin α) (s : Set α) (qs ts : List (Action α)) :
    pool op s qs ⊆ pool op s (qs ++ ts) := by
  rintro a (ha | ⟨g, hg, rfl⟩)
  · exact Or.inl ha
  · exact Or.inr ⟨g, List.mem_append_left _ hg, rfl⟩

private lemma represent_gate {n : ℕ} (b : Bool) (pins : List ℕ) (hlen : pins.length ≤ 2)
    (gs : List Gate) (qs : List (Action (Sig n))) (hv : valid (bop n) false (seed n) qs)
    (hw : ∀ i, wire (n := n) gs i ∈ pool (bop n) (seed n) qs) :
    ∃ ts, valid (bop n) false (seed n) ts ∧ ts.length ≤ qs.length + 1 ∧
      pool (bop n) (seed n) qs ⊆ pool (bop n) (seed n) ts ∧
      gateSignal gs ⟨kind b, pins⟩ ∈ pool (bop n) (seed n) ts := by
  cases pins with
  | nil =>
    have h : gateSignal (n := n) gs ⟨kind b, []⟩ = fixed n (!b) := by
      funext x
      cases b <;> rfl
    exact ⟨qs, hv, by omega, Set.Subset.rfl, h ▸ (Or.inl (fixed_mem n (!b)))⟩
  | cons i pins =>
    cases pins with
    | nil =>
      have h : gateSignal (n := n) gs ⟨kind b, [i]⟩ = wire gs i := by
        funext x
        cases b <;> simp [gateSignal, kind, GateOp.eval]
      exact ⟨qs, hv, by omega, Set.Subset.rfl, h ▸ hw i⟩
    | cons j pins =>
      cases pins with
      | nil =>
        let q : Action (Sig n) := (b, wire gs i, wire gs j)
        have h : gateSignal (n := n) gs ⟨kind b, [i, j]⟩ = out (bop n) q := by
          funext x
          cases b <;> simp [gateSignal, kind, GateOp.eval, q, out, bop, binary]
        refine ⟨qs ++ [q], valid_snoc hv q (hw i) (hw j), by simp,
          pool_prefix _ _ _ _, ?_⟩
        rw [h]
        exact Or.inr ⟨q, by simp, rfl⟩
      | cons k pins =>
        simp at hlen

private lemma represent {n : ℕ} (gs : List Gate)
    (ok : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∃ qs, valid (bop n) false (seed n) qs ∧ qs.length ≤ gs.length ∧
      ∀ i, wire (n := n) gs i ∈ pool (bop n) (seed n) qs := by
  induction gs using List.reverseRecOn with
  | nil =>
    exact ⟨[], trivial, Nat.le_refl _, fun _ => Or.inl wire_nil⟩
  | append_singleton gs g ih =>
    obtain ⟨qs, hv, hlen, hw⟩ := ih (fun a ha => ok a (List.mem_append_left _ ha))
    obtain ⟨hg, hpin⟩ := ok g (by simp)
    obtain ⟨b, hb⟩ : ∃ b : Bool, g.op = kind b := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg
      · exact ⟨false, hg⟩
      · exact ⟨true, hg⟩
    rcases g with ⟨p, pins⟩
    dsimp at hb
    subst p
    obtain ⟨ts, ht, htl, hsub, hval⟩ := represent_gate b pins hpin gs qs hv hw
    refine ⟨ts, ht, by simp; omega, ?_⟩
    intro i
    have hwlen (x : Fin n → Bool) : (run gs (inputs x)).length = n + n + gs.length := by
      simp [run_length, inputs]
    by_cases hi : i = n + n + gs.length
    · have e : wire (n := n) (gs ++ [⟨kind b, pins⟩]) i =
          gateSignal gs ⟨kind b, pins⟩ := by
        funext x
        subst i
        unfold wire gateSignal
        rw [run_snoc, bit_step_eq (hwlen x)]
        rfl
      rwa [e]
    · have e : wire (n := n) (gs ++ [⟨kind b, pins⟩]) i = wire gs i := by
        funext x
        unfold wire
        rw [run_snoc, bit_step_ne (hwlen x) hi]
      rw [e]
      exact hsub (hw i)

private lemma fresh_ne_pins {α : Type} {op : Bin α} {s : Set α} {gs : List (Action α)}
    (hv : valid op true s gs) {g : Action α} (hg : g ∈ gs) :
    g.2.1 ≠ out op g ∧ g.2.2 ≠ out op g := by
  induction gs generalizing s with
  | nil => simp at hg
  | cons a gs ih =>
    rcases List.mem_cons.mp hg with rfl | hg
    · refine ⟨fun h => hv.2.2.1 rfl (h ▸ hv.1), fun h => hv.2.2.1 rfl (h ▸ hv.2.1)⟩
    · exact ih hv.2.2.2 hg

private lemma pool_closed {α : Type} {op : Bin α} {fresh : Bool} {s t : Set α}
    {gs : List (Action α)} (hv : valid op fresh s gs) (hst : s ⊆ t)
    (hc : ∀ g ∈ gs, g.2.1 ∈ t → g.2.2 ∈ t → out op g ∈ t) :
    pool op s gs ⊆ t := by
  induction gs generalizing s with
  | nil =>
    intro a ha
    exact hst (by simpa [pool] using ha)
  | cons g gs ih =>
    rw [pool_cons]
    apply ih hv.2.2.2
    · intro a ha
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · exact hc g (by simp) (hst hv.1) (hst hv.2.1)
      · exact hst ha
    · exact fun a ha => hc a (List.mem_cons_of_mem _ ha)

private lemma one_spare {α : Type} [DecidableEq α] [Nonempty α] (used seen : List α)
    (hnd : used.Nodup) (hs : ∀ a ∈ used, a ∈ seen) (hl : seen.length ≤ used.length + 1) :
    ∃ z, ∀ a ∈ seen, a ∈ used ++ [z] := by
  have hsub : used.toFinset ⊆ seen.toFinset := by
    intro a ha
    simpa using hs a (List.mem_toFinset.mp ha)
  have hc : (seen.toFinset \ used.toFinset).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset hsub, List.toFinset_card_of_nodup hnd]
    have hcard := List.toFinset_card_le seen
    omega
  obtain ⟨z, hz⟩ := Finset.card_le_one_iff_subset_singleton.mp hc
  refine ⟨z, ?_⟩
  intro a ha
  by_cases hu : a ∈ used
  · exact List.mem_append_left _ hu
  · have h : a ∈ seen.toFinset \ used.toFinset := Finset.mem_sdiff.mpr (by simpa using And.intro ha hu)
    simp [Finset.mem_singleton.mp (hz h)]

-- Only the six middle-layer inputs of the three-variable cube are needed.
private abbrev Mask := BitVec 6

private def sample (j : Fin 6) (i : Fin 3) : Bool :=
  match j.val with
  | 0 => i == 0
  | 1 => !(i == 2)
  | 2 => i == 1
  | 3 => !(i == 0)
  | 4 => i == 2
  | _ => !(i == 1)

private def pack (u : Sig 3) : Mask :=
  (BitVec.ofBoolListLE (List.ofFn fun j : Fin 6 => u (sample j))).cast (by simp)

private def maskOp (c : Bool) (a b : Mask) : Mask := if c then a ||| b else a &&& b

private def basis : List Mask := [0, 63, 7, 14, 28, 56, 49, 35]

private lemma pack_bit (u : Sig 3) {i : ℕ} (hi : i < 6) :
    (pack u).getLsbD i = u (sample ⟨i, hi⟩) := by
  rw [pack, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, dite_eq_left, Option.getD_some]

private lemma pack_op (c : Bool) (a b : Sig 3) :
    pack (bop 3 c a b) = maskOp c (pack a) (pack b) := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  cases c <;> simp [pack_bit _ hi, maskOp, bop, binary]

private lemma pack_constants : ∀ b : Bool, pack (fixed 3 b) ∈ basis := by decide

private lemma pack_literals : ∀ (i : Fin 3) (b : Bool), pack (lit i b) ∈ basis := by decide

private lemma pack_seed : ∀ a ∈ seed 3, pack a ∈ {r | r ∈ basis} := by
  rintro a (⟨b, rfl⟩ | ⟨i, b, rfl⟩)
  · exact pack_constants b
  · exact pack_literals i b

private lemma pack_A : pack (goalSig (n := 3) true) = 42 := by decide

private lemma pack_B : pack (goalSig (n := 3) false) = 21 := by decide

private def pairsA : List (Mask × Mask) :=
  [(2, 40), (8, 34), (10, 32), (10, 34), (10, 40), (34, 40),
    (43, 46), (43, 58), (43, 62), (46, 58), (46, 59), (47, 58)]

private def pairsB : List (Mask × Mask) :=
  [(1, 20), (4, 17), (5, 16), (5, 17), (5, 20), (17, 20),
    (23, 29), (23, 53), (23, 61), (29, 53), (29, 55), (31, 53)]

private def pairMakes (r a b : Mask) : Bool :=
  (a &&& b == r) || (a ||| b == r)

private lemma pairMakes_self (c : Bool) (a b : Mask) : pairMakes (maskOp c a b) a b = true := by
  cases c <;> simp [pairMakes, maskOp]

private def allMasks (p : Mask → Bool) : Bool :=
  (List.range 64).all fun z => p (BitVec.ofNat 6 z)

private lemma allMasks_at {p : Mask → Bool} (h : allMasks p = true) (m : Mask) : p m = true := by
  have hm : m.toNat ∈ List.range 64 := List.mem_range.mpr m.isLt
  have hp := List.all_eq_true.mp h m.toNat hm
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using hp

private def pairCheck (r : Mask) (ps : List (Mask × Mask)) : Bool :=
  allMasks fun a => allMasks fun b =>
    (a == r) || (b == r) || !(pairMakes r a b) || ps.contains (a, b) || ps.contains (b, a)

set_option maxHeartbeats 3000000 in
private lemma pairCheckA : pairCheck 42 pairsA = true := by decide

set_option maxHeartbeats 3000000 in
private lemma pairCheckB : pairCheck 21 pairsB = true := by decide

private lemma pair_of_result {r : Mask} {ps : List (Mask × Mask)}
    (h : pairCheck r ps = true) (c : Bool) {a b : Mask} (ha : a ≠ r) (hb : b ≠ r)
    (e : maskOp c a b = r) : (a, b) ∈ ps ∨ (b, a) ∈ ps := by
  have hp := allMasks_at (allMasks_at h a) b
  have he : pairMakes r a b = true := e ▸ pairMakes_self c a b
  simpa [ha, hb, he] using hp

private def chosen (p q : Mask × Mask) : List Mask := [p.1, p.2, q.1, q.2, 42, 21]

private def chosenCheck (p q : Mask × Mask) : Bool :=
  decide (chosen p q).Nodup && (chosen p q).all fun r => !(basis.contains r)

private lemma chosen_checked : pairsA.all (fun p => pairsB.all (chosenCheck p)) = true := by decide

private lemma chosen_properties {p q : Mask × Mask} (hp : p ∈ pairsA) (hq : q ∈ pairsB) :
    (chosen p q).Nodup ∧ ∀ r ∈ chosen p q, r ∉ basis := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp chosen_checked p hp) q hq
  obtain ⟨hnd, hs⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨of_decide_eq_true hnd, ?_⟩
  intro r hr
  have hn := List.all_eq_true.mp hs r hr
  simpa using hn

-- Bit r records that r can be produced using the indicated mask and a basis mask.
private def withBasis : Array Nat := #[9295992615474315393, 9368050209780695171,
    9513854248253669509, 9802084625479139471,
    10385301290740629649, 11538222795615928499, 13871087403130699989, 9259401385777070299,
    9439553615330066689, 9367496021560558339, 10088071962476725509, 9799841587398741259,
    12682277288432161041, 11529355784093741347, 13835198793844314437, 9223512776490668427,
    9298244382010441729, 9370301977390678019, 9513854213902630917, 9802084591128477709,
    10421329539087007761, 11574251045038260275, 13871086853388566597, 9259400836030857417,
    10016005574778487041, 9943947979968872707, 10088063168615089157, 9799832791456809993,
    12682136554181824529, 11529215049038172195, 13835058058788683845, 9223372039287619721,
    10448985042607669249, 11674034518586556419, 14125611205582127109, 9802225923460694029,
    10385371732230799377, 11538363682891235377, 13871158067153862737, 9259542168362549457,
    10592687329707557121, 11673483074850521347, 14699974605095830789, 9799983465200878857,
    12682366352900493329, 11529392076030480417, 13835270282501181505, 9223513916804452481,
    15099162179984752641, 11712455264497106947, 14162976420330012677, 9838957845280784397,
    15037800635062812689, 11575095475863289905, 13889382742968238145, 9260245293164658881,
    15780894573594673409, 12322411539045810435, 14772088269948584965, 9872453367526065161,
    17366161642680750097, 11601835598918193185, 13907397141745123393, 9295992615474315393]

private def fromBasis (r : Mask) : Bool := Nat.testBit 18125722463278059999 r.toNat

private def withOne (a r : Mask) : Bool :=
  (withBasis[a.toNat]?.getD 0).testBit r.toNat

private lemma fromBasis_checked :
    basis.all (fun a => basis.all (fun b => fromBasis (a &&& b) && fromBasis (a ||| b))) = true := by
  decide

set_option maxHeartbeats 2000000 in
private lemma withOne_checked :
    allMasks (fun a => basis.all (fun b => withOne a (a &&& b) && withOne a (a ||| b))) = true := by
  decide

private lemma fromBasis_op (c : Bool) {a b : Mask} (ha : a ∈ basis) (hb : b ∈ basis) :
    fromBasis (maskOp c a b) = true := by
  have h := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (List.all_eq_true.mp fromBasis_checked a ha) b hb)
  cases c
  · exact h.1
  · exact h.2

private lemma withOne_op (c : Bool) (a : Mask) {b : Mask} (hb : b ∈ basis) :
    withOne a (maskOp c a b) = true := by
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (allMasks_at withOne_checked a) b hb)
  cases c
  · exact h.1
  · exact h.2

private def canMake (r : Mask) (s : List Mask) : Bool :=
  fromBasis r || s.any (fun a => withOne a r || s.any (pairMakes r a))

private lemma canMake_op (c : Bool) {a b : Mask} {s : List Mask}
    (ha : a ∈ basis ++ s) (hb : b ∈ basis ++ s) :
    canMake (maskOp c a b) s = true := by
  have comm : maskOp c a b = maskOp c b a := by
    cases c <;> simp [maskOp, BitVec.and_comm, BitVec.or_comm]
  obtain ha | ha := List.mem_append.mp ha
  · obtain hb | hb := List.mem_append.mp hb
    · exact Bool.or_eq_true_iff.mpr (Or.inl (fromBasis_op c ha hb))
    · rw [comm]
      exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
        ⟨b, hb, Bool.or_eq_true_iff.mpr (Or.inl (withOne_op c b ha))⟩))
  · apply Bool.or_eq_true_iff.mpr
    right
    refine List.any_eq_true.mpr ⟨a, ha, Bool.or_eq_true_iff.mpr ?_⟩
    obtain hb | hb := List.mem_append.mp hb
    · exact Or.inl (withOne_op c a hb)
    · exact Or.inr (List.any_eq_true.mpr ⟨b, hb, pairMakes_self c a b⟩)

private def collect : Nat → List Mask → List Mask → List Mask
  | 0, _, s => s
  | k + 1, todo, s =>
    let yes := todo.filter fun r => canMake r s
    if yes.isEmpty then s else
      collect k (todo.filter fun r => !(yes.contains r)) (yes ++ s)

private def allowedMasks (p q : Mask × Mask) (z : Mask) : List Mask := chosen p q ++ [z]

private def closure (p q : Mask × Mask) (z : Mask) : List Mask :=
  collect 3 ((allowedMasks p q z).filter fun r => !(basis.contains r)) []

private def trial (p q : Mask × Mask) (z : Mask) : Bool :=
  let closed := closure p q z
  ((allowedMasks p q z).all fun r => basis.contains r || closed.contains r || !(canMake r closed)) &&
    (!(closed.contains 42) || !(closed.contains 21))

private def trialLine (p q : Mask × Mask) : Bool := allMasks (trial p q)

private def trials : Bool := pairsA.all (fun p => pairsB.all (trialLine p))

-- The two target gates require four different nonliteral parents. At most one
-- other mask is available. The finite check certifies a closed set of masks
-- missing at least one target for every choice of parents and extra mask.
private lemma mask_floor (test : trials = true) {gs : List (Action Mask)}
    (hv : valid maskOp true {r | r ∈ basis} gs)
    (hA : (42 : Mask) ∈ pool maskOp {r | r ∈ basis} gs)
    (hB : (21 : Mask) ∈ pool maskOp {r | r ∈ basis} gs) : 8 ≤ gs.length := by
  by_contra! hsmall
  have nA : (42 : Mask) ∉ basis := by decide
  have nB : (21 : Mask) ∉ basis := by decide
  obtain ⟨a, ha, ea⟩ := hA.resolve_left nA
  obtain ⟨b, hb, eb⟩ := hB.resolve_left nB
  have hpa := fresh_ne_pins hv ha
  have hpb := fresh_ne_pins hv hb
  rw [ea] at hpa
  rw [eb] at hpb
  have ga := pair_of_result pairCheckA a.1 hpa.1 hpa.2 ea
  have gb := pair_of_result pairCheckB b.1 hpb.1 hpb.2 eb
  obtain ⟨p, hp, hpp⟩ : ∃ p ∈ pairsA, p = (a.2.1, a.2.2) ∨ p = (a.2.2, a.2.1) := by
    rcases ga with he | he
    · exact ⟨_, he, Or.inl rfl⟩
    · exact ⟨_, he, Or.inr rfl⟩
  obtain ⟨q, hq, hqq⟩ : ∃ q ∈ pairsB, q = (b.2.1, b.2.2) ∨ q = (b.2.2, b.2.1) := by
    rcases gb with he | he
    · exact ⟨_, he, Or.inl rfl⟩
    · exact ⟨_, he, Or.inr rfl⟩
  have hpp' : p.1 ∈ pool maskOp {r | r ∈ basis} gs ∧ p.2 ∈ pool maskOp {r | r ∈ basis} gs := by
    rcases hpp with rfl | rfl
    · exact pins_in_pool hv ha
    · exact (pins_in_pool hv ha).symm
  have hqq' : q.1 ∈ pool maskOp {r | r ∈ basis} gs ∧ q.2 ∈ pool maskOp {r | r ∈ basis} gs := by
    rcases hqq with rfl | rfl
    · exact pins_in_pool hv hb
    · exact (pins_in_pool hv hb).symm
  obtain ⟨hnd, hnot⟩ := chosen_properties hp hq
  have hmade : ∀ r ∈ chosen p q, r ∈ gs.map (out maskOp) := by
    intro r hr
    have hin : r ∈ pool maskOp {r | r ∈ basis} gs := by
      simp only [chosen, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hpp'.1
      · exact hpp'.2
      · exact hqq'.1
      · exact hqq'.2
      · exact hA
      · exact hB
    obtain ⟨g, hg, rfl⟩ := hin.resolve_left (hnot r hr)
    exact List.mem_map.mpr ⟨g, hg, rfl⟩
  obtain ⟨z, hz⟩ := one_spare (chosen p q) (gs.map (out maskOp)) hnd hmade (by
    simp [chosen]
    omega)
  let s := closure p q z
  have htrial : trial p q z = true :=
    allMasks_at (List.all_eq_true.mp (List.all_eq_true.mp test p hp) q hq) z
  obtain ⟨hclosed, hblock⟩ := Bool.and_eq_true_iff.mp htrial
  have hsub : pool maskOp {r | r ∈ basis} gs ⊆ {r | r ∈ basis ++ s} := by
    apply pool_closed hv
    · exact fun r hr => List.mem_append_left _ hr
    · intro g hg hu hv'
      have h := List.all_eq_true.mp hclosed (out maskOp g) (hz _ (List.mem_map_of_mem hg))
      have hm : canMake (out maskOp g) s = true := canMake_op g.1 hu hv'
      simpa [s, show canMake (out maskOp g) (closure p q z) = true from hm] using h
  have ha' : (42 : Mask) ∈ basis ++ s := hsub hA
  have hb' : (21 : Mask) ∈ basis ++ s := hsub hB
  have has := (List.mem_append.mp ha').resolve_left nA
  have hbs := (List.mem_append.mp hb').resolve_left nB
  change (!(s.contains 42) || !(s.contains 21)) = true at hblock
  have eA : s.contains (42 : Mask) = true := List.contains_iff_mem.mpr has
  have eB : s.contains (21 : Mask) = true := List.contains_iff_mem.mpr hbs
  have he := congrArg₂ (fun a b : Bool => !a || !b) eA eB
  exact Bool.false_ne_true (he.symm.trans hblock)

private lemma base_floor (test : trials = true) {gs : List (Action (Sig 3))}
    (hv : valid (bop 3) true (seed 3) gs)
    (ht : ∀ b, goalSig b ∈ pool (bop 3) (seed 3) gs) : 8 ≤ gs.length := by
  obtain ⟨qs, hq, hl, hh⟩ :=
    map_trace (bop 3) maskOp pack pack_op (fun _ => true) true gs (seed 3)
      {r | r ∈ basis} hv pack_seed (by simp)
  have hA := hh _ (ht true)
  have hB := hh _ (ht false)
  rw [pack_A] at hA
  rw [pack_B] at hB
  have hb := mask_floor test hq hA hB
  have hlen : qs.length ≤ gs.length := by simpa using hl
  omega

private lemma floor (test : trials = true) (n : ℕ) (hn : 3 ≤ n)
    (gs : List (Action (Sig n))) (hv : valid (bop n) true (seed n) gs)
    (ht : ∀ b, goalSig b ∈ pool (bop n) (seed n) gs) : 3 * n - 1 ≤ gs.length := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 3 ≤ n
    · obtain ⟨qs, hq, hl, hqs⟩ := erase_three hn hv ht
      have hb := ih h qs hq hqs
      omega
    · have he : n = 2 := by omega
      subst n
      exact base_floor test hv ht

private lemma concrete_floor (test : trials = true) {n : ℕ} (hn : 3 ≤ n)
    (C : Circuit) (hm : Monotone2 C) (i j : ℕ) (hi : wire C.gates i = high (n := n))
    (hj : wire C.gates j = fun x => !(high (n := n) x)) : 3 * n - 1 ≤ C.size := by
  obtain ⟨gs, hg, hlen, hw⟩ := represent C.gates hm
  obtain ⟨qs, hq, hl, hh⟩ :=
    map_trace (bop n) (bop n) id (fun _ _ _ => rfl) (fun _ => true)
      false gs (seed n) (seed n) hg (fun _ h => h) (by simp)
  have ht (b : Bool) : goalSig b ∈ pool (bop n) (seed n) qs := by
    cases b
    · rw [goal_false, ← hj]
      exact hh _ (hw j)
    · rw [goal_true, ← hi]
      exact hh _ (hw i)
  have hf := floor test n hn qs hq ht
  have hql : qs.length ≤ gs.length := by simpa using hl
  exact hf.trans (hql.trans hlen)

-- Split the closed finite computation so each row is reduced independently.
set_option maxHeartbeats 3000000 in
private lemma trialA01 : pairsB.all (trialLine (2, 40)) = true := by decide

set_option maxHeartbeats 3000000 in
private lemma trialA02 : pairsB.all (trialLine (8, 34)) = true := by decide

set_option maxHeartbeats 3000000 in
private lemma trialA03 : pairsB.all (trialLine (10, 32)) = true := by decide

set_option maxHeartbeats 3000000 in
private lemma trialA04 : pairsB.all (trialLine (10, 34)) = true := by decide

set_option maxHeartbeats 3000000 in
private lemma trialA05 : pairsB.all (trialLine (10, 40)) = true := by decide

set_option maxHeartbeats 3000000 in
private lemma trialA06 : pairsB.all (trialLine (34, 40)) = true := by decide

set_option maxHeartbeats 3000000 in
private lemma trialA07 : pairsB.all (trialLine (43, 46)) = true := by decide

set_option maxHeartbeats 3000000 in
private lemma trialA08 : pairsB.all (trialLine (43, 58)) = true := by decide

set_option maxHeartbeats 3000000 in
private lemma trialA09 : pairsB.all (trialLine (43, 62)) = true := by decide

set_option maxHeartbeats 3000000 in
private lemma trialA10 : pairsB.all (trialLine (46, 58)) = true := by decide

set_option maxHeartbeats 3000000 in
private lemma trialA11 : pairsB.all (trialLine (46, 59)) = true := by decide

set_option maxHeartbeats 3000000 in
private lemma trialA12 : pairsB.all (trialLine (47, 58)) = true := by decide

private lemma trials_checked : trials = true := by
  simp only [trials, pairsA, List.all_cons, List.all_nil, Bool.and_true, trialA01, trialA02,
    trialA03, trialA04, trialA05, trialA06, trialA07, trialA08, trialA09, trialA10, trialA11, trialA12]

end PEqualNP.Outside.L_meta_115636_aux

theorem PEqualNP.Outside.L_meta_115636 :
    ∀ n : ℕ, 3 ≤ n → ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 3 * n - 2 ∧ ∃ i j : ℕ,
      (∀ x : Fin n → Bool, (C.wires (List.ofFn x ++ List.ofFn fun k => !x k)).getD i false =
        decide (2 ≤ (List.ofFn x).count true)) ∧
      (∀ x : Fin n → Bool, (C.wires (List.ofFn x ++ List.ofFn fun k => !x k)).getD j false =
        !decide (2 ≤ (List.ofFn x).count true)) := by
  intro n hn
  rintro ⟨C, hC, hsize, i, j, hi, hj⟩
  have hb := PEqualNP.Outside.L_meta_115636_aux.concrete_floor
    PEqualNP.Outside.L_meta_115636_aux.trials_checked hn C hC i j (funext hi) (funext hj)
  omega
