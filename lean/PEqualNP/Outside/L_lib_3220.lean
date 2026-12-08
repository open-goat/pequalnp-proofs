import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

namespace PEqualNP.Outside.L_lib_3220_aux

open SimpleGraph
open Classical

abbrev Proper {V : Type} (G : SimpleGraph V) (f : V → Fin 3) :=
  ∀ i j : V, G.Adj i j → f i ≠ f j

abbrev Shatter {V : Type} (H : SimpleGraph V) :=
  ∀ S : SimpleGraph V, S ≤ H → ∃ G : SimpleGraph V,
    (∃ f : V → Fin 3, Proper G f) ∧ ∀ x y : V, H.Adj x y →
      ((∃ f : V → Fin 3, Proper G f ∧ f x = f y) ↔ ¬ S.Adj x y)

abbrev HasTriangle {V : Type} (H : SimpleGraph V) :=
  ∃ a b c : V, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a

abbrev HasBipartition {V : Type} (H : SimpleGraph V) :=
  ∃ f : V → Fin 2, ∀ a b : V, H.Adj a b → f a ≠ f b

theorem shatter_iff {V : Type} (H : SimpleGraph V) :
    Shatter H ↔ (∃ f : V → Fin 3, Proper H f) ∧
      ∀ x y, H.Adj x y → ∃ f : V → Fin 3,
        Proper (H.deleteEdges {s(x,y)}) f ∧ f x = f y := by
  classical
  constructor
  · intro hs
    have force (S : SimpleGraph V) (hle : S ≤ H) (G : SimpleGraph V)
        (hG : ∀ x y : V, H.Adj x y →
          ((∃ f : V → Fin 3, Proper G f ∧ f x = f y) ↔ ¬ S.Adj x y))
        (f : V → Fin 3) (hf : Proper G f) : Proper S f :=
      fun x y hxy hEq => (hG x y (hle hxy)).mp ⟨f, hf, hEq⟩ hxy
    constructor
    · obtain ⟨G, ⟨f, hf⟩, hG⟩ := hs H le_rfl
      exact ⟨f, force H le_rfl G hG f hf⟩
    · intro x y he
      let S := H.deleteEdges {s(x,y)}
      have hle : S ≤ H := H.deleteEdges_le _
      obtain ⟨G, _, hG⟩ := hs S hle
      obtain ⟨f, hf, hEq⟩ := (hG x y he).mpr (by simp [S, deleteEdges_adj])
      exact ⟨f, force S hle G hG f hf, hEq⟩
  · rintro ⟨⟨f, hf⟩, hw⟩ S hle
    -- For each absent edge, its single-deletion witness also colors the smaller graph.
    refine ⟨S, ⟨f, fun i j h => hf i j (hle h)⟩, ?_⟩
    intro x y he
    constructor
    · rintro ⟨g, hg, hEq⟩ hxy
      exact hg x y hxy hEq
    · intro hm
      obtain ⟨g, hg, hEq⟩ := hw x y he
      refine ⟨g, fun i j hij => hg i j ((deleteEdges_adj).2 ⟨hle hij, ?_⟩), hEq⟩
      intro h
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
      · exact hm hij
      · exact hm hij.symm

abbrev Ground (A B : Type) := (A ⊕ B) ⊕ Unit

abbrev left {A B : Type} (a : A) : Ground A B := .inl (.inl a)

abbrev right {A B : Type} (b : B) : Ground A B := .inl (.inr b)

abbrev apex {A B : Type} : Ground A B := .inr ()

def core {A B : Type} (a : A) (b : B) (keep : Bool) : SimpleGraph (Ground A B) where
  Adj x y :=
    match x, y with
    | .inl (.inl i), .inl (.inr j) => keep = true ∨ (i, j) ≠ (a, b)
    | .inl (.inr j), .inl (.inl i) => keep = true ∨ (i, j) ≠ (a, b)
    | _, _ => False
  symm := ⟨by rintro ((i | j) | ⟨⟩) ((i' | j') | ⟨⟩) <;> exact id⟩
  loopless := ⟨by rintro ((i | j) | ⟨⟩) <;> exact id⟩

def extension {A B : Type} (a : A) (b : B) (keep : Bool) :
    SimpleGraph (Ground A B) :=
  core a b keep ⊔ (edge (left a) apex ⊔ edge (right b) apex)

theorem extension_left_right {A B : Type} (a i : A) (b j : B) (keep : Bool) :
    (extension a b keep).Adj (left i) (right j) ↔ keep = true ∨ (i,j) ≠ (a,b) := by
  simp [extension, core, edge_adj, left, right, apex]

theorem extension_left_apex {A B : Type} (a i : A) (b : B) (keep : Bool) :
    (extension a b keep).Adj (left i) apex ↔ i = a := by
  simp [extension, core, edge_adj, left, right, apex]

theorem extension_right_apex {A B : Type} (a : A) (b j : B) (keep : Bool) :
    (extension a b keep).Adj (right j) apex ↔ j = b := by
  simp [extension, core, edge_adj, left, right, apex]

theorem extension_cases {A B : Type} {a : A} {b : B} {keep : Bool} {x y : Ground A B}
    (h : (extension a b keep).Adj x y) :
    (∃ i j, x = left i ∧ y = right j ∨ y = left i ∧ x = right j) ∨
      (x = left a ∧ y = apex ∨ y = left a ∧ x = apex) ∨
      (x = right b ∧ y = apex ∨ y = right b ∧ x = apex) := by
  rcases x with (⟨i | j⟩ | ⟨⟩) <;> rcases y with (⟨i' | j'⟩ | ⟨⟩) <;>
    simp_all [extension, core, edge_adj]

def baseColor {A B : Type} (c : Fin 3) : Ground A B → Fin 3
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr _ => c

theorem extension_shatter {A B : Type} (a : A) (b : B) (keep : Bool) :
    Shatter (extension a b keep) := by
  classical
  let H := extension a b keep
  have check (f : Ground A B → Fin 3) (S : SimpleGraph (Ground A B)) (hle : S ≤ H)
      (hs : ∀ i j, S.Adj (left i) (right j) → f (left i) ≠ f (right j))
      (hl : S.Adj (left a) apex → f (left a) ≠ f apex)
      (hr : S.Adj (right b) apex → f (right b) ≠ f apex) : Proper S f := by
    intro x y h
    rcases extension_cases (hle h) with ⟨i,j,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ |
      (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact hs i j h
    · exact (hs i j h.symm).symm
    · exact hl h
    · exact (hl h.symm).symm
    · exact hr h
    · exact (hr h.symm).symm
  have crossBase (c : Fin 3) (S : SimpleGraph (Ground A B)) :
      ∀ i j, S.Adj (left i) (right j) →
        baseColor (B := B) c (left i) ≠ baseColor (A := A) c (right j) :=
    fun _ _ _ => by change (0 : Fin 3) ≠ 1; decide
  apply (shatter_iff H).mpr
  refine ⟨⟨baseColor 2, check _ H le_rfl (crossBase 2 H)
    (fun _ => by change (0 : Fin 3) ≠ 2; decide)
    (fun _ => by change (1 : Fin 3) ≠ 2; decide)⟩, ?_⟩
  intro x y h
  have hc (i : A) (j : B) :
      ∃ f : Ground A B → Fin 3,
        Proper (H.deleteEdges {s(left i,right j)}) f ∧ f (left i) = f (right j) := by
    -- Recolor just the endpoints of the deleted cross edge and then color the apex.
    let l : A → Fin 3 := fun x => if x = i then 2 else 0
    let r : B → Fin 3 := fun y => if y = j then 2 else 1
    have ht : ∀ x y : Fin 3, ∃ c : Fin 3, x ≠ c ∧ y ≠ c := by decide
    obtain ⟨c, hca, hcb⟩ := ht (l a) (r b)
    let f : Ground A B → Fin 3 := fun x =>
      match x with | .inl (.inl a') => l a' | .inl (.inr b') => r b' | .inr _ => c
    refine ⟨f, check _ _ (H.deleteEdges_le _) ?_ (fun _ => hca) (fun _ => hcb), ?_⟩
    · intro i' j' h'
      by_cases hi : i' = i <;> by_cases hj : j' = j
      · subst i'; subst j'
        simp [deleteEdges_adj] at h'
      all_goals simp [f, l, r, left, right, hi, hj]
    · simp [f, l, r, left, right]
  have hl :
      ∃ f : Ground A B → Fin 3,
        Proper (H.deleteEdges {s(left a,apex)}) f ∧ f (left a) = f apex :=
    ⟨baseColor 0, check _ _ (H.deleteEdges_le _) (crossBase 0 _)
      (by simp [deleteEdges_adj]) (fun _ => by change (1 : Fin 3) ≠ 0; decide), rfl⟩
  have hr :
      ∃ f : Ground A B → Fin 3,
        Proper (H.deleteEdges {s(right b,apex)}) f ∧ f (right b) = f apex :=
    ⟨baseColor 1, check _ _ (H.deleteEdges_le _) (crossBase 1 _)
      (fun _ => by change (0 : Fin 3) ≠ 1; decide) (by simp [deleteEdges_adj]), rfl⟩
  have flip {x y : Ground A B}
      (w : ∃ f : Ground A B → Fin 3, Proper (H.deleteEdges {s(x,y)}) f ∧ f x = f y) :
      ∃ f : Ground A B → Fin 3, Proper (H.deleteEdges {s(y,x)}) f ∧ f y = f x := by
    obtain ⟨f, hf, hxy⟩ := w
    exact ⟨f, by rwa [Sym2.eq_swap], hxy.symm⟩
  rcases extension_cases h with ⟨i,j,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ |
    (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact hc i j
  · exact flip (hc i j)
  · exact hl
  · exact flip hl
  · exact hr
  · exact flip hr

theorem shatter_comap {V W : Type} {H : SimpleGraph V} (h : Shatter H)
    (e : W ↪ V) : Shatter (H.comap e) := by
  obtain ⟨⟨f, hf⟩, hdel⟩ := (shatter_iff H).mp h
  apply (shatter_iff (H.comap e)).mpr
  refine ⟨⟨f ∘ e, fun x y hxy => hf _ _ hxy⟩, ?_⟩
  intro x y he
  obtain ⟨g, hg, hEq⟩ := hdel (e x) (e y) he
  refine ⟨g ∘ e, fun i j hij => hg _ _ (deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp hij).1, ?_⟩), hEq⟩
  intro heq
  apply (deleteEdges_adj.mp hij).2
  simpa only [Set.mem_singleton_iff, Sym2.eq_iff, e.injective.eq_iff] using heq

theorem extension_triangle {A B : Type} (a : A) (b : B) :
    HasTriangle (extension a b true) :=
  ⟨left a, right b, apex, (extension_left_right a a b b true).2 (Or.inl rfl),
    (extension_right_apex a b b true).2 rfl,
    ((extension_left_apex a a b true).2 rfl).symm⟩

theorem extension_triangle_free {A B : Type} (a : A) (b : B) :
    ¬ HasTriangle (extension a b false) := by
  rintro ⟨x, y, z, hxy, hyz, hzx⟩
  rcases x with ((i | j) | ⟨⟩) <;> rcases y with ((i' | j') | ⟨⟩) <;>
    rcases z with ((i'' | j'') | ⟨⟩) <;>
    simp_all [extension, core, edge_adj]

theorem extension_not_bipartite {A B : Type} {a a' : A} {b b' : B}
    (ha : a' ≠ a) (hb : b' ≠ b) : ¬ HasBipartition (extension a b false) := by
  rintro ⟨f, hf⟩
  have h₁ := hf (left a) (right b') ((extension_left_right a a b b' false).2
    (Or.inr (by simp [hb])))
  have h₂ := hf (left a') (right b') ((extension_left_right a a' b b' false).2
    (Or.inr (by simp [ha])))
  have h₃ := hf (left a') (right b) ((extension_left_right a a' b b false).2
    (Or.inr (by simp [ha])))
  have h₄ := hf (right b) apex ((extension_right_apex a b b false).2 rfl)
  have h₅ := hf (left a) apex ((extension_left_apex a a b false).2 rfl)
  omega

def coreEdge {A B : Type} : A × B ↪ Sym2 (Ground A B) where
  toFun p := s(left p.1,right p.2)
  inj' := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    simpa [Sym2.eq_iff] using h

@[simp] theorem coreEdge_apply {A B : Type} (p : A × B) :
    coreEdge p = s(left p.1,right p.2) := rfl

theorem card_core {A B : Type} [Fintype A] [Fintype B] (a : A) (b : B) (keep : Bool) :
    (core a b keep).edgeFinset.card =
      Fintype.card A * Fintype.card B - (if keep then 0 else 1) := by
  classical
  let pairs : Finset (A × B) := if keep then Finset.univ else Finset.univ.erase (a,b)
  have hp (x : A) (y : B) : (x,y) ∈ pairs ↔ keep = true ∨ (x,y) ≠ (a,b) := by
    cases keep <;> simp [pairs]
  have hmap : (core a b keep).edgeFinset = pairs.map coreEdge := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeFinset, Finset.mem_map]
      rcases x with ((i | j) | ⟨⟩) <;> rcases y with ((i' | j') | ⟨⟩) <;>
        simp [core, hp, Prod.exists]
  rw [hmap, Finset.card_map]
  cases keep <;> simp [pairs]

theorem card_extension {A B : Type} [Fintype A] [Fintype B] (a : A) (b : B)
    (keep : Bool) :
    (extension a b keep).edgeFinset.card =
      Fintype.card A * Fintype.card B - (if keep then 0 else 1) + 2 := by
  classical
  unfold extension
  rw [← sup_assoc, card_edgeFinset_sup_edge, card_edgeFinset_sup_edge, card_core]
  · exact not_false
  · simp
  · simp [sup_adj, edge_adj]; exact not_false
  · simp

theorem balanced_product (t : Nat) : (t / 2) * (t - t / 2) = t ^ 2 / 4 := by
  have ht : t = t / 2 * 2 + t % 2 := by omega
  have hp : t % 2 = 0 ∨ t % 2 = 1 := by omega
  obtain h | h := hp
  · have hh : t ^ 2 = 4 * (t / 2 * (t - t / 2)) := by
      have hh : t - t / 2 = t / 2 := by omega
      nlinarith
    omega
  · have hh : t ^ 2 = 4 * (t / 2 * (t - t / 2)) + 1 := by
      have hh : t - t / 2 = t / 2 + 1 := by omega
      nlinarith
    omega

theorem witness (n : Nat) (hn : 5 ≤ n) (keep : Bool) :
    ∃ H : SimpleGraph (Fin n), Shatter H ∧
      (if keep then HasTriangle H else ¬ HasBipartition H ∧ ¬ HasTriangle H) ∧
      H.edgeFinset.card = (n - 1) ^ 2 / 4 + (if keep then 2 else 1) := by
  classical
  let p := (n - 1) / 2
  let q := n - 1 - p
  have hp : 2 ≤ p := by dsimp [p]; omega
  have hq : 2 ≤ q := by dsimp [q, p]; omega
  let a : Fin p := ⟨0, by omega⟩
  let b : Fin q := ⟨0, by omega⟩
  let a' : Fin p := ⟨1, hp⟩
  let b' : Fin q := ⟨1, hq⟩
  let G := extension a b keep
  have card_eq : Fintype.card (Fin n) = Fintype.card (Ground (Fin p) (Fin q)) := by
    simp; dsimp [q, p]; omega
  let e := Fintype.equivOfCardEq card_eq
  let H := G.comap e
  have iso : H ≃g G := ⟨e, Iff.rfl⟩
  refine ⟨H, shatter_comap (extension_shatter a b keep) e.toEmbedding, ?_, ?_⟩
  · cases hkeep : keep
    · simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro ⟨f, hf⟩
        apply extension_not_bipartite (a := a) (b := b) (a' := a') (b' := b') (by simp [a, a']) (by simp [b, b'])
        refine ⟨f ∘ e.symm, fun x y hxy => hf (e.symm x) (e.symm y) ?_⟩
        change G.Adj (e (e.symm x)) (e (e.symm y))
        simpa [G, hkeep] using hxy
      · rintro ⟨x, y, z, hxy, hyz, hzx⟩
        refine extension_triangle_free a b
          ⟨e x, e y, e z, ?_, ?_, ?_⟩
        all_goals
          first | change G.Adj (e x) (e y) at hxy; simpa [G,hkeep] using hxy
                | change G.Adj (e y) (e z) at hyz; simpa [G,hkeep] using hyz
                | change G.Adj (e z) (e x) at hzx; simpa [G,hkeep] using hzx
    · simp only [↓reduceIte]
      obtain ⟨x, y, z, hxy, hyz, hzx⟩ := extension_triangle a b
      refine ⟨e.symm x, e.symm y, e.symm z, ?_, ?_, ?_⟩
      · change G.Adj (e (e.symm x)) (e (e.symm y)); simpa [G,hkeep] using hxy
      · change G.Adj (e (e.symm y)) (e (e.symm z)); simpa [G,hkeep] using hyz
      · change G.Adj (e (e.symm z)) (e (e.symm x)); simpa [G,hkeep] using hzx
  · have hc : H.edgeFinset.card = G.edgeFinset.card := iso.card_edgeFinset_eq
    have hg : G.edgeFinset.card = p * q - (if keep then 0 else 1) + 2 := by
      simpa only [Fintype.card_fin] using card_extension a b keep
    have hpq : p * q = (n - 1) ^ 2 / 4 := balanced_product _
    have hpos : 1 ≤ p * q := Nat.mul_pos (by omega) (by omega)
    have hh : H.edgeFinset.card = (n - 1) ^ 2 / 4 + (if keep then 2 else 1) := by
      rw [hc, hg, ← hpq]
      cases keep <;> simp <;> omega
    exact hh

theorem bipartite_iff {V : Type} (G : SimpleGraph V) :
    HasBipartition G ↔ G.IsBipartite :=
  ⟨fun ⟨f, hf⟩ => ⟨⟨f, fun h => hf _ _ h⟩⟩, fun ⟨f⟩ => ⟨f, fun _ _ h => f.map_rel h⟩⟩

theorem no_triangle_iff {V : Type} (G : SimpleGraph V) :
    (¬ HasTriangle G) ↔ G.CliqueFree 3 := by
  constructor
  · intro hn s hs
    have hcard := hs.2
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < s.card)
    exact hn ⟨a,b,c, hs.1 ha hb hab, hs.1 hb hc hbc, hs.1 hc ha hac.symm⟩
  · rintro hf ⟨a, b, c, hab, hbc, hca⟩
    apply hf {a,b,c}
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | contradiction | assumption | exact Adj.symm (by assumption)
    · simp [hab.ne, hbc.ne, hca.ne.symm]

theorem mantel {V : Type} [Fintype V] (G : SimpleGraph V) (ht : ¬ HasTriangle G) :
    G.edgeFinset.card ≤ (Fintype.card V) ^ 2 / 4 := by
  rw [← turanNumber_two]
  exact ((no_triangle_iff G).mp ht).card_edgeFinset_le

theorem split_edges {V : Type} [Fintype V] (G : SimpleGraph V) (C : Finset V) :
    G.edgeFinset.card ≤
      ((G.induce (C : Set V)).edgeFinset.card + (G.induce ((Cᶜ : Finset V) : Set V)).edgeFinset.card) +
        ∑ x ∈ Cᶜ, (C.filter (G.Adj x)).card := by
  classical
  let I := {e ∈ G.edgeFinset | e.toFinset ⊆ C}
  let O := {e ∈ G.edgeFinset | e.toFinset ⊆ Cᶜ}
  let X := Cᶜ.biUnion fun x => (C.filter (G.Adj x)).image (fun y => s(x,y))
  have sub : G.edgeFinset ⊆ I ∪ O ∪ X := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy := mem_edgeFinset.mp he
      by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨he, by simpa [Sym2.toFinset_mk_eq, Finset.insert_subset_iff] using And.intro hx hy⟩))
      · apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_compl.mpr hy,
          Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx,hxy.symm⟩, Sym2.eq_swap⟩⟩
      · apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_compl.mpr hx,
          Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy,hxy⟩, rfl⟩⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨he, by simpa [Sym2.toFinset_mk_eq, Finset.insert_subset_iff] using And.intro hx hy⟩))
  have hI : I.card = (G.induce (C : Set V)).edgeFinset.card :=
    G.card_filter_edgeFinset_toFinset_subset C
  have hO : O.card = (G.induce ((Cᶜ : Finset V) : Set V)).edgeFinset.card :=
    G.card_filter_edgeFinset_toFinset_subset Cᶜ
  have hX : X.card ≤ ∑ x ∈ Cᶜ, (C.filter (G.Adj x)).card := calc
    X.card ≤ ∑ x ∈ Cᶜ, ((C.filter (G.Adj x)).image (fun y => s(x,y))).card :=
      Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun _ _ => Finset.card_image_le
  calc
    G.edgeFinset.card ≤ (I ∪ O ∪ X).card := Finset.card_le_card sub
    _ ≤ (I ∪ O).card + X.card := Finset.card_union_le _ _
    _ ≤ _ := by
      rw [← hI, ← hO]
      exact Nat.add_le_add (Finset.card_union_le _ _) hX

open SimpleGraph.Walk in
theorem shortest_odd {V : Type} {G : SimpleGraph V} (hn : ¬ HasBipartition G) :
    ∃ (v : V) (w : G.Walk v v), Odd w.length ∧
      ∀ (u : V) (p : G.Walk u u), Odd p.length → w.length ≤ p.length := by
  classical
  rw [bipartite_iff, isBipartite_iff_forall_walk_even_length] at hn
  push Not at hn
  obtain ⟨v, w, ho⟩ := hn
  let P (k : ℕ) := ∃ (u : V) (p : G.Walk u u), Odd p.length ∧ p.length = k
  have hP : ∃ k, P k := ⟨w.length, v, w, ho, rfl⟩
  obtain ⟨u, p, hp, he⟩ := Nat.find_spec hP
  exact ⟨u,p,hp,fun a q hq => he ▸ Nat.find_min' hP ⟨a,q,hq,rfl⟩⟩

theorem val_rotate (l : Nat) (i : Fin l) :
    (finRotate l i).val = (if i.val + 1 = l then 0 else i.val + 1) := by
  cases l with
  | zero => exact Fin.elim0 i
  | succ l =>
    rw [coe_finRotate]
    by_cases h : i = Fin.last l
    · subst i
      simp
    · rw [ite_eq_right h, ite_eq_right]
      intro he
      exact h (Fin.ext (by simp; omega))

open SimpleGraph.Walk in
theorem odd_walk_coordinates {V : Type} {G : SimpleGraph V} {v : V}
    (w : G.Walk v v) (hw : Odd w.length)
    (hmin : ∀ (u : V) (p : G.Walk u u), Odd p.length → w.length ≤ p.length) :
    Function.Injective (fun i : Fin w.length => w.getVert i) ∧
      (∀ i : Fin w.length, G.Adj (w.getVert i) (w.getVert (finRotate w.length i))) ∧
      (∀ i j : Fin w.length, G.Adj (w.getVert i) (w.getVert j) →
        j = finRotate w.length i ∨ i = finRotate w.length j) := by
  have hwmod : w.length % 2 = 1 := Nat.odd_iff.mp hw
  have arc (i j : Nat) (hij : i ≤ j) (hj : j ≤ w.length) :
      ∃ (p : G.Walk (w.getVert i) (w.getVert j)) (q : G.Walk (w.getVert j) (w.getVert i)),
        p.length = j - i ∧ q.length = w.length - j + i := by
    have e : (w.drop i).getVert (j-i) = w.getVert j := by
      rw [drop_getVert, Nat.add_sub_of_le hij]
    exact ⟨((w.drop i).take (j-i)).copy rfl e, (w.drop j).append (w.take i),
      by simp [Nat.min_eq_left (show j-i ≤ w.length-i by omega)],
      by simp [Nat.min_eq_left (hij.trans hj)]⟩
  have inj : Function.Injective (fun i : Fin w.length => w.getVert i) := by
    suffices noRep : ∀ i j : Fin w.length, i < j → w.getVert i ≠ w.getVert j by
      intro i j h
      rcases lt_trichotomy i j with hlt | hEq | hgt
      · exact (noRep _ _ hlt h).elim
      · exact hEq
      · exact (noRep _ _ hgt h.symm).elim
    intro i j hij he
    have hi := i.isLt
    have hj := j.isLt
    have hlt : i.val < j.val := hij
    obtain ⟨p,q,hp,hq⟩ := arc i j (by omega) (by omega)
    let p' := p.copy rfl he.symm
    let q' := q.copy rfl he
    have hp' : p'.length = j.val - i.val := by simpa [p'] using hp
    have hq' : q'.length = w.length - j.val + i.val := by simpa [q'] using hq
    by_cases h : Odd p'.length
    · have hbound := hmin _ p' h
      omega
    · have hod : Odd q'.length := by rw [Nat.odd_iff] at h ⊢; omega
      have hbound := hmin _ q' hod
      omega
  have next (i : Fin w.length) :
      (finRotate w.length i).val = (if i.val + 1 = w.length then 0 else i.val + 1) := by
    exact val_rotate _ _
  refine ⟨inj, fun i => ?_, ?_⟩
  · have h := w.adj_getVert_succ i.isLt
    rw [next]
    by_cases hi : i.val + 1 = w.length
    · simp [hi, getVert_zero] at h ⊢
      exact h
    · simpa [hi] using h
  · have ordered (i j : Fin w.length) (hij : i < j)
        (he : G.Adj (w.getVert i) (w.getVert j)) :
        j = finRotate w.length i ∨ i = finRotate w.length j := by
      by_contra hn
      push Not at hn
      have h1 : j.val ≠ i.val + 1 := by
        intro h
        have hj := j.isLt
        have hi : i.val + 1 ≠ w.length := by omega
        exact hn.1 (Fin.ext (by rw [next, ite_eq_right hi, h]))
      have h2 : i.val ≠ 0 ∨ j.val + 1 ≠ w.length := by
        by_contra hf
        push Not at hf
        exact hn.2 (Fin.ext (by rw [next]; simp [hf.1, hf.2]))
      have hij' : i.val < j.val := hij
      have hj := j.isLt
      obtain ⟨p,q,hp,hq⟩ := arc i j (by omega) (by omega)
      let p' := p.concat he.symm
      let q' := q.concat he
      have hp' : p'.length = j.val - i.val + 1 := by simp [p',hp]
      have hq' : q'.length = w.length - j.val + i.val + 1 := by simp [q',hq]
      by_cases h : Odd p'.length
      · have hb := hmin _ p' h
        omega
      · have hod : Odd q'.length := by rw [Nat.odd_iff] at h ⊢; omega
        have hb := hmin _ q' hod
        omega
    intro i j he
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact ordered i j hij he
    · exact (G.irrefl he).elim
    · exact (ordered j i hji he.symm).symm

theorem odd_walk_length_ge_five {V : Type} {G : SimpleGraph V} {v : V}
    (w : G.Walk v v) (hw : Odd w.length) (ht : ¬ HasTriangle G) : 5 ≤ w.length := by
  by_contra hn
  have hh : w.length = 1 ∨ w.length = 3 := by
    have := Nat.odd_iff.mp hw
    omega
  have h₀ : G.Adj (w.getVert 0) (w.getVert 1) := w.adj_getVert_succ (by omega)
  rcases hh with h | h
  · have he : w.getVert 1 = v := by simpa [h] using w.getVert_length
    exact G.irrefl (by simpa [he] using h₀ : G.Adj v v)
  · have h₁ : G.Adj (w.getVert 1) (w.getVert 2) := w.adj_getVert_succ (by omega)
    have h₂ : G.Adj (w.getVert 2) (w.getVert 3) := w.adj_getVert_succ (by omega)
    have he : w.getVert 3 = v := by simpa [h] using w.getVert_length
    exact ht ⟨v, w.getVert 1, w.getVert 2, by simpa using h₀, h₁, by simpa [he] using h₂⟩

theorem triangle_free_upper {V : Type} [Fintype V] (G : SimpleGraph V)
    (hb : ¬ HasBipartition G) (ht : ¬ HasTriangle G) :
    G.edgeFinset.card ≤ (Fintype.card V - 1) ^ 2 / 4 + 1 := by
  classical
  obtain ⟨v,w,hw,hmin⟩ := shortest_odd hb
  obtain ⟨hi, hstep, hchord⟩ := odd_walk_coordinates w hw hmin
  let k := w.length / 2
  have hk : w.length = 2 * k + 1 := by
    have := Nat.odd_iff.mp hw
    dsimp [k]; omega
  have hlen := odd_walk_length_ge_five w hw ht
  have hk2 : 2 ≤ k := by omega
  let pts : Fin w.length ↪ V := ⟨fun i => w.getVert i, hi⟩
  let C := (Finset.univ : Finset (Fin w.length)).map pts
  let r := (Cᶜ : Finset V).card
  have hc : C.card = w.length := by simp [C]
  have hr : r + w.length = Fintype.card V := by
    have hn := Finset.card_le_univ C
    rw [← hc]
    simp [r, Finset.card_compl, Nat.sub_add_cancel hn]
  have inside : (G.induce (C : Set V)).edgeFinset.card ≤ w.length := by
    rw [← G.card_filter_edgeFinset_toFinset_subset C]
    let E := (Finset.univ : Finset (Fin w.length)).image (fun i =>
      s(pts i,pts (finRotate w.length i)))
    have sub : {e ∈ G.edgeFinset | e.toFinset ⊆ C} ⊆ E := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        obtain ⟨hedge, hxy⟩ := Finset.mem_filter.mp he
        have hx := hxy (show x ∈ s(x,y).toFinset by simp)
        have hy := hxy (show y ∈ s(x,y).toFinset by simp)
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
        obtain rfl | rfl := hchord i j (mem_edgeFinset.mp hedge)
        · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, Sym2.eq_swap⟩
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp))
  have outside : (G.induce ((Cᶜ : Finset V) : Set V)).edgeFinset.card ≤ r ^ 2 / 4 := by
    have h := mantel (G.induce ((Cᶜ : Finset V) : Set V)) (by
      rintro ⟨a,b,c,hab,hbc,hca⟩
      exact ht ⟨a,b,c,hab,hbc,hca⟩)
    have hcard : Fintype.card ((Cᶜ : Finset V) : Set V) = r := Fintype.card_coe _
    rwa [hcard] at h
  have across (x : V) : (C.filter (G.Adj x)).card ≤ k := by
    -- Shifting the neighbors of a vertex one step around the cycle gives a disjoint set.
    let A := (Finset.univ : Finset (Fin w.length)).filter (fun i => G.Adj x (pts i))
    let rot := (finRotate w.length).toEmbedding
    have hm : A.map pts = C.filter (G.Adj x) := by
      ext y
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, C, A]
      exact ⟨by rintro ⟨i, hi', rfl⟩; exact ⟨⟨i,rfl⟩,hi'⟩,
        by rintro ⟨⟨i,rfl⟩,hi'⟩; exact ⟨i,hi',rfl⟩⟩
    have hd : Disjoint A (A.map rot) := by
      refine Finset.disjoint_left.mpr fun i hi' hm' => ?_
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hm'
      exact ht ⟨x, pts j, pts (rot j), (Finset.mem_filter.mp hj).2, hstep j,
        (Finset.mem_filter.mp hi').2.symm⟩
    have hc' := Finset.card_le_univ (A ∪ A.map rot)
    rw [Finset.card_union_of_disjoint hd, Finset.card_map, Fintype.card_fin] at hc'
    rw [← hm, Finset.card_map]
    omega
  have hs : (∑ x ∈ Cᶜ, (C.filter (G.Adj x)).card) ≤ r * k := by
    calc
      _ ≤ ∑ _x ∈ Cᶜ, k := Finset.sum_le_sum fun x _ => across x
      _ = r * k := by simp [r]
  have hsq : (Fintype.card V - 1) ^ 2 = r ^ 2 + 4 * (r * k + k ^ 2) := by
    rw [show Fintype.card V - 1 = r + 2 * k by omega]
    ring
  have hd : (Fintype.card V - 1) ^ 2 / 4 = r ^ 2 / 4 + r * k + k ^ 2 := by omega
  have hks : 2 * k ≤ k ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right k hk2
  have hsplit := split_edges G C
  omega
theorem third_color (a b x y : Fin 3) (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hay : a ≠ y) (hby : b ≠ y) : x = y := by omega

-- The common-neighbor obstruction is also used in L-lib-3208.
theorem common_neighbor_obstruction {V : Type} {H : SimpleGraph V} (hs : Shatter H)
    {a b t x y : V} (hab : H.Adj a b) (hta : t ≠ a) (htb : t ≠ b)
    (ax : H.Adj a x) (bx : H.Adj b x) (tx : H.Adj t x)
    (ay : H.Adj a y) (by' : H.Adj b y) (ty : H.Adj t y) : x = y := by
  by_contra hxy
  obtain ⟨f, hf, he⟩ := (shatter_iff H).mp hs |>.2 t y ty
  have force {i j : V} (hij : H.Adj i j) (h : s(i,j) ≠ s(t,y)) : f i ≠ f j :=
    hf i j (deleteEdges_adj.mpr ⟨hij,h⟩)
  have ea := ay.ne
  have eb := by'.ne
  have et := tx.ne
  have fxy : f x = f y := third_color _ _ _ _ (force hab (by simp; tauto))
    (force ax (by simp; tauto)) (force bx (by simp; tauto))
    (force ay (by simp; tauto)) (force by' (by simp; tauto))
  exact force tx (by simp; tauto) (he.trans fxy.symm)

theorem count_three_subsets {V : Type} (T : Finset V) (P Q R : V → Prop) :
    (T.filter P).card + (T.filter Q).card + (T.filter R).card ≤ T.card +
      (T.filter (fun i => P i ∧ Q i)).card + (T.filter (fun i => Q i ∧ R i)).card +
      (T.filter (fun i => R i ∧ P i)).card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    by_cases hp : P i <;> by_cases hq : Q i <;> by_cases hr : R i <;>
      simp [Finset.filter_insert, hp, hq, hr, hi] <;> omega

theorem small_degree_from_intersections {V : Type} [Fintype V] {H : SimpleGraph V}
    (a b c : V)
    (h₁ : (Finset.univ.filter (fun i => H.Adj a i ∧ H.Adj b i)).card ≤ 2)
    (h₂ : (Finset.univ.filter (fun i => H.Adj b i ∧ H.Adj c i)).card ≤ 2)
    (h₃ : (Finset.univ.filter (fun i => H.Adj c i ∧ H.Adj a i)).card ≤ 2) :
    ∃ v, 3 * H.degree v ≤ Fintype.card V + 6 := by
  have h := count_three_subsets Finset.univ (H.Adj a) (H.Adj b) (H.Adj c)
  have hdeg (x : V) : (Finset.univ.filter (H.Adj x)).card = H.degree x := by
    rw [← card_neighborFinset_eq_degree]
    congr 1
    ext y
    simp
  simp only [hdeg, Finset.card_univ] at h
  by_contra! hn
  have ha := hn a
  have hb := hn b
  have hc := hn c
  omega

theorem small_degree {V : Type} [Fintype V] {H : SimpleGraph V}
    (hs : Shatter H) (ht : HasTriangle H) : ∃ v, 3 * H.degree v ≤ Fintype.card V + 6 := by
  classical
  obtain ⟨a,b,c,hab,hbc,hca⟩ := ht
  by_cases hall : ∀ p q, H.Adj p q →
      (Finset.univ.filter (fun i => H.Adj p i ∧ H.Adj q i)).card ≤ 2
  · exact small_degree_from_intersections a b c (hall _ _ hab) (hall _ _ hbc) (hall _ _ hca)
  push Not at hall
  obtain ⟨p,q,hpq,hm⟩ := hall
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := Finset.two_lt_card.mp hm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj hk
  have aux {u w : V} (hu : H.Adj p u ∧ H.Adj q u) (hw : H.Adj p w ∧ H.Adj q w)
      (huw : u ≠ w) : (Finset.univ.filter (fun z => H.Adj u z ∧ H.Adj w z)).card ≤ 2 := by
    have sub : Finset.univ.filter (fun z => H.Adj u z ∧ H.Adj w z) ⊆ {p,q} := by
      intro z hz
      obtain ⟨_,hzu,hzw⟩ := Finset.mem_filter.mp hz
      by_contra hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact huw (common_neighbor_obstruction hs hpq hn.1 hn.2 hu.1 hu.2 hzu.symm
        hw.1 hw.2 hzw.symm)
    exact (Finset.card_le_card sub).trans Finset.card_le_two
  exact small_degree_from_intersections i j k (aux hi hj hij) (aux hj hk hjk) (aux hk hi hik.symm)

abbrev Remaining {V : Type} (v : V) := {w : V // w ∈ ({v}ᶜ : Set V)}

abbrev removeVertex {V : Type} (G : SimpleGraph V) (v : V) : SimpleGraph (Remaining v) :=
  G.induce ({v}ᶜ : Set V)

theorem card_remaining {V : Type} [Fintype V] (v : V) :
    Fintype.card (Remaining v) = Fintype.card V - 1 := by
  let S : Finset V := Finset.univ.erase v
  have hm (x : V) : x ∈ S ↔ x ∈ ({v}ᶜ : Set V) := by simp [S]
  let e : (↑S : Type) ≃ Remaining v := Equiv.subtypeEquivRight hm
  rw [← Fintype.card_congr e, Fintype.card_coe]
  simp [S]

theorem remove_vertex_edges {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    G.edgeFinset.card = (removeVertex G v).edgeFinset.card + G.degree v := by
  have hcard := G.card_edgeFinset_induce_compl_singleton v
  have hd := G.card_edgeFinset_deleteIncidenceSet v
  have hle := G.degree_le_card_edgeFinset v
  change (removeVertex G v).edgeFinset.card = _ at hcard
  omega

theorem shatter_remove_vertex {V : Type} (G : SimpleGraph V) (hs : Shatter G) (v : V) :
    Shatter (removeVertex G v) :=
  shatter_comap hs (Function.Embedding.subtype _)

theorem clique_free_four {V : Type} {G : SimpleGraph V} (hs : Shatter G) : G.CliqueFree 4 := by
  obtain ⟨f,hf⟩ := ((shatter_iff G).mp hs).1
  intro T hT
  let col : (↑T : Type) → Fin 3 := fun x => f x
  have hinj : Function.Injective col := by
    intro x y he
    by_contra hn
    exact hf _ _ (hT.1 x.property y.property (fun h => hn (Subtype.ext h))) he
  have hc := Fintype.card_le_of_injective col hinj
  rw [Fintype.card_coe, Fintype.card_fin, hT.2] at hc
  omega

theorem square_div_step (m : Nat) (hm : 1 ≤ m) :
    m ^ 2 / 4 = (m - 1) ^ 2 / 4 + m / 2 := by
  have hp := balanced_product m
  have hq := balanced_product (m-1)
  have hm' : m = 2 * (m / 2) + m % 2 := by omega
  by_cases he : m % 2 = 0
  · have h₁ : m - m / 2 = m / 2 := by omega
    have h₂ : (m - 1) / 2 + 1 = m / 2 := by omega
    have h₃ : m - 1 - (m - 1) / 2 = m / 2 := by omega
    nlinarith
  · have h₁ : m - m / 2 = m / 2 + 1 := by omega
    have h₂ : (m - 1) / 2 = m / 2 := by omega
    have h₃ : m - 1 - (m - 1) / 2 = m / 2 := by omega
    nlinarith

theorem rough_edges (n : Nat) (V : Type) [Fintype V] (hn : Fintype.card V = n)
    (G : SimpleGraph V) (hs : Shatter G) :
    G.edgeFinset.card ≤ n ^ 2 / 4 + (if n = 8 then 4 else 5) := by
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases hsmall : n ≤ 7
    · have h := (clique_free_four hs).card_edgeFinset_le
      rw [turanNumber_three, hn] at h
      have hnum : n ^ 2 / 3 ≤ n ^ 2 / 4 + (if n = 8 then 4 else 5) := by
        interval_cases n <;> decide
      exact h.trans hnum
    by_cases ht : HasTriangle G
    · obtain ⟨v,hv⟩ := small_degree hs ht
      rw [hn] at hv
      have hv' : G.degree v ≤ (n + 6) / 3 := by omega
      have hN : Fintype.card (Remaining v) = n - 1 := by rw [card_remaining, hn]
      have hrec := ih (n-1) (by omega) (Remaining v) hN (removeVertex G v)
        (shatter_remove_vertex G hs v)
      have hd := remove_vertex_edges G v
      have hstep := square_div_step n (by omega)
      by_cases h8 : n = 8
      · have h := (clique_free_four (shatter_remove_vertex G hs v)).card_edgeFinset_le
        rw [turanNumber_three, hN] at h
        rw [h8] at h hv' ⊢
        norm_num at h hv' ⊢
        simp only [edgeFinset_card, Set.fintypeCard_eq_ncard] at hd h ⊢
        omega
      · by_cases h9 : n = 9
        · rw [h9] at hrec hv' ⊢
          norm_num at hrec hv' ⊢
          simp only [edgeFinset_card, Set.fintypeCard_eq_ncard] at hd hrec ⊢
          omega
        · have hb : n - 1 ≠ 8 := by omega
          simp only [ite_eq_right h8, ite_eq_right hb] at hrec ⊢
          simp only [edgeFinset_card, Set.fintypeCard_eq_ncard] at hd hrec ⊢
          omega
    · have hm := mantel G ht
      rw [hn] at hm
      omega
theorem sum_bonus {V : Type} (f : V → Nat) {S T : Finset V} (hST : S ⊆ T)
    (hpos : ∀ i ∈ T \ S, 1 ≤ f i) :
    (∑ i ∈ S, f i) + (T.card - S.card) ≤ ∑ i ∈ T, f i := by
  have h := Finset.sum_sdiff (f := f) hST
  have hl : (T \ S).card ≤ ∑ i ∈ T \ S, f i := by
    simpa using (Finset.sum_le_sum hpos : (∑ _i ∈ T \ S, (1 : Nat)) ≤ _)
  rw [Finset.card_sdiff_of_subset hST] at hl
  omega

theorem sum_monotone {V : Type} (f : V → Nat) {S T : Finset V} (hST : S ⊆ T) :
    (∑ i ∈ S, f i) ≤ ∑ i ∈ T, f i :=
  Finset.sum_le_sum_of_subset_of_nonneg hST (fun _ _ _ => Nat.zero_le _)

theorem enough_defects {V : Type} (B Q : Finset V) (Qsub : Q ⊆ B)
    (hB : 3 ≤ B.card) (p : Nat) (hq : 0 < Q.card) (hp : Q.card ≤ p)
    (hcase : p = 3 → Q.card = 3 → 3 < B.card) (d : V → Nat)
    (pair : ∀ i ∈ Q, ∀ j ∈ B, i ≠ j → p - 1 ≤ d i + d j) :
    p + Q.card ≤ (∑ i ∈ B, d i) + 2 := by
  have budget := sum_monotone d Qsub
  by_cases hq1 : Q.card = 1
  · obtain ⟨i,hi⟩ := Finset.card_pos.mp hq
    have hiB := Qsub hi
    have hne : 0 < (B.erase i).card := by rw [Finset.card_erase_of_mem hiB]; omega
    obtain ⟨j,hj⟩ := Finset.card_pos.mp hne
    obtain ⟨hji,hj⟩ := Finset.mem_erase.mp hj
    have hpair := pair i hi j hj hji.symm
    have hs : ({i,j} : Finset V) ⊆ B := by
      simp [Finset.insert_subset_iff, hiB, hj]
    have hsum := sum_monotone d hs
    simp [hji.symm] at hsum
    omega
  by_cases hz : ∃ i ∈ Q, d i = 0
  · obtain ⟨i,hi,hdi⟩ := hz
    have hiB := Qsub hi
    have hsum : (B.erase i).card * (p-1) ≤ ∑ j ∈ B.erase i, d j := by
      calc
        _ = ∑ _j ∈ B.erase i, (p-1) := by simp
        _ ≤ _ := Finset.sum_le_sum fun j hj => by
          obtain ⟨hji,hj⟩ := Finset.mem_erase.mp hj
          simpa [hdi] using pair i hi j hj hji.symm
    rw [Finset.card_erase_of_mem hiB] at hsum
    have hs := sum_monotone d (Finset.erase_subset i B)
    have hQB := Finset.card_le_card Qsub
    by_cases hq2 : Q.card = 2
    · have h2 : 2 * (p-1) ≤ (B.card-1) * (p-1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · let q := Q.card
      have hp3 : 3 ≤ p := by omega
      have hq3 : 3 ≤ q := by dsimp [q]; omega
      obtain ⟨k,hk⟩ : ∃ k, p = k + 3 := ⟨p-3,by omega⟩
      obtain ⟨l,hl⟩ : ∃ l, q = l + 3 := ⟨q-3,by omega⟩
      have hmul : (q-1) * (p-1) ≤ (B.card-1) * (p-1) :=
        Nat.mul_le_mul_right _ (by dsimp [q]; omega)
      have hbound : p + q ≤ (q-1) * (p-1) + 2 := by
        rw [hk,hl]
        rw [show l + 3 - 1 = l + 2 by omega, show k + 3 - 1 = k + 2 by omega]
        nlinarith
      change p + q ≤ _
      omega
  have hpos : ∀ i ∈ Q, 1 ≤ d i := by
    intro i hi
    by_contra hn
    exact hz ⟨i,hi,by omega⟩
  have using_extra (ht : Q.card < B.card) : p + Q.card ≤ (∑ i ∈ B, d i) + 2 := by
    have hq2 : 1 < Q.card := by omega
    obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hq2
    obtain ⟨t,htB,htQ⟩ := Finset.exists_mem_notMem_of_card_lt_card ht
    have hjB := Qsub hj
    have hiB := Qsub hi
    let S : Finset V := {i,j}
    have hSQ : S ⊆ Q := by simp [S,Finset.insert_subset_iff,hi,hj]
    have hbonus := sum_bonus d hSQ (fun k hk => hpos k (Finset.mem_sdiff.mp hk).1)
    have hc : S.card = 2 := by simp [S,hij]
    have hs : (∑ k ∈ S, d k) = d i + d j := by simp [S,hij]
    rw [hc,hs] at hbonus
    have hpij := pair i hi j hjB hij
    by_cases hiw : p-1 ≤ d i
    · have := hpos j hj
      omega
    · have hpit := pair i hi t htB (by intro h; exact htQ (h ▸ hi))
      have hT : insert t Q ⊆ B := Finset.insert_subset htB Qsub
      have hsum := sum_monotone d hT
      rw [Finset.sum_insert htQ] at hsum
      omega
  by_cases hp4 : 4 ≤ p
  · by_cases hq3 : 3 ≤ Q.card
    · obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ :=
        Finset.two_lt_card.mp (by omega : 2 < Q.card)
      let S : Finset V := {i,j,k}
      have hSQ : S ⊆ Q := by simp [S,Finset.insert_subset_iff,hi,hj,hk]
      have hbonus := sum_bonus d hSQ (fun x hx => hpos x (Finset.mem_sdiff.mp hx).1)
      have hc : S.card = 3 := by simp [S,hij,hik,hjk]
      have hs : (∑ x ∈ S, d x) = d i + d j + d k := by
        simp [S,hij,hik,hjk,Nat.add_assoc]
      rw [hc,hs] at hbonus
      have h₁ := pair i hi j (Qsub hj) hij
      have h₂ := pair i hi k (Qsub hk) hik
      have h₃ := pair j hj k (Qsub hk) hjk
      omega
    · exact using_extra (by omega)
  · apply using_extra
    by_cases hq3 : Q.card = 3
    · have h := hcase (by omega) hq3
      omega
    · omega
theorem join_product_bound (a b : Nat) : a * b ≤ (a + b) ^ 2 / 4 := by
  have h : 4 * (a*b) ≤ (a+b)^2 := by
    zify
    nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
  omega

theorem pair_missing {V : Type} {G : SimpleGraph V} (hs : Shatter G)
    (v : V) {i j : V} (hvi : G.Adj v i) (hjv : j ≠ v) (hij : i ≠ j)
    (P : Finset V) (hp : ∀ x ∈ P, G.Adj v x) :
    P.card - 1 ≤ (P.filter (fun x => ¬ G.Adj i x)).card +
      (P.filter (fun x => ¬ G.Adj j x)).card := by
  let I := P.filter (fun x => ¬ G.Adj i x)
  let J := P.filter (fun x => ¬ G.Adj j x)
  let C := P.filter (fun x => G.Adj i x ∧ G.Adj j x)
  have hc : C.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hix,hjx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,hiy,hjy⟩ := Finset.mem_filter.mp hy
    exact common_neighbor_obstruction hs hvi hjv hij.symm (hp x hx) hix hjx (hp y hy) hiy hjy
  have hcov : P ⊆ I ∪ J ∪ C := by
    intro x hx
    simp [I,J,C,hx]
    tauto
  have hcard := Finset.card_le_card hcov
  have hU := Finset.card_union_le (I ∪ J) C
  have hIJ := Finset.card_union_le I J
  change P.card - 1 ≤ I.card + J.card
  omega

theorem bipartite_partition_bound {V : Type} [Fintype V] {G : SimpleGraph V}
    (hs : Shatter G) (v : V) (hn : 25 ≤ Fintype.card V)
    (A B : Finset V) (hAB : A ∪ B = Finset.univ.erase v) (hdAB : Disjoint A B)
    (hcross : ∀ x y, x ≠ v → y ≠ v → G.Adj x y →
      (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A))
    (hP : 0 < (A.filter (G.Adj v)).card) (hQ : 0 < (B.filter (G.Adj v)).card)
    (hle : (B.filter (G.Adj v)).card ≤ (A.filter (G.Adj v)).card)
    (hcase : (A.filter (G.Adj v)).card = 3 → (B.filter (G.Adj v)).card = 3 → 3 < B.card) :
    G.edgeFinset.card ≤ (Fintype.card V - 1) ^ 2 / 4 + 2 := by
  classical
  let R : Finset V := Finset.univ.erase v
  let P := A.filter (G.Adj v)
  let Q := B.filter (G.Adj v)
  let missing (i : V) := (A.filter (fun x => ¬ G.Adj i x)).card
  let actual (i : V) := (A.filter (G.Adj i)).card
  have Rcard : R.card = Fintype.card V - 1 := by simp [R]
  have hcard : A.card + B.card = Fintype.card V - 1 := by
    rw [← Finset.card_union_of_disjoint hdAB, hAB]
    exact Rcard
  have outB (i : V) (hi : i ∈ B) : i ≠ v := by
    have hm : i ∈ (Finset.univ.erase v : Finset V) := by
      rw [← hAB]
      exact Finset.mem_union_right A hi
    exact (Finset.mem_erase.mp hm).1
  have nP := Finset.card_le_card (Finset.filter_subset (G.Adj v) A)
  have nQ := Finset.card_le_card (Finset.filter_subset (G.Adj v) B)
  change P.card ≤ A.card at nP
  change Q.card ≤ B.card at nQ
  have hd : G.degree v = P.card + Q.card := by
    rw [← card_neighborFinset_eq_degree]
    have hnd : Disjoint P Q := Finset.disjoint_left.mpr fun x hx hy =>
      Finset.disjoint_left.mp hdAB (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
    rw [← Finset.card_union_of_disjoint hnd]
    congr 1
    ext x
    have hADJ : G.Adj v x → x ≠ v := fun h => h.ne.symm
    simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_filter, P, Q]
    rw [← or_and_right, ← Finset.mem_union, hAB]
    simpa using hADJ
  have hrest : (removeVertex G v).edgeFinset.card ≤ ∑ i ∈ B, actual i := by
    have hR (x : V) : x ∈ ({v}ᶜ : Set V) ↔ x ∈ (R : Set V) := by simp [R]
    let e : Remaining v ≃ {x // x ∈ (R : Set V)} := Equiv.subtypeEquivRight hR
    let iso : removeVertex G v ≃g G.induce (R : Set V) := ⟨e, Iff.rfl⟩
    have hRcard : (removeVertex G v).edgeFinset.card = {e ∈ G.edgeFinset | e.toFinset ⊆ R}.card :=
      iso.card_edgeFinset_eq.trans (G.card_filter_edgeFinset_toFinset_subset R).symm
    refine hRcard.le.trans ?_
    let E := B.biUnion fun i => (A.filter (G.Adj i)).image (fun x => s(i,x))
    have hsub : {e ∈ G.edgeFinset | e.toFinset ⊆ R} ⊆ E := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        obtain ⟨hxy,hr⟩ := Finset.mem_filter.mp he
        have hx := (Finset.mem_erase.mp (hr (show x ∈ s(x,y).toFinset by simp))).1
        have hy := (Finset.mem_erase.mp (hr (show y ∈ s(x,y).toFinset by simp))).1
        obtain h | h := hcross x y hx hy (mem_edgeFinset.mp hxy)
        · exact Finset.mem_biUnion.mpr ⟨y,h.2,Finset.mem_image.mpr
            ⟨x,Finset.mem_filter.mpr ⟨h.1,(mem_edgeFinset.mp hxy).symm⟩,Sym2.eq_swap⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨x,h.1,Finset.mem_image.mpr
            ⟨y,Finset.mem_filter.mpr ⟨h.2,mem_edgeFinset.mp hxy⟩,rfl⟩⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun i _ => Finset.card_image_le))
  have hsum : (∑ i ∈ B, actual i) + (∑ i ∈ B, missing i) = A.card * B.card := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _i ∈ B, A.card := Finset.sum_congr rfl fun i _ =>
        Finset.card_filter_add_card_filter_not (G.Adj i)
      _ = _ := by simp [Nat.mul_comm]
  have he := remove_vertex_edges G v
  have hpq := join_product_bound A.card B.card
  rw [hcard] at hpq
  by_cases hab : 3 ≤ A.card ∧ 3 ≤ B.card
  · -- The missing cross edges pay for all but two of the edges to the deleted vertex.
    have hsmall := enough_defects B Q (Finset.filter_subset _ _) hab.2 P.card hQ hle hcase
      (fun i => (P.filter (fun x => ¬ G.Adj i x)).card) (by
        intro i hi j hj hij
        exact pair_missing hs v (Finset.mem_filter.mp hi).2 (outB j hj) hij P
          (fun x hx => (Finset.mem_filter.mp hx).2))
    have hmono : (∑ i ∈ B, (P.filter (fun x => ¬ G.Adj i x)).card) ≤ ∑ i ∈ B, missing i := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.card_le_card
      exact Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    omega
  · have hab' : A.card ≤ 2 ∨ B.card ≤ 2 := by omega
    have hmul : A.card * B.card ≤ 2 * (Fintype.card V - 1) := by
      obtain ha | hb := hab'
      · exact Nat.mul_le_mul ha (by omega)
      · rw [Nat.mul_comm A.card B.card]
        exact Nat.mul_le_mul hb (by omega)
    have hbig : 3 * (Fintype.card V - 1) ≤ (Fintype.card V - 1) ^ 2 / 4 := by
      have hh := Nat.mul_le_mul_right (Fintype.card V - 1) (show 12 ≤ Fintype.card V - 1 by omega)
      rw [← pow_two] at hh
      omega
    omega

theorem no_triangle_bipartite {V : Type} {G : SimpleGraph V} (hb : HasBipartition G) :
    ¬ HasTriangle G := by
  obtain ⟨f,hf⟩ := hb
  rintro ⟨a,b,c,hab,hbc,hca⟩
  have ha := hf _ _ hab
  have hb := hf _ _ hbc
  have hc := hf _ _ hca
  omega

theorem triangle_through_vertex {V : Type} {G : SimpleGraph V} (v : V)
    (ht : HasTriangle G) (hr : ¬ HasTriangle (removeVertex G v)) :
    ∃ x y, G.Adj v x ∧ G.Adj v y ∧ G.Adj x y := by
  obtain ⟨a,b,c,hab,hbc,hca⟩ := ht
  by_cases ha : a = v
  · subst a
    exact ⟨b,c,hab,hca.symm,hbc⟩
  by_cases hb : b = v
  · subst b
    exact ⟨c,a,hbc,hab.symm,hca⟩
  by_cases hc : c = v
  · subst c
    exact ⟨a,b,hca,hbc.symm,hab⟩
  exact False.elim (hr ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,hab,hbc,hca⟩)

theorem bipartite_terminal {V : Type} [Fintype V] {G : SimpleGraph V}
    (hs : Shatter G) (ht : HasTriangle G) (v : V) (hn : 25 ≤ Fintype.card V)
    (hb : HasBipartition (removeVertex G v)) :
    G.edgeFinset.card ≤ (Fintype.card V - 1) ^ 2 / 4 + 2 := by
  classical
  obtain ⟨x,y,hvx,hvy,hxy⟩ := triangle_through_vertex v ht (no_triangle_bipartite hb)
  obtain ⟨f,hf⟩ := hb
  let col (x : V) : Fin 2 := if hx : x ≠ v then f ⟨x,hx⟩ else 0
  let R : Finset V := Finset.univ.erase v
  let A := R.filter (fun x => col x = 0)
  let B := R.filter (fun x => col x ≠ 0)
  have hAB : A ∪ B = R := Finset.filter_union_filter_not_eq _ _
  have hDisj : Disjoint A B := Finset.disjoint_filter_filter_not _ _ _
  have hcr (i j : V) (hi : i ≠ v) (hj : j ≠ v) (he : G.Adj i j) :
      i ∈ A ∧ j ∈ B ∨ i ∈ B ∧ j ∈ A := by
    have hneq : col i ≠ col j := by simpa [col,hi,hj] using hf ⟨i,hi⟩ ⟨j,hj⟩ he
    simp [A,B,R,hi,hj]
    omega
  have hc := hcr x y hvx.ne.symm hvy.ne.symm hxy
  have hBoth : 0 < (A.filter (G.Adj v)).card ∧ 0 < (B.filter (G.Adj v)).card := by
    rcases hc with h | h
    · exact ⟨Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨h.1,hvx⟩⟩,
        Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨h.2,hvy⟩⟩⟩
    · exact ⟨Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨h.2,hvy⟩⟩,
        Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨h.1,hvx⟩⟩⟩
  by_cases h : (B.filter (G.Adj v)).card ≤ (A.filter (G.Adj v)).card ∧
      ((A.filter (G.Adj v)).card = 3 → (B.filter (G.Adj v)).card = 3 → 3 < B.card)
  · exact bipartite_partition_bound hs v hn A B hAB hDisj hcr hBoth.1 hBoth.2 h.1 h.2
  · have hcard : A.card + B.card = Fintype.card V - 1 := by
      rw [← Finset.card_union_of_disjoint hDisj, hAB]
      simp [R]
    push Not at h
    refine bipartite_partition_bound hs v hn B A (by rwa [Finset.union_comm])
      hDisj.symm (fun i j hi hj he => (hcr i j hi hj he).symm) hBoth.2 hBoth.1 ?_ ?_
    · by_contra hn
      obtain ⟨hA,hB,hBs⟩ := h (by omega)
      omega
    · intro hB hA
      obtain ⟨_,_,hBs⟩ := h (by omega)
      omega

theorem triangle_upper (n : Nat) (V : Type) [Fintype V] (hn : Fintype.card V = n)
    (G : SimpleGraph V) (h24 : 24 ≤ n) (hs : Shatter G) (ht : HasTriangle G) :
    G.edgeFinset.card ≤ (n-1)^2 / 4 + 2 + 2 * (32-n) := by
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases hEq : n = 24
    · have h := rough_edges n V hn G hs
      rw [hEq] at h ⊢
      norm_num at h ⊢
      omega
    have h25 : 25 ≤ n := by omega
    obtain ⟨v,hv⟩ := small_degree hs ht
    rw [hn] at hv
    have hN : Fintype.card (Remaining v) = n - 1 := by rw [card_remaining, hn]
    have hd := remove_vertex_edges G v
    have hstep := square_div_step (n-1) (by omega)
    -- Each deletion that leaves a triangle absorbs two units of the initial error.
    have hgap : G.degree v + 2 ≤ (n-1)/2 := by omega
    by_cases ht' : HasTriangle (removeVertex G v)
    · have hrec := ih (n-1) (by omega) (Remaining v) hN (removeVertex G v) (by omega)
        (shatter_remove_vertex G hs v) ht'
      simp only [edgeFinset_card, Set.fintypeCard_eq_ncard] at hd hrec ⊢
      omega
    by_cases hb : HasBipartition (removeVertex G v)
    · have hz := bipartite_terminal hs ht v (by omega) hb
      rw [hn] at hz
      omega
    · have hbound := triangle_free_upper (removeVertex G v) hb ht'
      rw [hN] at hbound
      simp only [edgeFinset_card, Set.fintypeCard_eq_ncard] at hd hbound ⊢
      omega

end PEqualNP.Outside.L_lib_3220_aux

open Classical PEqualNP.Outside.L_lib_3220_aux in
theorem PEqualNP.Outside.L_lib_3220 : (
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat,
  let V := Fin n
  let proper := fun (G : SimpleGraph V) (f : V → Fin 3) =>
    ∀ i j : V, G.Adj i j → f i ≠ f j
  let shatter := fun H : SimpleGraph V =>
    ∀ S : SimpleGraph V, S ≤ H → ∃ G : SimpleGraph V,
      (∃ f : V → Fin 3, proper G f) ∧ ∀ x y : V, H.Adj x y →
        ((∃ f : V → Fin 3, proper G f ∧ f x = f y) ↔ ¬ S.Adj x y)
  let triangle := fun H : SimpleGraph V =>
    ∃ a b c : V, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a
  let bip := fun H : SimpleGraph V => ∃ f : V → Fin 2,
    ∀ a b : V, H.Adj a b → f a ≠ f b
  let sharp := fun (C : SimpleGraph V → Prop) (k : Nat) =>
    (∀ H : SimpleGraph V, shatter H → C H → H.edgeFinset.card ≤ k) ∧
    ∃ H : SimpleGraph V, shatter H ∧ C H ∧ H.edgeFinset.card = k
  let z := (n - 1) ^ 2 / 4
  (5 ≤ n → sharp (fun H => ¬ bip H ∧ ¬ triangle H) (z + 1)) ∧
  (32 ≤ n → sharp triangle (z + 2))
) := by
  intro n V proper shatter triangle bip sharp z
  constructor
  · intro hn
    constructor
    · rintro H _ ⟨hb, ht⟩
      change H.edgeFinset.card ≤ (n - 1) ^ 2 / 4 + 1
      simpa only [Fintype.card_fin, SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard] using
        triangle_free_upper (V := Fin n) H hb ht
    · obtain ⟨H, hs, hc, he⟩ := witness n hn false
      refine ⟨H, hs, hc, ?_⟩
      change H.edgeFinset.card = (n - 1) ^ 2 / 4 + 1
      simpa only [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard, Bool.false_eq_true, ite_false] using he
  · intro hn
    constructor
    · intro H hs ht
      have h := triangle_upper n (Fin n) (Fintype.card_fin n) H (by omega) hs ht
      have he : 32 - n = 0 := by omega
      simpa only [he, Nat.mul_zero, Nat.add_zero] using h
    · simpa using witness n (by omega) true
