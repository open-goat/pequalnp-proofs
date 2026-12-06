import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61206

section Part1

open scoped Classical

private lemma fin3_eq_of_ne_ne {a b c d : Fin 3} (hab : a ≠ b)
    (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) : c = d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

private lemma fin3_exists_perm_pair {a b a' b' : Fin 3} (hab : a ≠ b) (hab' : a' ≠ b') :
    ∃ σ : Equiv.Perm (Fin 3), σ a = a' ∧ σ b = b' := by
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp_all only [ne_eq, not_true_eq_false]
  all_goals
    first
    | exact ⟨Equiv.refl _, rfl, rfl⟩
    | exact ⟨Equiv.swap 0 1, by decide, by decide⟩
    | exact ⟨Equiv.swap 0 2, by decide, by decide⟩
    | exact ⟨Equiv.swap 1 2, by decide, by decide⟩
    | exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by decide, by decide⟩
    | exact ⟨Equiv.swap 1 2 * Equiv.swap 0 1, by decide, by decide⟩

private lemma fin3_perm_eq_of_two {σ₁ σ₂ : Equiv.Perm (Fin 3)} {a b : Fin 3} (hab : a ≠ b)
    (ha : σ₁ a = σ₂ a) (hb : σ₁ b = σ₂ b) : σ₁ = σ₂ := by
  apply Equiv.ext
  intro c
  by_cases hca : c = a
  · rw [hca, ha]
  · by_cases hcb : c = b
    · rw [hcb, hb]
    · have h1a : σ₁ c ≠ σ₁ a := fun h => hca (σ₁.injective h)
      have h1b : σ₁ c ≠ σ₁ b := fun h => hcb (σ₁.injective h)
      have h2a : σ₂ c ≠ σ₁ a := by rw [ha]; exact fun h => hca (σ₂.injective h)
      have h2b : σ₂ c ≠ σ₁ b := by rw [hb]; exact fun h => hcb (σ₂.injective h)
      have hne : σ₁ a ≠ σ₁ b := fun h => hab (σ₁.injective h)
      exact fin3_eq_of_ne_ne hne h1a h1b h2a h2b

private def IsCol3 {V : Type} (G : SimpleGraph V) (c : V → Fin 3) : Prop :=
  ∀ u v, G.Adj u v → c u ≠ c v

private noncomputable def col3 {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  ((Finset.univ : Finset (V → Fin 3)).filter (fun c => IsCol3 G c)).card

private noncomputable def eSet {V : Type} [Fintype V] (G : SimpleGraph V) : Finset (Sym2 V) :=
  (Finset.univ : Finset (Sym2 V)).filter (fun e => e ∈ G.edgeSet)

private noncomputable def eCard {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  (eSet G).card

private lemma mem_eSet {V : Type} [Fintype V] {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ eSet G ↔ e ∈ G.edgeSet := by
  simp [eSet]

private lemma mem_eSet_mk {V : Type} [Fintype V] {G : SimpleGraph V} {u v : V} :
    s(u, v) ∈ eSet G ↔ G.Adj u v := by
  simp [eSet]

private lemma eCard_eq_edgeFinset_card {V : Type} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] : eCard G = G.edgeFinset.card := by
  unfold eCard
  congr 1
  ext e
  simp [eSet, SimpleGraph.mem_edgeFinset]

private lemma col3_pos_iff {V : Type} [Fintype V] (G : SimpleGraph V) :
    0 < col3 G ↔ ∃ c : V → Fin 3, IsCol3 G c := by
  unfold col3
  rw [Finset.card_pos]
  simp [Finset.Nonempty]

private lemma eCard_pos_iff {V : Type} [Fintype V] (G : SimpleGraph V) :
    0 < eCard G ↔ ∃ u v : V, G.Adj u v := by
  unfold eCard
  rw [Finset.card_pos]
  constructor
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact ⟨u, v, mem_eSet_mk.mp he⟩
  · rintro ⟨u, v, huv⟩
    exact ⟨s(u, v), mem_eSet_mk.mpr huv⟩

private lemma exists_cross_edge_of_walk {V : Type} {G : SimpleGraph V} {S : Finset V}
    {x y : V} (p : G.Walk x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ u v, G.Adj u v ∧ u ∈ S ∧ v ∉ S := by
  induction p with
  | nil => exact False.elim (hy hx)
  | @cons a b c hab p ih =>
    by_cases hb : b ∈ S
    · exact ih hb hy
    · exact ⟨a, b, hab, hx, hb⟩

private lemma card_compl_le_ext_edges {V : Type} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Preconnected) :
    ∀ m : ℕ, ∀ S : Finset V, S.Nonempty → Sᶜ.card = m →
      m ≤ ((eSet G).filter (fun e => ∃ v ∈ e, v ∉ S)).card := by
  intro m
  induction m with
  | zero => intro _ _ _; exact Nat.zero_le _
  | succ m ih =>
    intro S hSne hSc
    have hSc_pos : 0 < Sᶜ.card := by omega
    obtain ⟨y, hyc⟩ := Finset.card_pos.mp hSc_pos
    have hy : y ∉ S := Finset.mem_compl.mp hyc
    obtain ⟨x, hx⟩ := hSne
    obtain ⟨p⟩ := hconn x y
    obtain ⟨u, v, huv, huS, hvS⟩ := exists_cross_edge_of_walk p hx hy
    let S' : Finset V := insert v S
    have hS'ne : S'.Nonempty := ⟨v, Finset.mem_insert_self v S⟩
    have hS'c : S'ᶜ.card = m := by
      have h1 : S'ᶜ = Sᶜ.erase v := by ext z; simp [S']
      rw [h1, Finset.card_erase_of_mem (Finset.mem_compl.mpr hvS), hSc]
      omega
    have hih := ih S' hS'ne hS'c
    have hsub : (eSet G).filter (fun e => ∃ w ∈ e, w ∉ S') ⊆
        (eSet G).filter (fun e => ∃ w ∈ e, w ∉ S) := by
      intro e he
      rw [Finset.mem_filter] at he ⊢
      refine ⟨he.1, ?_⟩
      obtain ⟨w, hwe, hw⟩ := he.2
      exact ⟨w, hwe, fun hwS => hw (Finset.mem_insert_of_mem hwS)⟩
    have hmem : s(u, v) ∈ (eSet G).filter (fun e => ∃ w ∈ e, w ∉ S) := by
      rw [Finset.mem_filter]
      exact ⟨mem_eSet_mk.mpr huv, v, by simp, hvS⟩
    have hnotmem : s(u, v) ∉ (eSet G).filter (fun e => ∃ w ∈ e, w ∉ S') := by
      rw [Finset.mem_filter]
      intro ⟨_, w, hw, hwn⟩
      simp only [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · exact hwn (Finset.mem_insert_of_mem huS)
      · exact hwn (Finset.mem_insert_self w S)
    have hlt : ((eSet G).filter (fun e => ∃ w ∈ e, w ∉ S')).card <
        ((eSet G).filter (fun e => ∃ w ∈ e, w ∉ S)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hnotmem (heq ▸ hmem)⟩)
    omega

private lemma card_verts_le_eCard_add_one {V : Type} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) : Fintype.card V ≤ eCard G + 1 := by
  obtain ⟨v₀⟩ := hconn.nonempty
  have h1 := card_compl_le_ext_edges hconn.preconnected ({v₀} : Finset V)ᶜ.card {v₀}
    (Finset.singleton_nonempty v₀) rfl
  have h2 : ((eSet G).filter (fun e => ∃ v ∈ e, v ∉ ({v₀} : Finset V))).card ≤
      eCard G := Finset.card_filter_le _ _
  have h3 : ({v₀} : Finset V)ᶜ.card + 1 = Fintype.card V := by
    rw [Finset.card_compl, Finset.card_singleton]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
    omega
  omega

private lemma col3_ge_six_of_pos_edge {V : Type} [Fintype V] {G : SimpleGraph V}
    (hpos : 0 < col3 G) (hedge : 0 < eCard G) : 6 ≤ col3 G := by
  obtain ⟨c₀, hc₀⟩ := (col3_pos_iff G).mp hpos
  obtain ⟨a, b, hab⟩ := (eCard_pos_iff G).mp hedge
  have hc_ne : c₀ a ≠ c₀ b := hc₀ a b hab
  let f : Equiv.Perm (Fin 3) → (V → Fin 3) := fun σ v => σ (c₀ v)
  have hf_inj : Function.Injective f := by
    intro σ₁ σ₂ h
    exact fin3_perm_eq_of_two hc_ne (congrFun h a) (congrFun h b)
  have hsub : Finset.univ.image f ⊆ (Finset.univ : Finset (V → Fin 3)).filter (fun c => IsCol3 G c) := by
    intro c hc
    rw [Finset.mem_image] at hc
    obtain ⟨σ, _, rfl⟩ := hc
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun u v huv heq => hc₀ u v huv (σ.injective heq)⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hcard
  have hfac : Nat.factorial 3 = 6 := by decide
  rw [hfac] at hcard
  exact hcard

private lemma col3_eq_pow_of_eCard_zero {V : Type} [Fintype V] {G : SimpleGraph V}
    (hzero : eCard G = 0) : col3 G = 3 ^ Fintype.card V := by
  have hempty : eSet G = ∅ := Finset.card_eq_zero.mp hzero
  have hfilt : (Finset.univ : Finset (V → Fin 3)).filter (fun c => IsCol3 G c) = Finset.univ := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro u v huv
    have hmem : s(u, v) ∈ eSet G := mem_eSet_mk.mpr huv
    rw [hempty] at hmem
    exact False.elim (Finset.notMem_empty _ hmem)
  simp only [col3, hfilt, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
    Fintype.card_fin, Finset.card_univ]

private lemma induce_eCard {V : Type} [Fintype V] (G : SimpleGraph V) (S : Set V) :
    eCard (G.induce S) = ((eSet G).filter (fun e => ∀ v ∈ e, v ∈ S)).card := by
  let φ : Sym2 S → Sym2 V := Sym2.map Subtype.val
  have hφ_inj : Function.Injective φ := Sym2.map.injective Subtype.val_injective
  have himg : (eSet (G.induce S)).image φ =
      (eSet G).filter (fun e => ∀ v ∈ e, v ∈ S) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_image, Finset.mem_filter, mem_eSet_mk, Sym2.mem_iff]
      constructor
      · rintro ⟨e', he', heq⟩
        induction e' using Sym2.ind with
        | _ x y =>
          have hpair : φ s(x, y) = s(x.1, y.1) := rfl
          rw [hpair, Sym2.eq_iff] at heq
          have he'adj : G.Adj x.1 y.1 := by simpa [eSet] using he'
          rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · refine ⟨by rw [← hx, ← hy]; exact he'adj, fun w hw => ?_⟩
            rcases hw with rfl | rfl
            · rw [← hx]; exact x.2
            · rw [← hy]; exact y.2
          · refine ⟨by rw [← hx, ← hy]; exact he'adj.symm, fun w hw => ?_⟩
            rcases hw with rfl | rfl
            · rw [← hy]; exact y.2
            · rw [← hx]; exact x.2
      · rintro ⟨huv, hmem⟩
        exact ⟨s(⟨u, hmem u (Or.inl rfl)⟩, ⟨v, hmem v (Or.inr rfl)⟩), mem_eSet_mk.mpr huv, rfl⟩
  unfold eCard
  rw [← himg, Finset.card_image_of_injective _ hφ_inj]

private lemma walk_agree_of_common_neighbor {V : Type} {G : SimpleGraph V}
    {c₁ c₂ : V → Fin 3} (hc₁ : IsCol3 G c₁) (hc₂ : IsCol3 G c₂)
    (hcn : ∀ w u v, G.Adj u w → G.Adj v w → (c₁ u = c₁ v ↔ c₂ u = c₂ v))
    {x y : V} (p : G.Walk x y) :
    ∀ x₀, G.Adj x₀ x → c₁ x₀ = c₂ x₀ → c₁ x = c₂ x → c₁ y = c₂ y := by
  induction p with
  | nil => intro _ _ _ h; exact h
  | @cons a b d hab p ih =>
    intro x₀ hx₀a heq0 heqa
    have hb_eq : c₁ b = c₂ b := by
      have h1a : c₁ b ≠ c₁ a := (hc₁ a b hab).symm
      have h2a : c₂ b ≠ c₁ a := by rw [heqa]; exact (hc₂ a b hab).symm
      have hx1 : c₁ x₀ ≠ c₁ a := hc₁ x₀ a hx₀a
      by_cases hbx : c₁ b = c₁ x₀
      · have h2 : c₂ b = c₂ x₀ := (hcn a b x₀ hab.symm hx₀a).mp hbx
        rw [hbx, heq0, h2]
      · have h2 : c₂ b ≠ c₂ x₀ := fun h => hbx ((hcn a b x₀ hab.symm hx₀a).mpr h)
        rw [← heq0] at h2
        exact fin3_eq_of_ne_ne hx1.symm h1a hbx h2a h2
    exact ih a hab heqa hb_eq

private lemma exists_common_neighbor_witness {V : Type} {G : SimpleGraph V}
    (hconn : G.Connected) (hedge : ∃ a b, G.Adj a b)
    {c₁ c₂ : V → Fin 3} (hc₁ : IsCol3 G c₁) (hc₂ : IsCol3 G c₂)
    (hdiff : ∃ x y, ¬ (c₁ x = c₁ y ↔ c₂ x = c₂ y)) :
    ∃ u v w, G.Adj u w ∧ G.Adj v w ∧ u ≠ v ∧ ¬ G.Adj u v ∧
      ((c₁ u = c₁ v ∧ c₂ u ≠ c₂ v) ∨ (c₁ u ≠ c₁ v ∧ c₂ u = c₂ v)) := by
  by_contra hno
  have hcn : ∀ w u v, G.Adj u w → G.Adj v w → (c₁ u = c₁ v ↔ c₂ u = c₂ v) := by
    intro w u v huw hvw
    by_cases huv : u = v
    · subst huv; simp
    · by_cases hadj : G.Adj u v
      · have h1 := hc₁ u v hadj; have h2 := hc₂ u v hadj; simp [h1, h2]
      · by_contra hne
        apply hno
        refine ⟨u, v, w, huw, hvw, huv, hadj, ?_⟩
        by_cases h1 : c₁ u = c₁ v
        · exact Or.inl ⟨h1, fun h2 => hne ⟨fun _ => h2, fun _ => h1⟩⟩
        · have h2 : c₂ u = c₂ v := by
            by_contra h2n
            exact hne ⟨fun h => False.elim (h1 h), fun h => False.elim (h2n h)⟩
          exact Or.inr ⟨h1, h2⟩
  obtain ⟨a, b, hab⟩ := hedge
  obtain ⟨σ, hσa, hσb⟩ := fin3_exists_perm_pair (hc₂ a b hab) (hc₁ a b hab)
  let c₂' : V → Fin 3 := fun v => σ (c₂ v)
  have hc₂' : IsCol3 G c₂' := fun u v huv h => hc₂ u v huv (σ.injective h)
  have hcn' : ∀ w u v, G.Adj u w → G.Adj v w → (c₁ u = c₁ v ↔ c₂' u = c₂' v) := by
    intro w u v huw hvw
    rw [hcn w u v huw hvw]
    exact ⟨fun h => congrArg σ h, fun h => σ.injective h⟩
  have hall : ∀ z, c₁ z = c₂' z := by
    intro z
    obtain ⟨p⟩ := hconn.preconnected b z
    exact walk_agree_of_common_neighbor hc₁ hc₂' hcn' p a hab hσa.symm hσb.symm
  obtain ⟨x, y, hxy⟩ := hdiff
  apply hxy
  rw [hall x, hall y]
  exact ⟨fun h => σ.injective h, fun h => congrArg σ h⟩

private lemma pair_verts_le_filter_edges {V : Type} [Fintype V]
    {G : SimpleGraph V} {c₀ : V → Fin 3} (hc₀ : IsCol3 G c₀)
    (huniq : ∀ c, IsCol3 G c → ∀ x y, c₀ x = c₀ y ↔ c x = c y)
    (hall : ∀ r : Fin 3, ∃ v : V, c₀ v = r) (a b : Fin 3) (hab : a ≠ b) :
    ((Finset.univ : Finset V).filter (fun v => c₀ v = a ∨ c₀ v = b)).card ≤
      ((eSet G).filter (fun e => ∀ v ∈ e, c₀ v = a ∨ c₀ v = b)).card + 1 := by
  let S : Set V := {v : V | c₀ v = a ∨ c₀ v = b}
  obtain ⟨va, hva⟩ := hall a
  have : Nonempty S := ⟨⟨va, Or.inl hva⟩⟩
  have hconnS : (G.induce S).Connected := by
    refine SimpleGraph.Connected.mk ?_
    intro ⟨x, hx⟩ ⟨y, hy⟩
    by_contra hnr
    let G_ab := G.induce S
    let K : Set V := {z : V | ∃ hz : z ∈ S, G_ab.Reachable ⟨x, hx⟩ ⟨z, hz⟩}
    let c₂ : V → Fin 3 := fun v => if v ∈ K then Equiv.swap a b (c₀ v) else c₀ v
    have hc₂ : IsCol3 G c₂ := by
      intro u v huv
      by_cases huK : u ∈ K <;> by_cases hvK : v ∈ K
      · simp only [c₂, huK, hvK, ↓reduceIte]
        exact fun h => hc₀ u v huv ((Equiv.swap a b).injective h)
      · simp only [c₂, huK, hvK, ↓reduceIte]
        obtain ⟨hu_ab, hreach⟩ := huK
        have hv_not_ab : v ∉ S := fun hv_ab => hvK ⟨hv_ab, hreach.trans (SimpleGraph.Adj.reachable huv)⟩
        have hswap_ab : Equiv.swap a b (c₀ u) = a ∨ Equiv.swap a b (c₀ u) = b := by
          rcases hu_ab with h | h <;> rw [h]
          · exact Or.inr (Equiv.swap_apply_left a b)
          · exact Or.inl (Equiv.swap_apply_right a b)
        intro heq
        rw [heq] at hswap_ab
        exact hv_not_ab hswap_ab
      · simp only [c₂, huK, hvK, ↓reduceIte]
        obtain ⟨hv_ab, hreach⟩ := hvK
        have hu_not_ab : u ∉ S := fun hu_ab => huK ⟨hu_ab, hreach.trans (SimpleGraph.Adj.reachable huv.symm)⟩
        have hswap_ab : Equiv.swap a b (c₀ v) = a ∨ Equiv.swap a b (c₀ v) = b := by
          rcases hv_ab with h | h <;> rw [h]
          · exact Or.inr (Equiv.swap_apply_left a b)
          · exact Or.inl (Equiv.swap_apply_right a b)
        intro heq
        rw [← heq] at hswap_ab
        exact hu_not_ab hswap_ab
      · simp only [c₂, huK, hvK, ↓reduceIte]
        exact hc₀ u v huv
    have hxK : x ∈ K := ⟨hx, SimpleGraph.Reachable.refl _⟩
    have hyK : y ∉ K := fun ⟨_, hr⟩ => hnr hr
    have hxy := huniq c₂ hc₂ x y
    simp only [c₂, hxK, hyK, ↓reduceIte] at hxy
    rcases hx with hxa | hxb <;> rcases hy with hya | hyb
    · rw [hxa, hya, Equiv.swap_apply_left] at hxy; exact hab.symm (hxy.mp rfl)
    · rw [hxa, hyb, Equiv.swap_apply_left] at hxy; exact hab (hxy.mpr rfl)
    · rw [hxb, hya, Equiv.swap_apply_right] at hxy; exact hab.symm (hxy.mpr rfl)
    · rw [hxb, hyb, Equiv.swap_apply_right] at hxy; exact hab (hxy.mp rfl)
  have h1 := card_verts_le_eCard_add_one hconnS
  have h2 : eCard (G.induce S) = ((eSet G).filter (fun e => ∀ v ∈ e, c₀ v = a ∨ c₀ v = b)).card := by
    convert induce_eCard G S
  have h3 : Fintype.card S = ((Finset.univ : Finset V).filter (fun v => c₀ v = a ∨ c₀ v = b)).card := by
    convert Fintype.card_subtype (fun v => c₀ v = a ∨ c₀ v = b)
  omega

private lemma card_edges_ge_two_verts_sub_three_of_unique {V : Type} [Fintype V]
    {G : SimpleGraph V} (hedge : 0 < eCard G)
    {c₀ : V → Fin 3} (hc₀ : IsCol3 G c₀)
    (huniq : ∀ c, IsCol3 G c → ∀ x y, c₀ x = c₀ y ↔ c x = c y) :
    2 * Fintype.card V ≤ eCard G + 3 := by
  by_cases hall : ∀ r : Fin 3, ∃ v : V, c₀ v = r
  · have h01 := pair_verts_le_filter_edges hc₀ huniq hall 0 1 (by decide)
    have h12 := pair_verts_le_filter_edges hc₀ huniq hall 1 2 (by decide)
    have h02 := pair_verts_le_filter_edges hc₀ huniq hall 0 2 (by decide)
    let E01 := (eSet G).filter (fun e => ∀ v ∈ e, c₀ v = 0 ∨ c₀ v = 1)
    let E12 := (eSet G).filter (fun e => ∀ v ∈ e, c₀ v = 1 ∨ c₀ v = 2)
    let E02 := (eSet G).filter (fun e => ∀ v ∈ e, c₀ v = 0 ∨ c₀ v = 2)
    have hdisj01_12 : Disjoint E01 E12 := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      induction e using Sym2.ind with
      | _ u v =>
        simp only [E01, E12, Finset.mem_filter, mem_eSet_mk, Sym2.mem_iff] at h1 h2
        have huv := hc₀ u v h1.1
        have hu1 := h1.2 u (Or.inl rfl); have hu2 := h2.2 u (Or.inl rfl)
        have hv1 := h1.2 v (Or.inr rfl); have hv2 := h2.2 v (Or.inr rfl)
        have hu : c₀ u = 1 := by rcases hu1 with h | h <;> rcases hu2 with h' | h' <;> simp_all
        have hv : c₀ v = 1 := by rcases hv1 with h | h <;> rcases hv2 with h' | h' <;> simp_all
        exact huv (hu.trans hv.symm)
    have hdisj012_02 : Disjoint (E01 ∪ E12) E02 := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      induction e using Sym2.ind with
      | _ u v =>
        simp only [E01, E12, E02, Finset.mem_union, Finset.mem_filter,
          mem_eSet_mk, Sym2.mem_iff] at h1 h2
        have huv := hc₀ u v h2.1
        have hu2 := h2.2 u (Or.inl rfl); have hv2 := h2.2 v (Or.inr rfl)
        rcases h1 with h1 | h1
        · have hu1 := h1.2 u (Or.inl rfl); have hv1 := h1.2 v (Or.inr rfl)
          have hu : c₀ u = 0 := by rcases hu1 with h | h <;> rcases hu2 with h' | h' <;> simp_all
          have hv : c₀ v = 0 := by rcases hv1 with h | h <;> rcases hv2 with h' | h' <;> simp_all
          exact huv (hu.trans hv.symm)
        · have hu1 := h1.2 u (Or.inl rfl); have hv1 := h1.2 v (Or.inr rfl)
          have hu : c₀ u = 2 := by rcases hu1 with h | h <;> rcases hu2 with h' | h' <;> simp_all
          have hv : c₀ v = 2 := by rcases hv1 with h | h <;> rcases hv2 with h' | h' <;> simp_all
          exact huv (hu.trans hv.symm)
    have hEsum : E01.card + E12.card + E02.card ≤ eCard G := by
      have hsub : (E01 ∪ E12) ∪ E02 ⊆ eSet G := by
        intro e he
        simp only [E01, E12, E02, Finset.mem_union, Finset.mem_filter] at he
        rcases he with (h | h) | h <;> exact h.1
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj012_02, Finset.card_union_of_disjoint hdisj01_12] at hle
      exact hle
    let F0 := (Finset.univ : Finset V).filter (fun v => c₀ v = 0)
    let F1 := (Finset.univ : Finset V).filter (fun v => c₀ v = 1)
    let F2 := (Finset.univ : Finset V).filter (fun v => c₀ v = 2)
    have hd01 : Disjoint F0 F1 := by
      rw [Finset.disjoint_left]; intro v h1 h2; simp_all [F0, F1]
    have hd12 : Disjoint F1 F2 := by
      rw [Finset.disjoint_left]; intro v h1 h2; simp_all [F1, F2]
    have hd02 : Disjoint F0 F2 := by
      rw [Finset.disjoint_left]; intro v h1 h2; simp_all [F0, F2]
    have hd01_2 : Disjoint (F0 ∪ F1) F2 := by
      rw [Finset.disjoint_union_left]; exact ⟨hd02, hd12⟩
    have h0 : ((Finset.univ : Finset V).filter (fun v => c₀ v = 0 ∨ c₀ v = 1)).card = F0.card + F1.card := by
      rw [← Finset.card_union_of_disjoint hd01]; congr 1; ext v; simp [F0, F1]
    have h1 : ((Finset.univ : Finset V).filter (fun v => c₀ v = 1 ∨ c₀ v = 2)).card = F1.card + F2.card := by
      rw [← Finset.card_union_of_disjoint hd12]; congr 1; ext v; simp [F1, F2]
    have h2 : ((Finset.univ : Finset V).filter (fun v => c₀ v = 0 ∨ c₀ v = 2)).card = F0.card + F2.card := by
      rw [← Finset.card_union_of_disjoint hd02]; congr 1; ext v; simp [F0, F2]
    have hunion : (F0 ∪ F1) ∪ F2 = Finset.univ := by
      ext v
      simp only [F0, F1, F2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hcases : c₀ v = 0 ∨ c₀ v = 1 ∨ c₀ v = 2 := by
        generalize c₀ v = c; fin_cases c <;> simp
      rcases hcases with h | h | h <;> simp [h]
    have htot : F0.card + F1.card + F2.card = Fintype.card V := by
      have hc := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hd01_2, Finset.card_union_of_disjoint hd01, Finset.card_univ] at hc
      exact hc
    dsimp only [E01, E12, E02] at hEsum
    omega
  · push Not at hall
    obtain ⟨r, hr⟩ := hall
    obtain ⟨a, b, hab⟩ := (eCard_pos_iff G).mp hedge
    have hV_le_two : ∀ v : V, v = a ∨ v = b := by
      intro v
      by_contra hne
      push Not at hne
      have hcol : c₀ v = c₀ a ∨ c₀ v = c₀ b := by
        have hva := hr a; have hvb := hr b; have hvv := hr v
        have hcab := hc₀ a b hab
        generalize c₀ a = ca at *; generalize c₀ b = cb at *; generalize c₀ v = cv at *
        fin_cases r <;> fin_cases ca <;> fin_cases cb <;> fin_cases cv <;> simp_all
      let c₂ : V → Fin 3 := fun z => if z = v then r else c₀ z
      have hc₂ : IsCol3 G c₂ := by
        intro x y hxy
        by_cases hxv : x = v <;> by_cases hyv : y = v
        · exact False.elim (G.ne_of_adj hxy (hxv.trans hyv.symm))
        · simp only [c₂, hxv, hyv, ↓reduceIte]; exact (hr y).symm
        · simp only [c₂, hxv, hyv, ↓reduceIte]; exact hr x
        · simp only [c₂, hxv, hyv, ↓reduceIte]; exact hc₀ x y hxy
      rcases hcol with hcol | hcol
      · have h := (huniq c₂ hc₂ v a).mp hcol
        simp only [c₂, ↓reduceIte, hne.1.symm] at h; exact hr a h.symm
      · have h := (huniq c₂ hc₂ v b).mp hcol
        simp only [c₂, ↓reduceIte, hne.2.symm] at h; exact hr b h.symm
    have hcardV : Fintype.card V ≤ 2 := by
      have hsub : (Finset.univ : Finset V) ⊆ {a, b} := by intro v _; simp [hV_le_two v]
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    omega

private def contractGraph {V : Type} (G : SimpleGraph V) (u v : V) (huv : u ≠ v) :
    SimpleGraph {x : V // x ≠ v} where
  Adj a b :=
    let f : V → {x : V // x ≠ v} := fun x => if hx : x = v then ⟨u, huv⟩ else ⟨x, hx⟩
    a ≠ b ∧ ∃ x y, f x = a ∧ f y = b ∧ G.Adj x y
  symm := ⟨fun _ _ ⟨hab, x, y, hx, hy, hxy⟩ => ⟨hab.symm, y, x, hy, hx, hxy.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private lemma addEdge_eCard {V : Type} [Fintype V] (G : SimpleGraph V)
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    eCard (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) = eCard G + 1 := by
  let Gplus : SimpleGraph V := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  have hGplus_edge : eSet Gplus = insert s(u, v) (eSet G) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Gplus, mem_eSet_mk, Finset.mem_insert,
        SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
      constructor
      · rintro (h | ⟨heq, _⟩)
        · exact Or.inr h
        · exact Or.inl heq
      · rintro (heq | h)
        · refine Or.inr ⟨heq, ?_⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huv
          · exact huv.symm
        · exact Or.inl h
  unfold eCard
  rw [hGplus_edge, Finset.card_insert_of_notMem]
  rw [mem_eSet_mk]
  exact hnadj

private lemma contractGraph_edges {V : Type} [Fintype V] (G : SimpleGraph V)
    {u v w : V} (huv : u ≠ v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    0 < eCard (contractGraph G u v huv) ∧
    eCard (contractGraph G u v huv) + 1 ≤ eCard G := by
  let Gcon := contractGraph G u v huv
  let f : V → {x : V // x ≠ v} := fun z => if hz : z = v then ⟨u, huv⟩ else ⟨z, hz⟩
  have hf_u : f u = ⟨u, huv⟩ := by simp [f, huv]
  have hf_v : f v = ⟨u, huv⟩ := by simp [f]
  have hw_ne_v : w ≠ v := (G.ne_of_adj hvw).symm
  have hw_ne_u : w ≠ u := (G.ne_of_adj huw).symm
  have hf_w : f w = ⟨w, hw_ne_v⟩ := by simp [f, hw_ne_v]
  refine ⟨?_, ?_⟩
  · rw [eCard_pos_iff]
    exact ⟨⟨u, huv⟩, ⟨w, hw_ne_v⟩, fun h => hw_ne_u (congrArg Subtype.val h).symm, u, w, hf_u, hf_w, huw⟩
  · let φ : Sym2 V → Sym2 {x : V // x ≠ v} := Sym2.map f
    have hsub : eSet Gcon ⊆ ((eSet G).erase s(v, w)).image φ := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : Gcon.Adj a b := mem_eSet_mk.mp he
        obtain ⟨_, p, q, hp, hq, hpq⟩ := hadj
        change f p = a at hp
        change f q = b at hq
        rw [Finset.mem_image]
        by_cases heq_vw : s(p, q) = s(v, w)
        · refine ⟨s(u, w), Finset.mem_erase.mpr ⟨?_, mem_eSet_mk.mpr huw⟩, ?_⟩
          · intro h
            rw [Sym2.eq_iff] at h
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact huv h1
            · exact hw_ne_u h1.symm
          · have hfeq : φ s(p, q) = s(a, b) := by
              change s(f p, f q) = s(a, b); rw [hp, hq]
            rw [heq_vw] at hfeq
            change s(f u, f w) = s(a, b)
            change s(f v, f w) = s(a, b) at hfeq
            rw [hf_u, hf_w]
            rw [hf_v, hf_w] at hfeq
            exact hfeq
        · refine ⟨s(p, q), Finset.mem_erase.mpr ⟨heq_vw, mem_eSet_mk.mpr hpq⟩, ?_⟩
          change s(f p, f q) = s(a, b); rw [hp, hq]
    have h1 : eCard (contractGraph G u v huv) ≤ (((eSet G).erase s(v, w)).image φ).card :=
      Finset.card_le_card hsub
    have h2 := Finset.card_image_le (s := (eSet G).erase s(v, w)) (f := φ)
    have h3 : ((eSet G).erase s(v, w)).card + 1 = eCard G := by
      unfold eCard
      rw [Finset.card_erase_of_mem (mem_eSet_mk.mpr hvw)]
      have hpos : 0 < (eSet G).card := Finset.card_pos.mpr ⟨s(v, w), mem_eSet_mk.mpr hvw⟩
      omega
    omega

private lemma col3_split_add_contract {V : Type} [Fintype V] (G : SimpleGraph V)
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    col3 G = col3 (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) + col3 (contractGraph G u v huv) := by
  let Gplus : SimpleGraph V := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  let Gcon := contractGraph G u v huv
  let f : V → {x : V // x ≠ v} := fun z => if hz : z = v then ⟨u, huv⟩ else ⟨z, hz⟩
  have hf_u : f u = ⟨u, huv⟩ := by simp [f, huv]
  have hf_v : f v = ⟨u, huv⟩ := by simp [f]
  let S := (Finset.univ : Finset (V → Fin 3)).filter (fun c => IsCol3 G c)
  let S_ne := S.filter (fun c => c u ≠ c v)
  let S_eq := S.filter (fun c => ¬ (c u ≠ c v))
  have hpart : S.card = S_ne.card + S_eq.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := S) (p := fun c => c u ≠ c v)]
  have hS_ne : S_ne.card = col3 Gplus := by
    unfold col3
    congr 1; ext c
    simp only [S_ne, S, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [IsCol3, Gplus, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hc, hne⟩ a b (h | ⟨heq, _⟩)
      · exact hc a b h
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne
        · exact hne.symm
    · intro hc
      exact ⟨fun a b hab => hc a b (Or.inl hab), hc u v (Or.inr ⟨rfl, huv⟩)⟩
  have hS_eq : S_eq.card = col3 Gcon := by
    let φ : ({x : V // x ≠ v} → Fin 3) → (V → Fin 3) := fun c z => c (f z)
    have hφ_inj : Function.Injective φ := by
      intro c₁ c₂ h
      funext ⟨z, hz⟩
      have h1 := congrFun h z
      simp only [φ, f, hz, ↓reduceDIte] at h1
      exact h1
    have himg : ((Finset.univ : Finset ({x : V // x ≠ v} → Fin 3)).filter
        (fun c => IsCol3 Gcon c)).image φ = S_eq := by
      ext c
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S_eq, S, not_not]
      constructor
      · rintro ⟨c', hc', rfl⟩
        refine ⟨fun a b hab => ?_, ?_⟩
        · have hne_f : f a ≠ f b := by
            intro hfeq
            by_cases ha : a = v <;> by_cases hb : b = v
            · exact G.ne_of_adj hab (ha.trans hb.symm)
            · simp only [f, ha, hb, ↓reduceDIte, Subtype.mk.injEq] at hfeq
              rw [ha, ← hfeq] at hab; exact hnadj hab.symm
            · simp only [f, ha, hb, ↓reduceDIte, Subtype.mk.injEq] at hfeq
              rw [hb, hfeq] at hab; exact hnadj hab
            · simp only [f, ha, hb, ↓reduceDIte, Subtype.mk.injEq] at hfeq
              exact G.ne_of_adj hab hfeq
          exact hc' (f a) (f b) ⟨hne_f, a, b, rfl, rfl, hab⟩
        · simp [φ, hf_u, hf_v]
      · rintro ⟨hc, heq_uv⟩
        refine ⟨fun z => c z.1, ?_, ?_⟩
        · intro a b ⟨_, p, q, hp, hq, hpq⟩
          have hfp : c (f p).1 = c p := by
            by_cases h : p = v
            · subst h; simp [f, heq_uv]
            · simp [f, h]
          have hfq : c (f q).1 = c q := by
            by_cases h : q = v
            · subst h; simp [f, heq_uv]
            · simp [f, h]
          dsimp only
          rw [← hp, ← hq, hfp, hfq]
          exact hc p q hpq
        · funext z
          by_cases h : z = v
          · subst h; simp [φ, f, heq_uv]
          · simp [φ, f, h]
    unfold col3
    rw [← himg, Finset.card_image_of_injective _ hφ_inj]
    congr 1; ext c; simp
  simpa [col3, S, hS_ne, hS_eq] using hpart

private lemma disconnected_split {V : Type} [Fintype V] (G : SimpleGraph V) (S : Set V)
    [Fintype S] [Fintype ↑Sᶜ]
    (hno_cross : ∀ u v, G.Adj u v → (u ∈ S ↔ v ∈ S)) :
    col3 G = col3 (G.induce S) * col3 (G.induce Sᶜ) ∧
    eCard G = eCard (G.induce S) + eCard (G.induce Sᶜ) := by
  let G₁ := G.induce S
  let G₂ := G.induce Sᶜ
  refine ⟨?_, ?_⟩
  · let φ : ((S → Fin 3) × (↑Sᶜ → Fin 3)) → (V → Fin 3) :=
      fun p v => if hv : v ∈ S then p.1 ⟨v, hv⟩ else p.2 ⟨v, hv⟩
    have hφ_inj : Function.Injective φ := by
      intro ⟨f₁, g₁⟩ ⟨f₂, g₂⟩ h
      apply Prod.ext
      · funext ⟨v, hv⟩
        have := congrFun h v; simp only [φ, hv, ↓reduceDIte] at this; exact this
      · funext ⟨v, hv⟩
        have hv' : v ∉ S := hv
        have := congrFun h v; simp only [φ, hv', ↓reduceDIte] at this; exact this
    have himg : (((Finset.univ : Finset (S → Fin 3)).filter (fun c => IsCol3 G₁ c)) ×ˢ
        ((Finset.univ : Finset (↑Sᶜ → Fin 3)).filter (fun c => IsCol3 G₂ c))).image φ =
        (Finset.univ : Finset (V → Fin 3)).filter (fun c => IsCol3 G c) := by
      ext c
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and, Prod.exists]
      constructor
      · rintro ⟨f, g, ⟨hf, hg⟩, rfl⟩ u v huv
        by_cases hu : u ∈ S
        · have hv : v ∈ S := (hno_cross u v huv).mp hu
          simp only [φ, hu, hv, ↓reduceDIte]
          exact hf ⟨u, hu⟩ ⟨v, hv⟩ huv
        · have hv : v ∉ S := fun h => hu ((hno_cross u v huv).mpr h)
          simp only [φ, hu, hv, ↓reduceDIte]
          exact hg ⟨u, hu⟩ ⟨v, hv⟩ huv
      · intro hc
        refine ⟨fun x => c x.1, fun x => c x.1,
          ⟨fun x y hxy => hc x.1 y.1 hxy, fun x y hxy => hc x.1 y.1 hxy⟩, ?_⟩
        funext v
        by_cases hv : v ∈ S <;> simp [φ, hv]
    unfold col3
    rw [← himg, Finset.card_image_of_injective _ hφ_inj, Finset.card_product]
    congr 1
    · refine Finset.card_bij (fun c _ => c) (fun c hc => by simpa [G₁] using hc)
        (fun _ _ _ _ h => h) (fun b hb => ⟨b, by simpa [G₁] using hb, rfl⟩)
    · refine Finset.card_bij (fun c _ => c) (fun c hc => by simpa [G₂] using hc)
        (fun _ _ _ _ h => h) (fun b hb => ⟨b, by simpa [G₂] using hb, rfl⟩)
  · have hE1 : eCard (G.induce S) = ((eSet G).filter (fun e => ∀ v ∈ e, v ∈ S)).card := by
      convert induce_eCard G S
    have hE2 : eCard (G.induce Sᶜ) = ((eSet G).filter (fun e => ∀ v ∈ e, v ∈ Sᶜ)).card := by
      convert induce_eCard G Sᶜ
    rw [hE1, hE2]
    let E₁ := (eSet G).filter (fun e => ∀ v ∈ e, v ∈ S)
    let E₂ := (eSet G).filter (fun e => ∀ v ∈ e, v ∈ Sᶜ)
    have hdisj : Disjoint E₁ E₂ := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      induction e using Sym2.ind with
      | _ u v =>
        simp only [E₁, E₂, Finset.mem_filter, Sym2.mem_iff, Set.mem_compl_iff] at h1 h2
        exact h2.2 u (Or.inl rfl) (h1.2 u (Or.inl rfl))
    have hunion : E₁ ∪ E₂ = eSet G := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [E₁, E₂, Finset.mem_union, Finset.mem_filter,
          mem_eSet_mk, Sym2.mem_iff, Set.mem_compl_iff]
        constructor
        · rintro (h | h) <;> exact h.1
        · intro huv
          by_cases hu : u ∈ S
          · exact Or.inl ⟨huv, fun w hw => by rcases hw with rfl | rfl; exact hu; exact (hno_cross u w huv).mp hu⟩
          · exact Or.inr ⟨huv, fun w hw => by rcases hw with rfl | rfl; exact hu; exact fun h => hu ((hno_cross u w huv).mpr h)⟩
    unfold eCard
    rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma col3_sq_bound :
    ∀ m : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = m → 0 < col3 G → 0 < eCard G →
      4 * 3 ^ (2 * m) ≤ (col3 G) ^ 2 * 3 ^ (eCard G + 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ihm =>
    intro V _ G hVm hpos hedge
    suffices hinner : ∀ k : ℕ, ∀ G : SimpleGraph V,
        eCard (⊤ : SimpleGraph V) - eCard G = k →
        0 < col3 G → 0 < eCard G →
        4 * 3 ^ (2 * m) ≤ (col3 G) ^ 2 * 3 ^ (eCard G + 1) by
      exact hinner _ G rfl hpos hedge
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ihk =>
      intro G hGk hpos hedge
      by_cases hconn : G.Connected
      · by_cases huniq : ∀ c₁ c₂, IsCol3 G c₁ → IsCol3 G c₂ → ∀ x y, c₁ x = c₁ y ↔ c₂ x = c₂ y
        · obtain ⟨c₀, hc₀⟩ := (col3_pos_iff G).mp hpos
          have h6 : 6 ≤ col3 G := col3_ge_six_of_pos_edge hpos hedge
          have hE := card_edges_ge_two_verts_sub_three_of_unique hedge hc₀
            (fun c hc => huniq c₀ c hc₀ hc)
          rw [hVm] at hE
          have hpow : 3 ^ (2 * m) ≤ 3 ^ (eCard G + 3) :=
            Nat.pow_le_pow_right (by omega) hE
          calc 4 * 3 ^ (2 * m) ≤ 4 * 3 ^ (eCard G + 3) := Nat.mul_le_mul_left 4 hpow
            _ = 36 * 3 ^ (eCard G + 1) := by
                have : 3 ^ (eCard G + 3) = 9 * 3 ^ (eCard G + 1) := by
                  rw [show eCard G + 3 = (eCard G + 1) + 2 by omega, pow_add]; ring
                rw [this]; ring
            _ ≤ (col3 G) ^ 2 * 3 ^ (eCard G + 1) := by
                apply Nat.mul_le_mul_right; nlinarith
        · have huniq' : ∃ c₁ c₂, IsCol3 G c₁ ∧ IsCol3 G c₂ ∧ ∃ x y, ¬ (c₁ x = c₁ y ↔ c₂ x = c₂ y) := by
            by_contra hno
            apply huniq
            intro c₁ c₂ hc₁ hc₂ x y
            by_contra hne
            exact hno ⟨c₁, c₂, hc₁, hc₂, x, y, hne⟩
          obtain ⟨c₁, c₂, hc₁, hc₂, x, y, hdiff⟩ := huniq'
          have hedge_ex : ∃ a b, G.Adj a b := (eCard_pos_iff G).mp hedge
          obtain ⟨u, v, w, huw, hvw, huv, hnadj, hcases⟩ :=
            exists_common_neighbor_witness hconn hedge_ex hc₁ hc₂ ⟨x, y, hdiff⟩
          have ⟨c_eq, c_ne, hc_eq, hc_ne, hceq_uv, hcne_uv⟩ :
              ∃ c_eq c_ne : V → Fin 3, IsCol3 G c_eq ∧ IsCol3 G c_ne ∧
                c_eq u = c_eq v ∧ c_ne u ≠ c_ne v := by
            rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨c₁, c₂, hc₁, hc₂, h1, h2⟩
            · exact ⟨c₂, c₁, hc₂, hc₁, h2, h1⟩
          let Gplus : SimpleGraph V := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
          let Gcon := contractGraph G u v huv
          have hGplus_card : eCard Gplus = eCard G + 1 :=
            addEdge_eCard G huv hnadj
          have hGplus_pos : 0 < col3 Gplus := by
            rw [col3_pos_iff]
            refine ⟨c_ne, fun a b hab => ?_⟩
            simp only [Gplus, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
              Set.mem_singleton_iff] at hab
            rcases hab with h | ⟨heq, _⟩
            · exact hc_ne a b h
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hcne_uv
              · exact hcne_uv.symm
          have hGplus_le_top : eCard Gplus ≤ eCard (⊤ : SimpleGraph V) := by
            apply Finset.card_le_card
            intro e he
            induction e using Sym2.ind with
            | _ a b => exact mem_eSet_mk.mpr (Gplus.ne_of_adj (mem_eSet_mk.mp he))
          have hk_lt : eCard (⊤ : SimpleGraph V) - eCard Gplus < k := by omega
          have hGplus_edge_pos : 0 < eCard Gplus := by omega
          have hbound_plus : 4 * 3 ^ (2 * m) ≤ (col3 Gplus) ^ 2 * 3 ^ (eCard G + 2) := by
            have h := ihk (eCard (⊤ : SimpleGraph V) - eCard Gplus)
              hk_lt Gplus rfl hGplus_pos hGplus_edge_pos
            rw [hGplus_card] at h
            exact h
          have hGcon_V : Fintype.card {x : V // x ≠ v} = m - 1 := by
            have h1 : Fintype.card {x : V // x = v} = 1 := Fintype.card_unique
            have h2 := Fintype.card_subtype_compl (fun x : V => x = v)
            change Fintype.card {x : V // x ≠ v} = Fintype.card V - Fintype.card {x : V // x = v} at h2
            rw [h2, h1, hVm]
          have hm_ge_one : 1 ≤ m := by rw [← hVm]; exact Fintype.card_pos_iff.mpr ⟨v⟩
          have hGcon_lt : m - 1 < m := by omega
          obtain ⟨hGcon_edge_pos, hGcon_edge_le⟩ := contractGraph_edges G huv huw hvw
          have hGcon_pos : 0 < col3 Gcon := by
            rw [col3_pos_iff]
            refine ⟨fun z => c_eq z.1, ?_⟩
            intro a b ⟨_, p, q, hp, hq, hpq⟩
            let f : V → {x : V // x ≠ v} := fun z => if hz : z = v then ⟨u, huv⟩ else ⟨z, hz⟩
            have hfp : c_eq (f p).1 = c_eq p := by
              by_cases h : p = v
              · subst h; simp [f, hceq_uv]
              · simp [f, h]
            have hfq : c_eq (f q).1 = c_eq q := by
              by_cases h : q = v
              · subst h; simp [f, hceq_uv]
              · simp [f, h]
            dsimp only
            rw [← hp, ← hq, hfp, hfq]
            exact hc_eq p q hpq
          have hbound_con_raw := ihm (m - 1) hGcon_lt Gcon hGcon_V hGcon_pos hGcon_edge_pos
          have hbound_con : 4 * 3 ^ (2 * m) ≤ (col3 Gcon) ^ 2 * 3 ^ (eCard G + 2) := by
            have h1 : 3 ^ (eCard Gcon + 1) ≤ 3 ^ eCard G :=
              Nat.pow_le_pow_right (by omega) hGcon_edge_le
            have h2 : 4 * 3 ^ (2 * (m - 1)) ≤ (col3 Gcon) ^ 2 * 3 ^ eCard G :=
              hbound_con_raw.trans (Nat.mul_le_mul_left _ h1)
            have hmul := Nat.mul_le_mul_right (3 ^ 2) h2
            have hlhs : 4 * 3 ^ (2 * (m - 1)) * 3 ^ 2 = 4 * 3 ^ (2 * m) := by
              rw [mul_assoc, ← pow_add]; congr 2; omega
            have hrhs : (col3 Gcon) ^ 2 * 3 ^ eCard G * 3 ^ 2 =
                (col3 Gcon) ^ 2 * 3 ^ (eCard G + 2) := by rw [mul_assoc, ← pow_add]
            rw [hlhs, hrhs] at hmul; exact hmul
          have hsplit := col3_split_add_contract G huv hnadj
          rw [hsplit]
          have hpow_step : 3 ^ (eCard G + 2) = 3 * 3 ^ (eCard G + 1) := by
            rw [show eCard G + 2 = (eCard G + 1) + 1 by omega, pow_succ]; ring
          rw [hpow_step] at hbound_plus hbound_con
          rcases le_total (col3 Gplus) (col3 Gcon) with hle | hle
          · calc 4 * 3 ^ (2 * m) ≤ (col3 Gplus) ^ 2 * (3 * 3 ^ (eCard G + 1)) := hbound_plus
              _ = (3 * (col3 Gplus) ^ 2) * 3 ^ (eCard G + 1) := by ring
              _ ≤ (col3 Gplus + col3 Gcon) ^ 2 * 3 ^ (eCard G + 1) := by
                  apply Nat.mul_le_mul_right; nlinarith
          · calc 4 * 3 ^ (2 * m) ≤ (col3 Gcon) ^ 2 * (3 * 3 ^ (eCard G + 1)) := hbound_con
              _ = (3 * (col3 Gcon) ^ 2) * 3 ^ (eCard G + 1) := by ring
              _ ≤ (col3 Gplus + col3 Gcon) ^ 2 * 3 ^ (eCard G + 1) := by
                  apply Nat.mul_le_mul_right; nlinarith
      · obtain ⟨a₀, _, _⟩ := (eCard_pos_iff G).mp hedge
        have : Nonempty V := ⟨a₀⟩
        have hnotpre : ¬ G.Preconnected := fun hp => hconn (SimpleGraph.Connected.mk hp)
        simp only [SimpleGraph.Preconnected, not_forall] at hnotpre
        obtain ⟨a, b, hnab⟩ := hnotpre
        let S : Set V := {v : V | G.Reachable a v}
        let G₁ := G.induce S
        let G₂ := G.induce Sᶜ
        have hS_pos : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨⟨a, SimpleGraph.Reachable.refl a⟩⟩
        have hSc_pos : 0 < Fintype.card ↑Sᶜ := Fintype.card_pos_iff.mpr ⟨⟨b, hnab⟩⟩
        have hVsum : Fintype.card S + Fintype.card ↑Sᶜ = m := by
          rw [← hVm, Fintype.card_subtype, Fintype.card_subtype]
          have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) (p := fun v => v ∈ S)
          rw [Finset.card_univ] at h
          exact h
        have hS_lt : Fintype.card S < m := by omega
        have hSc_lt : Fintype.card ↑Sᶜ < m := by omega
        have hno_cross : ∀ u v, G.Adj u v → (u ∈ S ↔ v ∈ S) := fun u v huv =>
          ⟨fun h => h.trans huv.reachable, fun h => h.trans huv.symm.reachable⟩
        obtain ⟨hcol_mul, hEsum⟩ := disconnected_split G S hno_cross
        have hpos₁ : 0 < col3 (G.induce S) := Nat.pos_of_mul_pos_right (hcol_mul ▸ hpos)
        have hpos₂ : 0 < col3 (G.induce Sᶜ) := Nat.pos_of_mul_pos_left (hcol_mul ▸ hpos)
        have hbound_arith : ∀ (v₁ v₂ e₁ e₂ p₁ p₂ : ℕ),
            v₁ + v₂ = m →
            (e₁ = 0 → p₁ = 3 ^ v₁) →
            (e₂ = 0 → p₂ = 3 ^ v₂) →
            (0 < e₁ → 4 * 3 ^ (2 * v₁) ≤ p₁ ^ 2 * 3 ^ (e₁ + 1)) →
            (0 < e₂ → 4 * 3 ^ (2 * v₂) ≤ p₂ ^ 2 * 3 ^ (e₂ + 1)) →
            0 < e₁ + e₂ →
            4 * 3 ^ (2 * m) ≤ (p₁ * p₂) ^ 2 * 3 ^ (e₁ + e₂ + 1) := by
          intro v₁ v₂ e₁ e₂ p₁ p₂ hv hp1z hp2z hp1p hp2p hepos
          rw [← hv]
          by_cases he1 : e₁ = 0
          · have he2 : 0 < e₂ := by omega
            rw [hp1z he1, he1, zero_add]
            have h2 := hp2p he2
            calc 4 * 3 ^ (2 * (v₁ + v₂))
                = (3 ^ v₁) ^ 2 * (4 * 3 ^ (2 * v₂)) := by
                    rw [mul_add, pow_add, show (3 ^ v₁) ^ 2 = 3 ^ (2 * v₁) by
                      rw [← pow_mul, mul_comm]]; ring
              _ ≤ (3 ^ v₁) ^ 2 * (p₂ ^ 2 * 3 ^ (e₂ + 1)) := Nat.mul_le_mul_left _ h2
              _ = (3 ^ v₁ * p₂) ^ 2 * 3 ^ (e₂ + 1) := by ring
          · by_cases he2 : e₂ = 0
            · have he1' : 0 < e₁ := by omega
              rw [hp2z he2, he2, add_zero]
              have h1 := hp1p he1'
              calc 4 * 3 ^ (2 * (v₁ + v₂))
                  = (4 * 3 ^ (2 * v₁)) * (3 ^ v₂) ^ 2 := by
                      rw [mul_add, pow_add, show (3 ^ v₂) ^ 2 = 3 ^ (2 * v₂) by
                        rw [← pow_mul, mul_comm]]; ring
                _ ≤ (p₁ ^ 2 * 3 ^ (e₁ + 1)) * (3 ^ v₂) ^ 2 := Nat.mul_le_mul_right _ h1
                _ = (p₁ * 3 ^ v₂) ^ 2 * 3 ^ (e₁ + 1) := by ring
            · have h1 := hp1p (by omega)
              have h2 := hp2p (by omega)
              have hmul := Nat.mul_le_mul h1 h2
              have hlhs : 4 * 3 ^ (2 * v₁) * (4 * 3 ^ (2 * v₂)) = 16 * 3 ^ (2 * (v₁ + v₂)) := by
                rw [mul_add, pow_add]; ring
              have hrhs : p₁ ^ 2 * 3 ^ (e₁ + 1) * (p₂ ^ 2 * 3 ^ (e₂ + 1)) =
                  3 * ((p₁ * p₂) ^ 2 * 3 ^ (e₁ + e₂ + 1)) := by
                have hexp : 3 ^ (e₁ + 1) * 3 ^ (e₂ + 1) = 3 * 3 ^ (e₁ + e₂ + 1) := by
                  rw [← pow_add, show e₁ + 1 + (e₂ + 1) = (e₁ + e₂ + 1) + 1 by omega, pow_succ]; ring
                calc p₁ ^ 2 * 3 ^ (e₁ + 1) * (p₂ ^ 2 * 3 ^ (e₂ + 1))
                    = (p₁ * p₂) ^ 2 * (3 ^ (e₁ + 1) * 3 ^ (e₂ + 1)) := by ring
                  _ = (p₁ * p₂) ^ 2 * (3 * 3 ^ (e₁ + e₂ + 1)) := by rw [hexp]
                  _ = 3 * ((p₁ * p₂) ^ 2 * 3 ^ (e₁ + e₂ + 1)) := by ring
              rw [hlhs, hrhs] at hmul
              have h12 : 3 * (4 * 3 ^ (2 * (v₁ + v₂))) ≤ 16 * 3 ^ (2 * (v₁ + v₂)) := by
                have : 3 * (4 * 3 ^ (2 * (v₁ + v₂))) = 12 * 3 ^ (2 * (v₁ + v₂)) := by ring
                rw [this]; exact Nat.mul_le_mul_right _ (by omega)
              exact Nat.le_of_mul_le_mul_left (h12.trans hmul) (by omega)
        rw [hcol_mul, hEsum]
        exact hbound_arith (Fintype.card S) (Fintype.card ↑Sᶜ) (eCard (G.induce S)) (eCard (G.induce Sᶜ))
          (col3 (G.induce S)) (col3 (G.induce Sᶜ)) hVsum
          (fun h0 => col3_eq_pow_of_eCard_zero h0)
          (fun h0 => col3_eq_pow_of_eCard_zero h0)
          (fun hp => ihm (Fintype.card S) hS_lt (G.induce S) rfl hpos₁ hp)
          (fun hp => ihm (Fintype.card ↑Sᶜ) hSc_lt (G.induce Sᶜ) rfl hpos₂ hp)
          (hEsum ▸ hedge)


private lemma pathSq_eCard {n : ℕ} (hn : 4 ≤ n) (H : SimpleGraph (Fin n))
    (hH : ∀ i j, H.Adj i j ↔ i ≠ j ∧ i.val ≤ j.val + 2 ∧ j.val ≤ i.val + 2) :
    eCard H = 2 * n - 3 := by
  let f1 : Fin (n - 1) → Sym2 (Fin n) := fun i => s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)
  let f2 : Fin (n - 2) → Sym2 (Fin n) := fun i => s(⟨i.val, by omega⟩, ⟨i.val + 2, by omega⟩)
  have hf1_inj : Function.Injective f1 := by
    intro a b h
    simp only [f1, Sym2.eq_iff, Fin.ext_iff] at h
    apply Fin.ext; omega
  have hf2_inj : Function.Injective f2 := by
    intro a b h
    simp only [f2, Sym2.eq_iff, Fin.ext_iff] at h
    apply Fin.ext; omega
  have hdisj : Disjoint (Finset.univ.image f1) (Finset.univ.image f2) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [Finset.mem_image] at h1 h2
    obtain ⟨a, _, rfl⟩ := h1
    obtain ⟨b, _, heq⟩ := h2
    simp only [f1, f2, Sym2.eq_iff, Fin.ext_iff] at heq
    omega
  have hunion : Finset.univ.image f1 ∪ Finset.univ.image f2 = eSet H := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, mem_eSet_mk, hH]
      constructor
      · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
        · simp only [f1, Sym2.eq_iff, Fin.ext_iff] at ha
          refine ⟨fun heq => by rw [heq] at ha; omega, by omega, by omega⟩
        · simp only [f2, Sym2.eq_iff, Fin.ext_iff] at ha
          refine ⟨fun heq => by rw [heq] at ha; omega, by omega, by omega⟩
      · rintro ⟨hne, h1, h2⟩
        have hne' : u.val ≠ v.val := fun h => hne (Fin.ext h)
        by_cases hlt : u.val < v.val
        · by_cases hd : v.val = u.val + 1
          · refine Or.inl ⟨⟨u.val, by omega⟩, ?_⟩
            simp only [f1, Sym2.eq_iff, Fin.ext_iff]; left; exact ⟨trivial, by omega⟩
          · refine Or.inr ⟨⟨u.val, by omega⟩, ?_⟩
            simp only [f2, Sym2.eq_iff, Fin.ext_iff]; left; exact ⟨trivial, by omega⟩
        · by_cases hd : u.val = v.val + 1
          · refine Or.inl ⟨⟨v.val, by omega⟩, ?_⟩
            simp only [f1, Sym2.eq_iff, Fin.ext_iff]; right; exact ⟨trivial, by omega⟩
          · refine Or.inr ⟨⟨v.val, by omega⟩, ?_⟩
            simp only [f2, Sym2.eq_iff, Fin.ext_iff]; right; exact ⟨trivial, by omega⟩
  unfold eCard
  rw [← hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hf1_inj, Finset.card_image_of_injective _ hf2_inj,
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  omega

private lemma pathSq_unique_col3 {n : ℕ} (hn : 4 ≤ n) (H : SimpleGraph (Fin n))
    (hH : ∀ i j, H.Adj i j ↔ i ≠ j ∧ i.val ≤ j.val + 2 ∧ j.val ≤ i.val + 2)
    {x x' : Fin n → Fin 3} (hx : ∀ i j, H.Adj i j → x i ≠ x j)
    (hx' : ∀ i j, H.Adj i j → x' i ≠ x' j) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i : Fin n, x' i = σ (x i) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : H.Adj i0 i1 := (hH i0 i1).mpr ⟨by intro h; simp [i0, i1, Fin.ext_iff] at h, by simp [i0, i1], by simp [i0, i1]⟩
  obtain ⟨σ, hσ0, hσ1⟩ := fin3_exists_perm_pair (hx i0 i1 h01) (hx' i0 i1 h01)
  refine ⟨σ, ?_⟩
  suffices h : ∀ m : ℕ, ∀ (hm : m < n), x' ⟨m, hm⟩ = σ (x ⟨m, hm⟩) by
    intro i; exact h i.val i.isLt
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases hm0 : m = 0
    · subst hm0; exact hσ0.symm
    · by_cases hm1 : m = 1
      · subst hm1; exact hσ1.symm
      · let a : Fin n := ⟨m - 2, by omega⟩
        let b : Fin n := ⟨m - 1, by omega⟩
        let c : Fin n := ⟨m, hm⟩
        have hab : H.Adj a b := (hH a b).mpr ⟨fun h => by simp [a, b, Fin.ext_iff] at h; omega, by simp [a, b]; omega, by simp [a, b]; omega⟩
        have hac : H.Adj a c := (hH a c).mpr ⟨fun h => by simp [a, c, Fin.ext_iff] at h; omega, by simp [a, c]; omega, by simp [a, c]; omega⟩
        have hbc : H.Adj b c := (hH b c).mpr ⟨fun h => by simp [b, c, Fin.ext_iff] at h; omega, by simp [b, c]; omega, by simp [b, c]; omega⟩
        have ha : x' a = σ (x a) := ih (m - 2) (by omega) (by omega)
        have hb : x' b = σ (x b) := ih (m - 1) (by omega) (by omega)
        have hσab : σ (x a) ≠ σ (x b) := fun h => hx a b hab (σ.injective h)
        have hca : x' c ≠ σ (x a) := by rw [← ha]; exact (hx' a c hac).symm
        have hcb : x' c ≠ σ (x b) := by rw [← hb]; exact (hx' b c hbc).symm
        have hda : σ (x c) ≠ σ (x a) := fun h => (hx a c hac).symm (σ.injective h)
        have hdb : σ (x c) ≠ σ (x b) := fun h => (hx b c hbc).symm (σ.injective h)
        exact fin3_eq_of_ne_ne hσab hca hcb hda hdb

lemma part1_lower_bound {n : ℕ} (hn : 4 ≤ n) :
    let I := Fin n
    let C := Fin 3
    let J := {e : Sym2 I // e ∈ (⊤ : SimpleGraph I).edgeFinset}
    let legal := fun (H : SimpleGraph I) (x : I → C) =>
      ∀ i j, H.Adj i j → x i ≠ x j
    let fiber := fun (h : ℕ) (T : SimpleGraph (I ⊕ Fin h))
        (p : J → Sym2 (I ⊕ Fin h)) (H : SimpleGraph I) (x : I → C) =>
      let A := {e : Sym2 (I ⊕ Fin h) | ∃ j : J, j.val ∉ H.edgeFinset ∧ e = p j}
      ((Finset.univ : Finset ((I ⊕ Fin h) → C)).filter (fun t =>
        (∀ v w, (T.deleteEdges A).Adj v w → t v ≠ t w) ∧ ∀ i, t (Sum.inl i) = x i)).card
    ∀ (h : ℕ) (T : SimpleGraph (I ⊕ Fin h)) (p : J → Sym2 (I ⊕ Fin h)),
      Function.Injective p → (∀ j, p j ∈ T.edgeFinset) →
      (∀ v, T.degree v ≤ 4) → (∀ i : I, T.degree (Sum.inl i) ≤ 2) →
      (∀ H x, 0 < fiber h T p H x ↔ legal H x) →
      ∀ H : SimpleGraph I, (∀ i j, H.Adj i j ↔ i ≠ j ∧
        i.val ≤ j.val+2 ∧ j.val ≤ i.val+2) →
      ∀ x, legal H x → 3^(Nat.choose n 2 - n) ≤ (fiber h T p H x)^2 := by
  intro I C J legal fiber h T p hp_inj hp_mem hdeg_all hdeg_inl hfiber H hH x hx
  let A : Set (Sym2 (I ⊕ Fin h)) := {e | ∃ j : J, j.val ∉ H.edgeFinset ∧ e = p j}
  let G0 : SimpleGraph (I ⊕ Fin h) := T.deleteEdges A
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : H.Adj i0 i1 := (hH i0 i1).mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega,
    by dsimp [i0, i1]; omega, by dsimp [i0, i1]; omega⟩
  have hcol_six : col3 G0 = 6 * fiber h T p H x := by
    let Fset := (Finset.univ : Finset ((I ⊕ Fin h) → C)).filter (fun t =>
      (∀ v w, G0.Adj v w → t v ≠ t w) ∧ ∀ i, t (Sum.inl i) = x i)
    let φ : Equiv.Perm (Fin 3) × ((I ⊕ Fin h) → C) → ((I ⊕ Fin h) → C) :=
      fun q v => q.1 (q.2 v)
    have hφ_inj : Set.InjOn φ ↑((Finset.univ : Finset (Equiv.Perm (Fin 3))) ×ˢ Fset) := by
      rintro ⟨σ₁, t₁⟩ h1 ⟨σ₂, t₂⟩ h2 heq
      have h1' : t₁ ∈ Fset := (Finset.mem_product.mp (Finset.mem_coe.mp h1)).2
      have h2' : t₂ ∈ Fset := (Finset.mem_product.mp (Finset.mem_coe.mp h2)).2
      rw [Finset.mem_filter] at h1' h2'
      have h0 : σ₁ (x i0) = σ₂ (x i0) := by
        have ht := congrFun heq (Sum.inl i0)
        dsimp only [φ] at ht
        rw [h1'.2.2 i0, h2'.2.2 i0] at ht
        exact ht
      have h1'' : σ₁ (x i1) = σ₂ (x i1) := by
        have ht := congrFun heq (Sum.inl i1)
        dsimp only [φ] at ht
        rw [h1'.2.2 i1, h2'.2.2 i1] at ht
        exact ht
      have hσ : σ₁ = σ₂ := fin3_perm_eq_of_two (hx i0 i1 h01) h0 h1''
      subst hσ
      congr 1
      funext v
      exact σ₁.injective (congrFun heq v)
    have himg : ((Finset.univ : Finset (Equiv.Perm (Fin 3))) ×ˢ Fset).image φ =
        (Finset.univ : Finset ((I ⊕ Fin h) → Fin 3)).filter (fun t => IsCol3 G0 t) := by
      ext t
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_filter, Prod.exists, Fset]
      constructor
      · rintro ⟨σ, t₀, ⟨ht₀, _⟩, rfl⟩ v w hvw heq
        exact ht₀ v w hvw (σ.injective heq)
      · intro ht
        let x' : I → C := fun i => t (Sum.inl i)
        have hpos' : 0 < fiber h T p H x' := by
          apply Finset.card_pos.mpr
          exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, fun _ => rfl⟩⟩
        have hx' : legal H x' := (hfiber H x').mp hpos'
        obtain ⟨σ, hσ⟩ := pathSq_unique_col3 hn H hH hx hx'
        refine ⟨σ, fun v => σ.symm (t v), ⟨?_, ?_⟩, ?_⟩
        · intro v w hvw heq
          exact ht v w hvw (σ.symm.injective heq)
        · intro i
          have hi := hσ i
          dsimp only [x'] at hi
          dsimp only
          rw [hi, Equiv.symm_apply_apply]
        · funext v; simp [φ]
    have hcard_img := Finset.card_image_of_injOn hφ_inj
    rw [himg] at hcard_img
    have hcard_eq : col3 G0 = ((Finset.univ : Finset (Equiv.Perm (Fin 3))) ×ˢ Fset).card := by
      unfold col3
      convert hcard_img
    rw [hcard_eq, Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have hfac : Nat.factorial 3 = 6 := by decide
    rw [hfac]
  have hT_edges : eCard T ≤ n + 2 * h := by
    have hhs := SimpleGraph.sum_degrees_eq_twice_card_edges T
    rw [Fintype.sum_sum_type] at hhs
    have h1 : ∑ i : I, T.degree (Sum.inl i) ≤ 2 * n := by
      calc ∑ i : I, T.degree (Sum.inl i) ≤ ∑ _ : I, 2 := Finset.sum_le_sum (fun i _ => hdeg_inl i)
        _ = 2 * n := by simp [I, mul_comm]
    have h2 : ∑ u : Fin h, T.degree (Sum.inr u) ≤ 4 * h := by
      calc ∑ u : Fin h, T.degree (Sum.inr u) ≤ ∑ _ : Fin h, 4 := Finset.sum_le_sum (fun u _ => hdeg_all (Sum.inr u))
        _ = 4 * h := by simp [mul_comm]
    have hTeq : eCard T = T.edgeFinset.card := eCard_eq_edgeFinset_card T
    have hhs' : (∑ i : I, T.degree (Sum.inl i)) + (∑ u : Fin h, T.degree (Sum.inr u)) = 2 * eCard T := by
      rw [hTeq]; exact hhs
    omega
  let Jout : Finset J := (Finset.univ : Finset J).filter (fun j => j.val ∉ H.edgeFinset)
  let Afin : Finset (Sym2 (I ⊕ Fin h)) := Jout.image p
  have hAfin_sub : Afin ⊆ eSet T := by
    intro e he
    rw [Finset.mem_image] at he
    obtain ⟨j, _, rfl⟩ := he
    exact mem_eSet.mpr (SimpleGraph.mem_edgeFinset.mp (hp_mem j))
  have hG0_eSet : eSet G0 = eSet T \ Afin := by
    ext e
    simp only [Afin, Finset.mem_sdiff, mem_eSet, Finset.mem_image, Jout, Finset.mem_filter,
      Finset.mem_univ, true_and, G0, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, A, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hT, hnotA⟩
      exact ⟨hT, fun ⟨j, hj, heq⟩ => hnotA ⟨j, hj, heq.symm⟩⟩
    · rintro ⟨hT, hnotA⟩
      exact ⟨hT, fun ⟨j, hj, heq⟩ => hnotA ⟨j, hj, heq.symm⟩⟩
  have hG0_card : eCard G0 + Afin.card = eCard T := by
    unfold eCard
    rw [hG0_eSet, Finset.card_sdiff_add_card_eq_card hAfin_sub]
  have hAfin_card : Afin.card + (2 * n - 3) = Nat.choose n 2 := by
    rw [Finset.card_image_of_injective _ hp_inj]
    have hJcard : Fintype.card J = Nat.choose n 2 := by
      dsimp only [J]
      rw [Fintype.card_coe]
      convert SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := I)
      exact (Fintype.card_fin n).symm
    let Jin : Finset J := (Finset.univ : Finset J).filter (fun j => j.val ∈ H.edgeFinset)
    have hJsplit : Jin.card + Jout.card = Nat.choose n 2 := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset J))
        (p := fun j : J => j.val ∈ H.edgeFinset)
      rw [Finset.card_univ, hJcard] at h
      exact h
    have hJin_card : Jin.card = 2 * n - 3 := by
      have himg : Jin.image Subtype.val = eSet H := by
        ext e
        simp only [Jin, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_eSet, SimpleGraph.mem_edgeFinset]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro he
          have htop : e ∈ (⊤ : SimpleGraph I).edgeFinset := by
            induction e using Sym2.ind with
            | _ a b => exact SimpleGraph.mem_edgeFinset.mpr (H.ne_of_adj he)
          exact ⟨⟨e, htop⟩, he, rfl⟩
      rw [← Finset.card_image_of_injective Jin Subtype.val_injective, himg]
      exact pathSq_eCard hn H hH
    omega
  have hG0_edge_pos : 0 < eCard G0 := by
    let j0 : J := ⟨s(i0, i1), SimpleGraph.mem_edgeFinset.mpr (H.ne_of_adj h01)⟩
    have hpj0_T : p j0 ∈ eSet T := mem_eSet.mpr (SimpleGraph.mem_edgeFinset.mp (hp_mem j0))
    have hpj0_notA : p j0 ∉ Afin := by
      intro hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨j', hj', heq⟩ := hmem
      have hjj' := hp_inj heq
      subst hjj'
      rw [Finset.mem_filter] at hj'
      exact hj'.2 (SimpleGraph.mem_edgeFinset.mpr h01)
    unfold eCard
    rw [hG0_eSet]
    exact Finset.card_pos.mpr ⟨p j0, Finset.mem_sdiff.mpr ⟨hpj0_T, hpj0_notA⟩⟩
  have hfib_pos : 0 < fiber h T p H x := (hfiber H x).mpr hx
  have hcol_pos : 0 < col3 G0 := by rw [hcol_six]; omega
  have hVcard : Fintype.card (I ⊕ Fin h) = n + h := by simp [I]
  have hbound := col3_sq_bound (n + h) G0 hVcard hcol_pos hG0_edge_pos
  rw [hcol_six] at hbound
  have hchoose_ge : n ≤ Nat.choose n 2 := by
    have h2 : 2 * n ≤ n * (n - 1) := by
      have : n * 2 ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
      omega
    rw [Nat.choose_two_right]
    omega
  have hexp_le : (Nat.choose n 2 - n) + (eCard G0 + 3) ≤ 2 * (n + h) := by omega
  have hstep1 : 4 * 3 ^ (Nat.choose n 2 - n) * 3 ^ (eCard G0 + 3) ≤ 4 * 3 ^ (2 * (n + h)) := by
    rw [mul_assoc, ← pow_add]
    exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by omega) hexp_le)
  have hstep2 : (6 * fiber h T p H x) ^ 2 * 3 ^ (eCard G0 + 1) =
      4 * (fiber h T p H x) ^ 2 * 3 ^ (eCard G0 + 3) := by
    have hpow : 3 ^ (eCard G0 + 3) = 9 * 3 ^ (eCard G0 + 1) := by
      rw [show eCard G0 + 3 = (eCard G0 + 1) + 2 by omega, pow_add]; ring
    rw [hpow]; ring
  rw [hstep2] at hbound
  have hcomb : (4 * 3 ^ (eCard G0 + 3)) * 3 ^ (Nat.choose n 2 - n) ≤
      (4 * 3 ^ (eCard G0 + 3)) * (fiber h T p H x) ^ 2 := by
    have hl : (4 * 3 ^ (eCard G0 + 3)) * 3 ^ (Nat.choose n 2 - n) =
        4 * 3 ^ (Nat.choose n 2 - n) * 3 ^ (eCard G0 + 3) := by ring
    have hr : (4 * 3 ^ (eCard G0 + 3)) * (fiber h T p H x) ^ 2 =
        4 * (fiber h T p H x) ^ 2 * 3 ^ (eCard G0 + 3) := by ring
    rw [hl, hr]
    exact hstep1.trans hbound
  exact Nat.le_of_mul_le_mul_left hcomb (by positivity)

end Part1

section Part2

open scoped Classical

private abbrev Hid (n : ℕ) := Fin n × Fin (n - 2) × Fin 4

private abbrev JType (n : ℕ) := {e : Sym2 (Fin n) // e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset}

private lemma exists_lt_pair {n : ℕ} (j : JType n) :
    ∃ a b : Fin n, a < b ∧ j.val = s(a, b) := by
  have hj := j.property
  rw [SimpleGraph.mem_edgeFinset] at hj
  rcases j with ⟨e, _⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hne : a ≠ b := hj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨a, b, hlt, rfl⟩
    · exact ⟨b, a, hgt, Sym2.eq_swap⟩

private noncomputable def lo {n : ℕ} (j : JType n) : Fin n :=
  (exists_lt_pair j).choose

private noncomputable def hi {n : ℕ} (j : JType n) : Fin n :=
  (exists_lt_pair j).choose_spec.choose

private lemma lo_lt_hi {n : ℕ} (j : JType n) : lo j < hi j :=
  (exists_lt_pair j).choose_spec.choose_spec.1

private lemma j_val_eq {n : ℕ} (j : JType n) : j.val = s(lo j, hi j) :=
  (exists_lt_pair j).choose_spec.choose_spec.2

private def port {n : ℕ} (a b : Fin n) (hab : a ≠ b) : Fin (n - 1) :=
  if h : b.val < a.val then ⟨b.val, by omega⟩ else ⟨b.val - 1, by omega⟩

private lemma port_inj {n : ℕ} {a b₁ b₂ : Fin n} (h₁ : a ≠ b₁) (h₂ : a ≠ b₂)
    (heq : port a b₁ h₁ = port a b₂ h₂) : b₁ = b₂ := by
  have hval := congrArg Fin.val heq
  unfold port at hval
  have h1ne : a.val ≠ b₁.val := fun h => h₁ (Fin.ext h)
  have h2ne : a.val ≠ b₂.val := fun h => h₂ (Fin.ext h)
  split_ifs at hval <;> (dsimp only at hval; apply Fin.ext; omega)

private def slot {n : ℕ} (hn : 4 ≤ n) (i : Fin n) (idx : Fin (n - 1)) : Hid n :=
  if h : idx.val < n - 2 then (i, ⟨idx.val, h⟩, 2) else (i, ⟨n - 3, by omega⟩, 3)

private lemma slot_inj {n : ℕ} (hn : 4 ≤ n) {i₁ i₂ : Fin n} {idx₁ idx₂ : Fin (n - 1)}
    (h : slot hn i₁ idx₁ = slot hn i₂ idx₂) : i₁ = i₂ ∧ idx₁ = idx₂ := by
  unfold slot at h
  split_ifs at h with h1 h2 h2
  · have hi : i₁ = i₂ := congrArg Prod.fst h
    have hk : idx₁.val = idx₂.val := congrArg (fun x : Hid n => x.2.1.val) h
    exact ⟨hi, Fin.ext hk⟩
  · have hr : (2 : Fin 4) = 3 := congrArg (fun x : Hid n => x.2.2) h
    exact False.elim ((by decide : (2 : Fin 4) ≠ 3) hr)
  · have hr : (3 : Fin 4) = 2 := congrArg (fun x : Hid n => x.2.2) h
    exact False.elim ((by decide : (3 : Fin 4) ≠ 2) hr)
  · have hi : i₁ = i₂ := congrArg Prod.fst h
    exact ⟨hi, Fin.ext (by omega)⟩

private noncomputable def uRaw {n : ℕ} (hn : 4 ≤ n) : JType n × Fin 2 → Hid n
  | (j, b) =>
    if b = 0 then slot hn (lo j) (port (lo j) (hi j) (ne_of_lt (lo_lt_hi j)))
    else slot hn (hi j) (port (hi j) (lo j) (ne_of_gt (lo_lt_hi j)))

private lemma port_inj_eq {n : ℕ} {a₁ a₂ b₁ b₂ : Fin n} (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂)
    (ha : a₁ = a₂) (heq : port a₁ b₁ h₁ = port a₂ b₂ h₂) : b₁ = b₂ := by
  subst ha
  exact port_inj h₁ h₂ heq

private lemma uRaw_inj {n : ℕ} (hn : 4 ≤ n) : Function.Injective (uRaw hn) := by
  rintro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ h
  simp only [uRaw] at h
  split_ifs at h with hb1 hb2 hb2
  · obtain ⟨hlo, hport⟩ := slot_inj hn h
    have hhi : hi j₁ = hi j₂ := port_inj_eq _ _ hlo hport
    have hj : j₁ = j₂ := Subtype.ext (by rw [j_val_eq j₁, j_val_eq j₂, hlo, hhi])
    rw [hj, hb1, hb2]
  · obtain ⟨h1, hport⟩ := slot_inj hn h
    have h2 : hi j₁ = lo j₂ := port_inj_eq _ _ h1 hport
    have hlt1 := lo_lt_hi j₁
    have hlt2 := lo_lt_hi j₂
    rw [h1, h2] at hlt1
    exact False.elim (lt_asymm hlt1 hlt2)
  · obtain ⟨h1, hport⟩ := slot_inj hn h
    have h2 : lo j₁ = hi j₂ := port_inj_eq _ _ h1 hport
    have hlt1 := lo_lt_hi j₁
    have hlt2 := lo_lt_hi j₂
    rw [h1, h2] at hlt1
    exact False.elim (lt_asymm hlt1 hlt2)
  · obtain ⟨hhi, hport⟩ := slot_inj hn h
    have hlo : lo j₁ = lo j₂ := port_inj_eq _ _ hhi hport
    have hj : j₁ = j₂ := Subtype.ext (by rw [j_val_eq j₁, j_val_eq j₂, hlo, hhi])
    have hb : b₁ = b₂ := by fin_cases b₁ <;> fin_cases b₂ <;> simp_all
    rw [hj, hb]

private def inV {n : ℕ} (hn : 4 ≤ n) (i : Fin n) (k : Fin (n - 2)) : Fin n ⊕ Hid n :=
  if hk : k.val = 0 then Sum.inl i else Sum.inr (i, ⟨k.val - 1, by omega⟩, 3)

private def chainStep {n : ℕ} (hn : 4 ≤ n) (a b : Fin n ⊕ Hid n) : Prop :=
  ∃ (i : Fin n) (k : Fin (n - 2)),
    (a = inV hn i k ∧ (b = Sum.inr (i, k, 0) ∨ b = Sum.inr (i, k, 1))) ∨
    (a = Sum.inr (i, k, 0) ∧ b = Sum.inr (i, k, 1)) ∨
    ((a = Sum.inr (i, k, 0) ∨ a = Sum.inr (i, k, 1)) ∧
      (b = Sum.inr (i, k, 2) ∨ b = Sum.inr (i, k, 3)))

private lemma chainStep_irrefl {n : ℕ} (hn : 4 ≤ n) (a : Fin n ⊕ Hid n) :
    ¬ chainStep hn a a := by
  rintro ⟨i, k, h1 | h2 | h3⟩
  · rcases h1 with ⟨ha, hb | hb⟩
    · rw [ha] at hb; simp only [inV] at hb; split_ifs at hb; simp_all
    · rw [ha] at hb; simp only [inV] at hb; split_ifs at hb; simp_all
  · rcases h2 with ⟨ha, hb⟩; rw [ha] at hb; simp_all
  · rcases h3 with ⟨ha | ha, hb | hb⟩ <;> (rw [ha] at hb; simp_all)

private def TChain {n : ℕ} (hn : 4 ≤ n) : SimpleGraph (Fin n ⊕ Hid n) where
  Adj a b := chainStep hn a b ∨ chainStep hn b a
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => h.elim (chainStep_irrefl hn a) (chainStep_irrefl hn a)⟩

private noncomputable def TSwitch {n : ℕ} (hn : 4 ≤ n) : SimpleGraph (Fin n ⊕ Hid n) where
  Adj a b := ∃ j : JType n,
    (a = Sum.inr (uRaw hn (j, 0)) ∧ b = Sum.inr (uRaw hn (j, 1))) ∨
    (a = Sum.inr (uRaw hn (j, 1)) ∧ b = Sum.inr (uRaw hn (j, 0)))
  symm := ⟨fun _ _ h => by rcases h with ⟨j, h | h⟩; exact ⟨j, Or.inr ⟨h.2, h.1⟩⟩; exact ⟨j, Or.inl ⟨h.2, h.1⟩⟩⟩
  loopless := ⟨fun a h => by
    rcases h with ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · rw [h1] at h2
      have := uRaw_inj hn (Sum.inr.inj h2)
      simp at this
    · rw [h1] at h2
      have := uRaw_inj hn (Sum.inr.inj h2)
      simp at this⟩

private noncomputable def TRaw {n : ℕ} (hn : 4 ≤ n) : SimpleGraph (Fin n ⊕ Hid n) :=
  TChain hn ⊔ TSwitch hn

private lemma slot_r_mem {n : ℕ} (hn : 4 ≤ n) (i : Fin n) (idx : Fin (n - 1)) :
    (slot hn i idx).2.2 = 2 ∨ ((slot hn i idx).2.2 = 3 ∧ (slot hn i idx).2.1.val = n - 3) := by
  simp only [slot]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl, rfl⟩

private lemma uRaw_r_mem {n : ℕ} (hn : 4 ≤ n) (jb : JType n × Fin 2) :
    (uRaw hn jb).2.2 = 2 ∨ ((uRaw hn jb).2.2 = 3 ∧ (uRaw hn jb).2.1.val = n - 3) := by
  rcases jb with ⟨j, b⟩
  simp only [uRaw]
  split_ifs
  · exact slot_r_mem hn _ _
  · exact slot_r_mem hn _ _

private lemma TChain_degree_inl {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    (TChain hn).degree (Sum.inl i) ≤ 2 := by
  have hsub : (TChain hn).neighborFinset (Sum.inl i) ⊆
      {Sum.inr (i, ⟨0, by omega⟩, 0), Sum.inr (i, ⟨0, by omega⟩, 1)} := by
    intro b hb
    rw [SimpleGraph.mem_neighborFinset] at hb
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hb with ⟨i', k', h1 | h2 | h3⟩ | ⟨i', k', h1 | h2 | h3⟩
    · rcases h1 with ⟨ha, hb⟩
      simp only [inV] at ha
      split_ifs at ha with hk
      cases ha
      have hk0 : k' = ⟨0, by omega⟩ := Fin.ext hk
      rw [hk0] at hb; exact hb
    · cases h2.1
    · rcases h3.1 with h | h <;> cases h
    · rcases h1.2 with h | h <;> cases h
    · cases h2.2
    · rcases h3.2 with h | h <;> cases h
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma TSwitch_degree_inl {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    (TSwitch hn).degree (Sum.inl i) = 0 := by
  rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro b hb
  rw [SimpleGraph.mem_neighborFinset] at hb
  rcases hb with ⟨j, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> cases h1

private lemma TSwitch_degree_le_one {n : ℕ} (hn : 4 ≤ n) (v : Fin n ⊕ Hid n) :
    (TSwitch hn).degree v ≤ 1 := by
  rw [SimpleGraph.degree, Finset.card_le_one]
  intro x hx y hy
  rw [SimpleGraph.mem_neighborFinset] at hx hy
  rcases hx with ⟨j₁, ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩⟩ <;>
  rcases hy with ⟨j₂, ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩⟩
  · have h := uRaw_inj hn (Sum.inr.inj (hx1.symm.trans hy1))
    cases h; rw [hx2, hy2]
  · have h := uRaw_inj hn (Sum.inr.inj (hx1.symm.trans hy1))
    simp at h
  · have h := uRaw_inj hn (Sum.inr.inj (hx1.symm.trans hy1))
    simp at h
  · have h := uRaw_inj hn (Sum.inr.inj (hx1.symm.trans hy1))
    cases h; rw [hx2, hy2]

private lemma TSwitch_degree_zero_of_not_leaf {n : ℕ} (hn : 4 ≤ n) (i : Fin n) (k : Fin (n - 2))
    (r : Fin 4) (hnot : r ≠ 2 ∧ ¬ (r = 3 ∧ k.val = n - 3)) :
    (TSwitch hn).degree (Sum.inr (i, k, r)) = 0 := by
  rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro b hb
  rw [SimpleGraph.mem_neighborFinset] at hb
  rcases hb with ⟨j, ⟨h1, _⟩ | ⟨h1, _⟩⟩
  · have heq := Sum.inr.inj h1
    have hr := uRaw_r_mem hn (j, 0)
    rw [← heq] at hr
    rcases hr with h2 | h3
    · exact hnot.1 h2
    · exact hnot.2 h3
  · have heq := Sum.inr.inj h1
    have hr := uRaw_r_mem hn (j, 1)
    rw [← heq] at hr
    rcases hr with h2 | h3
    · exact hnot.1 h2
    · exact hnot.2 h3

private lemma card_le_four_finset {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α).card ≤ 4 := by
  calc ({a, b, c, d} : Finset α).card
      ≤ ({b, c, d} : Finset α).card + 1 := Finset.card_insert_le _ _
    _ ≤ ({c, d} : Finset α).card + 1 + 1 := by linarith [Finset.card_insert_le b {c, d}]
    _ ≤ 2 + 1 + 1 := by linarith [Finset.card_le_two (a := c) (b := d)]
    _ = 4 := rfl

private lemma TChain_degree_inr {n : ℕ} (hn : 4 ≤ n) (i : Fin n) (k : Fin (n - 2)) (r : Fin 4) :
    ((r = 0 ∨ r = 1) → (TChain hn).degree (Sum.inr (i, k, r)) ≤ 4) ∧
    (r = 2 → (TChain hn).degree (Sum.inr (i, k, r)) ≤ 2) ∧
    (r = 3 → k.val + 1 < n - 2 → (TChain hn).degree (Sum.inr (i, k, r)) ≤ 4) ∧
    (r = 3 → ¬ (k.val + 1 < n - 2) → (TChain hn).degree (Sum.inr (i, k, r)) ≤ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (rfl | rfl)
    · have hsub : (TChain hn).neighborFinset (Sum.inr (i, k, 0)) ⊆
          {inV hn i k, Sum.inr (i, k, 1), Sum.inr (i, k, 2), Sum.inr (i, k, 3)} := by
        intro b hb
        rw [SimpleGraph.mem_neighborFinset] at hb
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hb with ⟨i', k', h1 | h2 | h3⟩ | ⟨i', k', h1 | h2 | h3⟩
        · simp only [inV] at h1; split_ifs at h1 <;> simp_all
        · cases h2.1; exact Or.inr (Or.inl h2.2)
        · rcases h3.1 with h | h
          · cases h; rcases h3.2 with h' | h'
            · exact Or.inr (Or.inr (Or.inl h'))
            · exact Or.inr (Or.inr (Or.inr h'))
          · cases h
        · rcases h1.2 with h | h
          · cases h; exact Or.inl h1.1
          · cases h
        · cases h2.2
        · rcases h3.2 with h | h <;> cases h
      exact (Finset.card_le_card hsub).trans (card_le_four_finset _ _ _ _)
    · have hsub : (TChain hn).neighborFinset (Sum.inr (i, k, 1)) ⊆
          {inV hn i k, Sum.inr (i, k, 0), Sum.inr (i, k, 2), Sum.inr (i, k, 3)} := by
        intro b hb
        rw [SimpleGraph.mem_neighborFinset] at hb
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hb with ⟨i', k', h1 | h2 | h3⟩ | ⟨i', k', h1 | h2 | h3⟩
        · simp only [inV] at h1; split_ifs at h1 <;> simp_all
        · cases h2.1
        · rcases h3.1 with h | h
          · cases h
          · cases h; rcases h3.2 with h' | h'
            · exact Or.inr (Or.inr (Or.inl h'))
            · exact Or.inr (Or.inr (Or.inr h'))
        · rcases h1.2 with h | h
          · cases h
          · cases h; exact Or.inl h1.1
        · cases h2.2; exact Or.inr (Or.inl h2.1)
        · rcases h3.2 with h | h <;> cases h
      exact (Finset.card_le_card hsub).trans (card_le_four_finset _ _ _ _)
  · rintro rfl
    have hsub : (TChain hn).neighborFinset (Sum.inr (i, k, 2)) ⊆
        {Sum.inr (i, k, 0), Sum.inr (i, k, 1)} := by
      intro b hb
      rw [SimpleGraph.mem_neighborFinset] at hb
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hb with ⟨i', k', h1 | h2 | h3⟩ | ⟨i', k', h1 | h2 | h3⟩
      · simp only [inV] at h1; split_ifs at h1 <;> simp_all
      · cases h2.1
      · rcases h3.1 with h | h <;> cases h
      · rcases h1.2 with h | h <;> cases h
      · cases h2.2
      · rcases h3.2 with h | h
        · cases h; exact h3.1
        · cases h
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rintro rfl hklt
    let k1 : Fin (n - 2) := ⟨k.val + 1, hklt⟩
    have hsub : (TChain hn).neighborFinset (Sum.inr (i, k, 3)) ⊆
        {Sum.inr (i, k, 0), Sum.inr (i, k, 1), Sum.inr (i, k1, 0), Sum.inr (i, k1, 1)} := by
      intro b hb
      rw [SimpleGraph.mem_neighborFinset] at hb
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hb with ⟨i', k', h1 | h2 | h3⟩ | ⟨i', k', h1 | h2 | h3⟩
      · rcases h1 with ⟨ha, hb⟩
        simp only [inV] at ha
        split_ifs at ha with hk'
        have ha' := Sum.inr.inj ha
        have hi' : i = i' := congrArg Prod.fst ha'
        have hk'v : k.val = k'.val - 1 := congrArg (fun x : Hid n => x.2.1.val) ha'
        have hk'eq : k' = k1 := by apply Fin.ext; dsimp [k1]; omega
        rw [← hi', hk'eq] at hb
        rcases hb with hb | hb
        · exact Or.inr (Or.inr (Or.inl hb))
        · exact Or.inr (Or.inr (Or.inr hb))
      · cases h2.1
      · rcases h3.1 with h | h <;> cases h
      · rcases h1.2 with h | h <;> cases h
      · cases h2.2
      · rcases h3.2 with h | h
        · cases h
        · cases h
          rcases h3.1 with h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inl h')
    exact (Finset.card_le_card hsub).trans (card_le_four_finset _ _ _ _)
  · rintro rfl hknlt
    have hsub : (TChain hn).neighborFinset (Sum.inr (i, k, 3)) ⊆
        {Sum.inr (i, k, 0), Sum.inr (i, k, 1)} := by
      intro b hb
      rw [SimpleGraph.mem_neighborFinset] at hb
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hb with ⟨i', k', h1 | h2 | h3⟩ | ⟨i', k', h1 | h2 | h3⟩
      · rcases h1 with ⟨ha, _⟩
        simp only [inV] at ha
        split_ifs at ha with hk'
        have ha' := Sum.inr.inj ha
        have hk'v : k.val = k'.val - 1 := congrArg (fun x : Hid n => x.2.1.val) ha'
        omega
      · cases h2.1
      · rcases h3.1 with h | h <;> cases h
      · rcases h1.2 with h | h <;> cases h
      · cases h2.2
      · rcases h3.2 with h | h
        · cases h
        · cases h; exact h3.1
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma TRaw_degree_le_sum {n : ℕ} (hn : 4 ≤ n) (v : Fin n ⊕ Hid n) :
    (TRaw hn).degree v ≤ (TChain hn).degree v + (TSwitch hn).degree v := by
  have hsub : (TRaw hn).neighborFinset v ⊆
      (TChain hn).neighborFinset v ∪ (TSwitch hn).neighborFinset v := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    rw [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
    exact hw
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma TRaw_degree_inl {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    (TRaw hn).degree (Sum.inl i) ≤ 2 := by
  have h1 := TRaw_degree_le_sum hn (Sum.inl i)
  have h2 := TChain_degree_inl hn i
  have h3 := TSwitch_degree_inl hn i
  omega

private lemma TRaw_degree_all {n : ℕ} (hn : 4 ≤ n) (v : Fin n ⊕ Hid n) :
    (TRaw hn).degree v ≤ 4 := by
  rcases v with i | ⟨i, k, r⟩
  · exact (TRaw_degree_inl hn i).trans (by omega)
  · have hsum := TRaw_degree_le_sum hn (Sum.inr (i, k, r))
    have hch := TChain_degree_inr hn i k r
    have hrc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by fin_cases r <;> simp
    rcases hrc with rfl | rfl | rfl | rfl
    · have h1 := hch.1 (Or.inl rfl)
      have h2 := TSwitch_degree_zero_of_not_leaf hn i k 0 ⟨by decide, by intro h; exact (by decide : (0 : Fin 4) ≠ 3) h.1⟩
      omega
    · have h1 := hch.1 (Or.inr rfl)
      have h2 := TSwitch_degree_zero_of_not_leaf hn i k 1 ⟨by decide, by intro h; exact (by decide : (1 : Fin 4) ≠ 3) h.1⟩
      omega
    · have h1 := hch.2.1 rfl
      have h2 := TSwitch_degree_le_one hn (Sum.inr (i, k, 2))
      omega
    · by_cases hk : k.val + 1 < n - 2
      · have h1 := hch.2.2.1 rfl hk
        have h2 := TSwitch_degree_zero_of_not_leaf hn i k 3 ⟨by decide, by intro h; omega⟩
        omega
      · have h1 := hch.2.2.2 rfl hk
        have h2 := TSwitch_degree_le_one hn (Sum.inr (i, k, 3))
        omega

private lemma fin3_add1_ne (c : Fin 3) : c + 1 ≠ c := by fin_cases c <;> decide
private lemma fin3_add2_ne (c : Fin 3) : c + 2 ≠ c := by fin_cases c <;> decide
private lemma fin3_add1_ne_add2 (c : Fin 3) : c + 1 ≠ c + 2 := by fin_cases c <;> decide
private lemma fin3_cases_ne {c d : Fin 3} (h : d ≠ c) : d = c + 1 ∨ d = c + 2 := by
  fin_cases c <;> fin_cases d <;> simp_all
private lemma fin3_third_eq {c a b d : Fin 3} (ha : a ≠ c) (hb : b ≠ c) (hab : a ≠ b)
    (hda : d ≠ a) (hdb : d ≠ b) : d = c := by
  fin_cases c <;> fin_cases a <;> fin_cases b <;> fin_cases d <;> simp_all

private lemma chain_col_forced {n : ℕ} (hn : 4 ≤ n) (x : Fin n → Fin 3)
    (t : Fin n ⊕ Hid n → Fin 3) (htx : ∀ i, t (Sum.inl i) = x i)
    (htc : ∀ u v, (TChain hn).Adj u v → t u ≠ t v) :
    ∀ (i : Fin n) (k : Fin (n - 2)),
      t (Sum.inr (i, k, 0)) ≠ x i ∧
      t (Sum.inr (i, k, 1)) ≠ x i ∧
      t (Sum.inr (i, k, 0)) ≠ t (Sum.inr (i, k, 1)) ∧
      t (Sum.inr (i, k, 2)) = x i ∧
      t (Sum.inr (i, k, 3)) = x i := by
  intro i
  suffices h : ∀ m : ℕ, ∀ (hm : m < n - 2),
      t (Sum.inr (i, ⟨m, hm⟩, 0)) ≠ x i ∧
      t (Sum.inr (i, ⟨m, hm⟩, 1)) ≠ x i ∧
      t (Sum.inr (i, ⟨m, hm⟩, 0)) ≠ t (Sum.inr (i, ⟨m, hm⟩, 1)) ∧
      t (Sum.inr (i, ⟨m, hm⟩, 2)) = x i ∧
      t (Sum.inr (i, ⟨m, hm⟩, 3)) = x i by
    intro k; exact h k.val k.isLt
  intro m
  induction m with
  | zero =>
    intro hm
    let k0 : Fin (n - 2) := ⟨0, hm⟩
    have hin : inV hn i k0 = Sum.inl i := by simp [inV, k0]
    have h0 : t (Sum.inr (i, k0, 0)) ≠ x i := by
      rw [← htx i, ← hin]
      exact (htc _ _ (Or.inl ⟨i, k0, Or.inl ⟨rfl, Or.inl rfl⟩⟩)).symm
    have h1 : t (Sum.inr (i, k0, 1)) ≠ x i := by
      rw [← htx i, ← hin]
      exact (htc _ _ (Or.inl ⟨i, k0, Or.inl ⟨rfl, Or.inr rfl⟩⟩)).symm
    have h01 : t (Sum.inr (i, k0, 0)) ≠ t (Sum.inr (i, k0, 1)) :=
      htc _ _ (Or.inl ⟨i, k0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
    have h2 : t (Sum.inr (i, k0, 2)) = x i := by
      have h20 : t (Sum.inr (i, k0, 2)) ≠ t (Sum.inr (i, k0, 0)) :=
        (htc _ _ (Or.inl ⟨i, k0, Or.inr (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)⟩)).symm
      have h21 : t (Sum.inr (i, k0, 2)) ≠ t (Sum.inr (i, k0, 1)) :=
        (htc _ _ (Or.inl ⟨i, k0, Or.inr (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)⟩)).symm
      exact fin3_third_eq h0 h1 h01 h20 h21
    have h3 : t (Sum.inr (i, k0, 3)) = x i := by
      have h30 : t (Sum.inr (i, k0, 3)) ≠ t (Sum.inr (i, k0, 0)) :=
        (htc _ _ (Or.inl ⟨i, k0, Or.inr (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)⟩)).symm
      have h31 : t (Sum.inr (i, k0, 3)) ≠ t (Sum.inr (i, k0, 1)) :=
        (htc _ _ (Or.inl ⟨i, k0, Or.inr (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩)⟩)).symm
      exact fin3_third_eq h0 h1 h01 h30 h31
    exact ⟨h0, h1, h01, h2, h3⟩
  | succ m ih =>
    intro hm
    have hm' : m < n - 2 := by omega
    have hprev := (ih hm').2.2.2.2
    let km : Fin (n - 2) := ⟨m + 1, hm⟩
    have hin : inV hn i km = Sum.inr (i, ⟨m, hm'⟩, 3) := by
      simp [inV, km]
    have h0 : t (Sum.inr (i, km, 0)) ≠ x i := by
      rw [← hprev, ← hin]
      exact (htc _ _ (Or.inl ⟨i, km, Or.inl ⟨rfl, Or.inl rfl⟩⟩)).symm
    have h1 : t (Sum.inr (i, km, 1)) ≠ x i := by
      rw [← hprev, ← hin]
      exact (htc _ _ (Or.inl ⟨i, km, Or.inl ⟨rfl, Or.inr rfl⟩⟩)).symm
    have h01 : t (Sum.inr (i, km, 0)) ≠ t (Sum.inr (i, km, 1)) :=
      htc _ _ (Or.inl ⟨i, km, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
    have h2 : t (Sum.inr (i, km, 2)) = x i := by
      have h20 : t (Sum.inr (i, km, 2)) ≠ t (Sum.inr (i, km, 0)) :=
        (htc _ _ (Or.inl ⟨i, km, Or.inr (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)⟩)).symm
      have h21 : t (Sum.inr (i, km, 2)) ≠ t (Sum.inr (i, km, 1)) :=
        (htc _ _ (Or.inl ⟨i, km, Or.inr (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)⟩)).symm
      exact fin3_third_eq h0 h1 h01 h20 h21
    have h3 : t (Sum.inr (i, km, 3)) = x i := by
      have h30 : t (Sum.inr (i, km, 3)) ≠ t (Sum.inr (i, km, 0)) :=
        (htc _ _ (Or.inl ⟨i, km, Or.inr (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)⟩)).symm
      have h31 : t (Sum.inr (i, km, 3)) ≠ t (Sum.inr (i, km, 1)) :=
        (htc _ _ (Or.inl ⟨i, km, Or.inr (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩)⟩)).symm
      exact fin3_third_eq h0 h1 h01 h30 h31
    exact ⟨h0, h1, h01, h2, h3⟩

private lemma slot_col_forced {n : ℕ} (hn : 4 ≤ n) (x : Fin n → Fin 3)
    (t : Fin n ⊕ Hid n → Fin 3) (htx : ∀ i, t (Sum.inl i) = x i)
    (htc : ∀ u v, (TChain hn).Adj u v → t u ≠ t v) (i : Fin n) (idx : Fin (n - 1)) :
    t (Sum.inr (slot hn i idx)) = x i := by
  simp only [slot]
  split_ifs with h
  · exact (chain_col_forced hn x t htx htc i ⟨idx.val, h⟩).2.2.2.1
  · exact (chain_col_forced hn x t htx htc i ⟨n - 3, by omega⟩).2.2.2.2

private lemma TRaw_fiber_eq {n : ℕ} (hn : 4 ≤ n) (H : SimpleGraph (Fin n)) (x : Fin n → Fin 3) :
    let pRaw : JType n → Sym2 (Fin n ⊕ Hid n) :=
      fun j => s(Sum.inr (uRaw hn (j, 0)), Sum.inr (uRaw hn (j, 1)))
    let A := {e : Sym2 (Fin n ⊕ Hid n) | ∃ j : JType n, j.val ∉ H.edgeFinset ∧ e = pRaw j}
    ((Finset.univ : Finset ((Fin n ⊕ Hid n) → Fin 3)).filter (fun t =>
      (∀ v w, ((TRaw hn).deleteEdges A).Adj v w → t v ≠ t w) ∧ ∀ i, t (Sum.inl i) = x i)).card =
    if (∀ i j, H.Adj i j → x i ≠ x j) then 2 ^ (n * (n - 2)) else 0 := by
  intro pRaw A
  have hpRaw_not_chain : ∀ j : JType n, ∀ v w, (TChain hn).Adj v w → s(v, w) ≠ pRaw j := by
    intro j v w hvw heq
    have hdisj : ∀ a b, chainStep hn a b → s(a, b) ≠ pRaw j := by
      intro a b hab heq'
      have hmem : ∀ z, z ∈ pRaw j → ∃ h : Hid n, z = Sum.inr h ∧ (h.2.2 = 2 ∨ h.2.2 = 3) := by
        intro z hz
        simp only [pRaw, Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · refine ⟨uRaw hn (j, 0), rfl, ?_⟩
          rcases uRaw_r_mem hn (j, 0) with h | h
          · exact Or.inl h
          · exact Or.inr h.1
        · refine ⟨uRaw hn (j, 1), rfl, ?_⟩
          rcases uRaw_r_mem hn (j, 1) with h | h
          · exact Or.inl h
          · exact Or.inr h.1
      have ha_mem : a ∈ pRaw j := heq' ▸ (by simp)
      have hb_mem : b ∈ pRaw j := heq' ▸ (by simp)
      rcases hab with ⟨i, k, ⟨_, hb | hb⟩ | ⟨ha, _⟩ | ⟨ha | ha, _⟩⟩
      · obtain ⟨h, heq1, hr⟩ := hmem b hb_mem
        rw [hb] at heq1; cases heq1; rcases hr with hr | hr <;> simp at hr
      · obtain ⟨h, heq1, hr⟩ := hmem b hb_mem
        rw [hb] at heq1; cases heq1; rcases hr with hr | hr <;> simp at hr
      · obtain ⟨h, heq1, hr⟩ := hmem a ha_mem
        rw [ha] at heq1; cases heq1; rcases hr with hr | hr <;> simp at hr
      · obtain ⟨h, heq1, hr⟩ := hmem a ha_mem
        rw [ha] at heq1; cases heq1; rcases hr with hr | hr <;> simp at hr
      · obtain ⟨h, heq1, hr⟩ := hmem a ha_mem
        rw [ha] at heq1; cases heq1; rcases hr with hr | hr <;> simp at hr
    rcases hvw with h | h
    · exact hdisj v w h heq
    · rw [Sym2.eq_swap] at heq; exact hdisj w v h heq
  have hpRaw_inj : Function.Injective pRaw := by
    intro j₁ j₂ h
    simp only [pRaw, Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · have := uRaw_inj hn (Sum.inr.inj h1); cases this; rfl
    · have := uRaw_inj hn (Sum.inr.inj h1); simp at this
  have hchain_sub : ∀ v w, (TChain hn).Adj v w → ((TRaw hn).deleteEdges A).Adj v w := by
    intro v w hvw
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨Or.inl hvw, ?_⟩
    rintro ⟨j, _, heq⟩
    exact hpRaw_not_chain j v w hvw heq
  have hswitch_mem : ∀ j : JType n, j.val ∈ H.edgeFinset →
      ((TRaw hn).deleteEdges A).Adj (Sum.inr (uRaw hn (j, 0))) (Sum.inr (uRaw hn (j, 1))) := by
    intro j hj
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨Or.inr ⟨j, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
    rintro ⟨j', hj', heq⟩
    have := hpRaw_inj heq
    subst this
    exact hj' hj
  split_ifs with hlegal
  · let mkCol : (Fin n × Fin (n - 2) → Bool) → (Fin n ⊕ Hid n → Fin 3) := fun f v =>
      match v with
      | Sum.inl i => x i
      | Sum.inr (i, k, r) =>
        if r = 0 then x i + (if f (i, k) then 1 else 2)
        else if r = 1 then x i + (if f (i, k) then 2 else 1)
        else x i
    have hmk_inj : Function.Injective mkCol := by
      intro f₁ f₂ h
      ext ⟨i, k⟩
      have h0 := congrFun h (Sum.inr (i, k, 0))
      simp only [mkCol, ↓reduceIte] at h0
      cases hb1 : f₁ (i, k) <;> cases hb2 : f₂ (i, k) <;> simp_all [(fin3_add1_ne_add2 _).symm]
    have himg : (Finset.univ : Finset (Fin n × Fin (n - 2) → Bool)).image mkCol =
        (Finset.univ : Finset ((Fin n ⊕ Hid n) → Fin 3)).filter (fun t =>
          (∀ v w, ((TRaw hn).deleteEdges A).Adj v w → t v ≠ t w) ∧ ∀ i, t (Sum.inl i) = x i) := by
      ext t
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨f, rfl⟩
        refine ⟨?_, fun i => rfl⟩
        intro v w hvw
        rw [SimpleGraph.deleteEdges_adj] at hvw
        rcases hvw with ⟨hch | hsw, hnotA⟩
        · have hstep : ∀ a b, chainStep hn a b → mkCol f a ≠ mkCol f b := by
            intro a b hab
            have hin_eq : ∀ i k, mkCol f (inV hn i k) = x i := by
              intro i k; simp only [inV]; split_ifs <;> simp [mkCol]
            rcases hab with ⟨i, k, ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩⟩
            · rw [hin_eq]; simp only [mkCol, ↓reduceIte]
              cases f (i, k)
              · exact (fin3_add2_ne (x i)).symm
              · exact (fin3_add1_ne (x i)).symm
            · rw [hin_eq]; simp only [mkCol, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide]
              cases f (i, k)
              · exact (fin3_add1_ne (x i)).symm
              · exact (fin3_add2_ne (x i)).symm
            · simp only [mkCol, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide]
              cases f (i, k)
              · exact (fin3_add1_ne_add2 (x i)).symm
              · exact fin3_add1_ne_add2 (x i)
            · simp only [mkCol, ↓reduceIte, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide]
              cases f (i, k)
              · exact fin3_add2_ne (x i)
              · exact fin3_add1_ne (x i)
            · simp only [mkCol, ↓reduceIte, show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide]
              cases f (i, k)
              · exact fin3_add2_ne (x i)
              · exact fin3_add1_ne (x i)
            · simp only [mkCol, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide]
              cases f (i, k)
              · exact fin3_add1_ne (x i)
              · exact fin3_add2_ne (x i)
            · simp only [mkCol, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide]
              cases f (i, k)
              · exact fin3_add1_ne (x i)
              · exact fin3_add2_ne (x i)
          rcases hch with h | h
          · exact hstep v w h
          · exact (hstep w v h).symm
        · have hslot_eq : ∀ i idx, mkCol f (Sum.inr (slot hn i idx)) = x i := by
            intro i idx; simp only [slot]; split_ifs <;> simp [mkCol]
          rcases hsw with ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · have hjH : j.val ∈ H.edgeFinset := by
              by_contra hnot
              exact hnotA ⟨j, hnot, rfl⟩
            rw [j_val_eq j, SimpleGraph.mem_edgeFinset] at hjH
            simp only [uRaw, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, hslot_eq]
            exact hlegal (lo j) (hi j) hjH
          · have hjH : j.val ∈ H.edgeFinset := by
              by_contra hnot
              exact hnotA ⟨j, hnot, Sym2.eq_swap⟩
            rw [j_val_eq j, SimpleGraph.mem_edgeFinset] at hjH
            simp only [uRaw, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, hslot_eq]
            exact (hlegal (lo j) (hi j) hjH).symm
      · rintro ⟨ht, htx⟩
        have htc : ∀ u v, (TChain hn).Adj u v → t u ≠ t v := fun u v huv => ht u v (hchain_sub u v huv)
        refine ⟨fun p => decide (t (Sum.inr (p.1, p.2, 0)) = x p.1 + 1), ?_⟩
        funext v
        rcases v with i | ⟨i, k, r⟩
        · exact (htx i).symm
        · have hcf := chain_col_forced hn x t htx htc i k
          have hrc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by fin_cases r <;> simp
          rcases hrc with rfl | rfl | rfl | rfl
          · simp only [mkCol]
            rcases fin3_cases_ne hcf.1 with h1 | h2
            · simp [h1]
            · simp [h2, (fin3_add1_ne_add2 (x i)).symm]
          · simp only [mkCol, show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte]
            rcases fin3_cases_ne hcf.1 with h1 | h2
            · simp only [h1, decide_true, ↓reduceIte]
              rcases fin3_cases_ne hcf.2.1 with h1' | h2'
              · exact False.elim (hcf.2.2.1 (h1.trans h1'.symm))
              · exact h2'.symm
            · have hne : t (Sum.inr (i, k, 0)) ≠ x i + 1 := by
                rw [h2]; exact (fin3_add1_ne_add2 (x i)).symm
              simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
              rcases fin3_cases_ne hcf.2.1 with h1' | h2'
              · exact h1'.symm
              · exact False.elim (hcf.2.2.1 (h2.trans h2'.symm))
          · exact hcf.2.2.2.1.symm
          · exact hcf.2.2.2.2.symm
    rw [← himg, Finset.card_image_of_injective _ hmk_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro t ht
    rw [Finset.mem_filter] at ht
    obtain ⟨_, hcol, htx⟩ := ht
    have htc : ∀ u v, (TChain hn).Adj u v → t u ≠ t v := fun u v huv => hcol u v (hchain_sub u v huv)
    apply hlegal
    intro a b hab
    have hne : a ≠ b := H.ne_of_adj hab
    let j : JType n := ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr hne⟩
    have hjH : j.val ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hab
    have hadj := hswitch_mem j hjH
    have htne := hcol _ _ hadj
    have h0 : t (Sum.inr (uRaw hn (j, 0))) = x (lo j) := by
      simp only [uRaw, ↓reduceIte]
      exact slot_col_forced hn x t htx htc _ _
    have h1 : t (Sum.inr (uRaw hn (j, 1))) = x (hi j) := by
      simp only [uRaw, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      exact slot_col_forced hn x t htx htc _ _
    rw [h0, h1] at htne
    have hjeq : s(a, b) = s(lo j, hi j) := j_val_eq j
    rw [Sym2.eq_iff] at hjeq
    rcases hjeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact htne
    · rw [h1, h2]; exact htne.symm

lemma part2_construction {n : ℕ} (hn : 4 ≤ n) :
    let I := Fin n
    let C := Fin 3
    let J := {e : Sym2 I // e ∈ (⊤ : SimpleGraph I).edgeFinset}
    let legal := fun (H : SimpleGraph I) (x : I → C) =>
      ∀ i j, H.Adj i j → x i ≠ x j
    let fiber := fun (h : ℕ) (T : SimpleGraph (I ⊕ Fin h))
        (p : J → Sym2 (I ⊕ Fin h)) (H : SimpleGraph I) (x : I → C) =>
      let A := {e : Sym2 (I ⊕ Fin h) | ∃ j : J, j.val ∉ H.edgeFinset ∧ e = p j}
      ((Finset.univ : Finset ((I ⊕ Fin h) → C)).filter (fun t =>
        (∀ v w, (T.deleteEdges A).Adj v w → t v ≠ t w) ∧ ∀ i, t (Sum.inl i) = x i)).card
    ∃ h : ℕ, ∃ (T : SimpleGraph (I ⊕ Fin h)) (u : J × Fin 2 → Fin h),
      h = 4*n*(n-2) ∧ (∀ v, T.degree v ≤ 4) ∧ (∀ i : I, T.degree (Sum.inl i) ≤ 2) ∧
      Function.Injective u ∧
      let p := fun j : J => s(Sum.inr (u (j,0)), Sum.inr (u (j,1)))
      (∀ j, p j ∈ T.edgeFinset) ∧
      ∀ H x, fiber h T p H x = if legal H x then 2^(n*(n-2)) else 0 := by
  intro I C J legal fiber
  let h : ℕ := 4 * n * (n - 2)
  have hcard : Fintype.card (Hid n) = h := by
    simp only [Hid, Fintype.card_prod, Fintype.card_fin, h]
    ring
  let enc : Hid n ≃ Fin h := Fintype.equivFinOfCardEq hcard
  let eSum : (Fin n ⊕ Hid n) ≃ (Fin n ⊕ Fin h) := Equiv.sumCongr (Equiv.refl (Fin n)) enc
  let T : SimpleGraph (I ⊕ Fin h) := (TRaw hn).comap eSum.symm
  let u : J × Fin 2 → Fin h := fun jb => enc (uRaw hn jb)
  refine ⟨h, T, u, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    have hdeg : T.degree v = (TRaw hn).degree (eSum.symm v) := by
      have himg : (T.neighborFinset v).image eSum.symm = (TRaw hn).neighborFinset (eSum.symm v) := by
        ext w
        simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨w', hw', rfl⟩; exact hw'
        · intro hw
          refine ⟨eSum w, ?_, eSum.symm_apply_apply w⟩
          change (TRaw hn).Adj (eSum.symm v) (eSum.symm (eSum w))
          rw [eSum.symm_apply_apply]; exact hw
      rw [SimpleGraph.degree, SimpleGraph.degree, ← himg,
        Finset.card_image_of_injective _ eSum.symm.injective]
    exact le_trans (le_of_eq hdeg) (TRaw_degree_all hn (eSum.symm v))
  · intro i
    have hdeg : T.degree (Sum.inl i) = (TRaw hn).degree (Sum.inl i) := by
      have himg : (T.neighborFinset (Sum.inl i)).image eSum.symm =
          (TRaw hn).neighborFinset (Sum.inl i) := by
        ext w
        simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨w', hw', rfl⟩; exact hw'
        · intro hw
          refine ⟨eSum w, ?_, eSum.symm_apply_apply w⟩
          change (TRaw hn).Adj (eSum.symm (Sum.inl i)) (eSum.symm (eSum w))
          rw [eSum.symm_apply_apply]; exact hw
      rw [SimpleGraph.degree, SimpleGraph.degree, ← himg,
        Finset.card_image_of_injective _ eSum.symm.injective]
    exact le_trans (le_of_eq hdeg) (TRaw_degree_inl hn i)
  · exact enc.injective.comp (uRaw_inj hn)
  · intro j
    rw [SimpleGraph.mem_edgeFinset]
    change (TRaw hn).Adj (eSum.symm (Sum.inr (enc (uRaw hn (j, 0)))))
      (eSum.symm (Sum.inr (enc (uRaw hn (j, 1)))))
    simp only [eSum, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr, Equiv.symm_apply_apply]
    exact Or.inr ⟨j, Or.inl ⟨rfl, rfl⟩⟩
  · intro H x
    let p : J → Sym2 (I ⊕ Fin h) := fun j => s(Sum.inr (u (j, 0)), Sum.inr (u (j, 1)))
    let pRaw : J → Sym2 (I ⊕ Hid n) := fun j => s(Sum.inr (uRaw hn (j, 0)), Sum.inr (uRaw hn (j, 1)))
    let A := {e : Sym2 (I ⊕ Fin h) | ∃ j : J, j.val ∉ H.edgeFinset ∧ e = p j}
    let ARaw := {e : Sym2 (I ⊕ Hid n) | ∃ j : J, j.val ∉ H.edgeFinset ∧ e = pRaw j}
    have hmemA : ∀ v w, s(v, w) ∈ A ↔ s(eSum.symm v, eSum.symm w) ∈ ARaw := by
      intro v w
      simp only [A, ARaw, p, pRaw, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨j, hj, heq⟩
        refine ⟨j, hj, ?_⟩
        have h1 : Sym2.map eSum.symm s(v, w) = Sym2.map eSum.symm s(Sum.inr (u (j, 0)), Sum.inr (u (j, 1))) :=
          congrArg (Sym2.map eSum.symm) heq
        change s(eSum.symm v, eSum.symm w) = s(eSum.symm (Sum.inr (u (j, 0))), eSum.symm (Sum.inr (u (j, 1)))) at h1
        simp only [u, eSum, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
          Sum.map_inr, Equiv.symm_apply_apply] at h1
        exact h1
      · rintro ⟨j, hj, heq⟩
        refine ⟨j, hj, ?_⟩
        have h1 : Sym2.map eSum s(eSum.symm v, eSum.symm w) =
            Sym2.map eSum s(Sum.inr (uRaw hn (j, 0)), Sum.inr (uRaw hn (j, 1))) :=
          congrArg (Sym2.map eSum) heq
        change s(eSum (eSum.symm v), eSum (eSum.symm w)) =
            s(eSum (Sum.inr (uRaw hn (j, 0))), eSum (Sum.inr (uRaw hn (j, 1)))) at h1
        simp only [Equiv.apply_symm_apply, eSum, Equiv.sumCongr_apply, Sum.map_inr] at h1
        exact h1
    let φ : ((I ⊕ Fin h) → C) → ((I ⊕ Hid n) → C) := fun t v => t (eSum v)
    have hφ_inj : Function.Injective φ := by
      intro t₁ t₂ heq
      funext v
      have := congrFun heq (eSum.symm v)
      simpa [φ] using this
    have himg : ((Finset.univ : Finset ((I ⊕ Fin h) → C)).filter (fun t =>
        (∀ v w, (T.deleteEdges A).Adj v w → t v ≠ t w) ∧ ∀ i, t (Sum.inl i) = x i)).image φ =
        (Finset.univ : Finset ((I ⊕ Hid n) → C)).filter (fun t =>
        (∀ v w, ((TRaw hn).deleteEdges ARaw).Adj v w → t v ≠ t w) ∧ ∀ i, t (Sum.inl i) = x i) := by
      ext t
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t', ⟨ht', htx'⟩, rfl⟩
        refine ⟨fun v w hvw => ?_, fun i => htx' i⟩
        rw [SimpleGraph.deleteEdges_adj] at hvw
        apply ht' (eSum v) (eSum w)
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨?_, ?_⟩
        · change (TRaw hn).Adj (eSum.symm (eSum v)) (eSum.symm (eSum w))
          rw [eSum.symm_apply_apply, eSum.symm_apply_apply]; exact hvw.1
        · intro hA
          rw [hmemA, eSum.symm_apply_apply, eSum.symm_apply_apply] at hA
          exact hvw.2 hA
      · rintro ⟨ht, htx⟩
        refine ⟨fun v => t (eSum.symm v), ⟨fun v w hvw => ?_, fun i => htx i⟩, ?_⟩
        · rw [SimpleGraph.deleteEdges_adj] at hvw
          apply ht (eSum.symm v) (eSum.symm w)
          rw [SimpleGraph.deleteEdges_adj]
          exact ⟨hvw.1, fun hAR => hvw.2 ((hmemA v w).mpr hAR)⟩
        · funext v; simp [φ]
    have hcard_eq : fiber h T p H x =
        ((Finset.univ : Finset ((I ⊕ Hid n) → C)).filter (fun t =>
          (∀ v w, ((TRaw hn).deleteEdges ARaw).Adj v w → t v ≠ t w) ∧ ∀ i, t (Sum.inl i) = x i)).card := by
      change ((Finset.univ : Finset ((I ⊕ Fin h) → C)).filter (fun t =>
        (∀ v w, (T.deleteEdges A).Adj v w → t v ≠ t w) ∧ ∀ i, t (Sum.inl i) = x i)).card = _
      rw [← himg, Finset.card_image_of_injective _ hφ_inj]
    rw [hcard_eq]
    exact TRaw_fiber_eq hn H x

end Part2

section Bridge

open scoped Classical

private lemma card_filter_eq_of_iff {α : Type*} (i1 i2 : Fintype α)
    {p1 p2 : α → Prop} (d1 : DecidablePred p1) (d2 : DecidablePred p2)
    (h : ∀ a, p1 a ↔ p2 a) :
    (@Finset.filter α p1 d1 (@Finset.univ α i1)).card =
    (@Finset.filter α p2 d2 (@Finset.univ α i2)).card := by
  obtain rfl : i1 = i2 := Subsingleton.elim _ _
  have hp : p1 = p2 := funext fun a => propext (h a)
  subst hp
  obtain rfl : d1 = d2 := Subsingleton.elim _ _
  rfl

private lemma degree_eq_of_inst {V : Type*} (G : SimpleGraph V) (v : V)
    (i1 i2 : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree V G v i1 = @SimpleGraph.degree V G v i2 := by
  obtain rfl : i1 = i2 := Subsingleton.elim _ _
  rfl

private def equivJ {n : ℕ} (i1 i2 : Fintype (⊤ : SimpleGraph (Fin n)).edgeSet) :
    {e : Sym2 (Fin n) // e ∈ @SimpleGraph.edgeFinset (Fin n) ⊤ i1} ≃
    {e : Sym2 (Fin n) // e ∈ @SimpleGraph.edgeFinset (Fin n) ⊤ i2} :=
  Equiv.subtypeEquivRight (fun e => by simp [SimpleGraph.mem_edgeFinset])

lemma main_theorem : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ n : ℕ, 4 ≤ n →
    let I := Fin n
    let C := Fin 3
    let J := {e : Sym2 I // e ∈ (⊤ : SimpleGraph I).edgeFinset}
    let legal := fun (H : SimpleGraph I) (x : I → C) =>
      ∀ i j, H.Adj i j → x i ≠ x j
    let fiber := fun (h : ℕ) (T : SimpleGraph (I ⊕ Fin h))
        (p : J → Sym2 (I ⊕ Fin h)) (H : SimpleGraph I) (x : I → C) =>
      let A := {e : Sym2 (I ⊕ Fin h) | ∃ j : J, j.val ∉ H.edgeFinset ∧ e = p j}
      ((Finset.univ : Finset ((I ⊕ Fin h) → C)).filter (fun t =>
        (∀ v w, (T.deleteEdges A).Adj v w → t v ≠ t w) ∧ ∀ i, t (Sum.inl i) = x i)).card
    (∀ (h : ℕ) (T : SimpleGraph (I ⊕ Fin h)) (p : J → Sym2 (I ⊕ Fin h)),
      Function.Injective p → (∀ j, p j ∈ T.edgeFinset) →
      (∀ v, T.degree v ≤ 4) → (∀ i : I, T.degree (Sum.inl i) ≤ 2) →
      (∀ H x, 0 < fiber h T p H x ↔ legal H x) →
      ∀ H : SimpleGraph I, (∀ i j, H.Adj i j ↔ i ≠ j ∧
        i.val ≤ j.val+2 ∧ j.val ≤ i.val+2) →
      ∀ x, legal H x → 3^(Nat.choose n 2 - n) ≤ (fiber h T p H x)^2) ∧
    ∃ h : ℕ, ∃ (T : SimpleGraph (I ⊕ Fin h)) (u : J × Fin 2 → Fin h),
      h = 4*n*(n-2) ∧ (∀ v, T.degree v ≤ 4) ∧ (∀ i : I, T.degree (Sum.inl i) ≤ 2) ∧
      Function.Injective u ∧
      let p := fun j : J => s(Sum.inr (u (j,0)), Sum.inr (u (j,1)))
      (∀ j, p j ∈ T.edgeFinset) ∧
      ∀ H x, fiber h T p H x = if legal H x then 2^(n*(n-2)) else 0
  ) := by
  intro n hn
  constructor
  · intro h T p hp_inj hp_mem hdeg_all hdeg_inl hfiber H hH x hx
    have hbase := part1_lower_bound hn
    dsimp only at hbase
    let iTop1 : Fintype (⊤ : SimpleGraph (Fin n)).edgeSet :=
      @SimpleGraph.fintypeEdgeSet (Fin n) ⊤ Sym2.instFintype (fun a b => SimpleGraph.Top.adjDecidable (Fin n) a b)
    let iTop2 : Fintype (⊤ : SimpleGraph (Fin n)).edgeSet :=
      @SimpleGraph.fintypeEdgeSet (Fin n) ⊤ Sym2.instFintype (fun a b => Classical.propDecidable ((⊤ : SimpleGraph (Fin n)).Adj a b))
    let eJ := equivJ iTop1 iTop2
    have hfib_eq : ∀ (H' : SimpleGraph (Fin n)) (x' : Fin n → Fin 3)
        (instF1 instF2 : Fintype H'.edgeSet)
        (i1 i2 : Fintype ((Fin n ⊕ Fin h) → Fin 3))
        (d1 : DecidablePred (fun t : (Fin n ⊕ Fin h) → Fin 3 =>
          (∀ v w, (T.deleteEdges {e | ∃ j, j.val ∉ @SimpleGraph.edgeFinset (Fin n) H' instF1 ∧ e = p (eJ j)}).Adj v w → t v ≠ t w) ∧
          ∀ i, t (Sum.inl i) = x' i))
        (d2 : DecidablePred (fun t : (Fin n ⊕ Fin h) → Fin 3 =>
          (∀ v w, (T.deleteEdges {e | ∃ j, j.val ∉ @SimpleGraph.edgeFinset (Fin n) H' instF2 ∧ e = p j}).Adj v w → t v ≠ t w) ∧
          ∀ i, t (Sum.inl i) = x' i)),
        (@Finset.filter ((Fin n ⊕ Fin h) → Fin 3) _ d1 (@Finset.univ _ i1)).card =
        (@Finset.filter ((Fin n ⊕ Fin h) → Fin 3) _ d2 (@Finset.univ _ i2)).card := by
      intro H' x' instF1 instF2 i1 i2 d1 d2
      have hAeq : {e : Sym2 (Fin n ⊕ Fin h) | ∃ j, j.val ∉ @SimpleGraph.edgeFinset (Fin n) H' instF1 ∧ e = p (eJ j)} =
          {e : Sym2 (Fin n ⊕ Fin h) | ∃ j, j.val ∉ @SimpleGraph.edgeFinset (Fin n) H' instF2 ∧ e = p j} := by
        ext e
        simp only [Set.mem_ofPred_eq, SimpleGraph.mem_edgeFinset]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨eJ j, hj, rfl⟩
        · rintro ⟨j, hj, rfl⟩; exact ⟨eJ.symm j, hj, by simp⟩
      refine card_filter_eq_of_iff i1 i2 d1 d2 (fun t => ?_)
      rw [hAeq]
    have hres := hbase h T (fun j => p (eJ j))
      (hp_inj.comp eJ.injective)
      (fun j => by
        have hm := hp_mem (eJ j)
        rw [SimpleGraph.mem_edgeFinset] at hm ⊢
        exact hm)
      (fun v => by rw [degree_eq_of_inst T v _ _]; exact hdeg_all v)
      (fun i => by rw [degree_eq_of_inst T (Sum.inl i) _ _]; exact hdeg_inl i)
      (fun H' x' => by
        rw [hfib_eq H' x' _ _ _ _ _ _]
        exact hfiber H' x')
      H hH x hx
    rw [hfib_eq H x _ _ _ _ _ _] at hres
    exact hres
  · have hbase := part2_construction hn
    dsimp only at hbase
    obtain ⟨h, T, u, hh, hdeg_all, hdeg_inl, hu_inj, hp_mem, hfib⟩ := hbase
    let iTop1 : Fintype (⊤ : SimpleGraph (Fin n)).edgeSet :=
      @SimpleGraph.fintypeEdgeSet (Fin n) ⊤ Sym2.instFintype (fun a b => Classical.propDecidable ((⊤ : SimpleGraph (Fin n)).Adj a b))
    let iTop2 : Fintype (⊤ : SimpleGraph (Fin n)).edgeSet :=
      @SimpleGraph.fintypeEdgeSet (Fin n) ⊤ Sym2.instFintype (fun a b => SimpleGraph.Top.adjDecidable (Fin n) a b)
    let eJ := equivJ iTop1 iTop2
    refine ⟨h, T, fun jb => u (eJ jb.1, jb.2), hh, ?_, ?_, ?_, ?_, ?_⟩
    · intro v; rw [degree_eq_of_inst T v _ _]; exact hdeg_all v
    · intro i; rw [degree_eq_of_inst T (Sum.inl i) _ _]; exact hdeg_inl i
    · rintro ⟨j1, b1⟩ ⟨j2, b2⟩ heq
      have h1 := hu_inj heq
      simp only [Prod.mk.injEq] at h1
      exact Prod.ext (eJ.injective h1.1) h1.2
    · intro j
      have hm := hp_mem (eJ j)
      rw [SimpleGraph.mem_edgeFinset] at hm ⊢
      exact hm
    · intro H x
      have hAeq : ∀ (instF1 instF2 : Fintype H.edgeSet),
          {e : Sym2 (Fin n ⊕ Fin h) | ∃ j, j.val ∉ @SimpleGraph.edgeFinset (Fin n) H instF1 ∧
            e = s(Sum.inr (u (eJ j, 0)), Sum.inr (u (eJ j, 1)))} =
          {e : Sym2 (Fin n ⊕ Fin h) | ∃ j, j.val ∉ @SimpleGraph.edgeFinset (Fin n) H instF2 ∧
            e = s(Sum.inr (u (j, 0)), Sum.inr (u (j, 1)))} := by
        intro instF1 instF2
        ext e
        simp only [Set.mem_ofPred_eq, SimpleGraph.mem_edgeFinset]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨eJ j, hj, rfl⟩
        · rintro ⟨j, hj, rfl⟩; exact ⟨eJ.symm j, hj, by simp⟩
      have hceq : ∀ (instF1 instF2 : Fintype H.edgeSet)
          (i1 i2 : Fintype ((Fin n ⊕ Fin h) → Fin 3))
          (d1 : DecidablePred (fun t : (Fin n ⊕ Fin h) → Fin 3 =>
            (∀ v w, (T.deleteEdges {e | ∃ j, j.val ∉ @SimpleGraph.edgeFinset (Fin n) H instF1 ∧
              e = s(Sum.inr (u (eJ j, 0)), Sum.inr (u (eJ j, 1)))}).Adj v w → t v ≠ t w) ∧
            ∀ i, t (Sum.inl i) = x i))
          (d2 : DecidablePred (fun t : (Fin n ⊕ Fin h) → Fin 3 =>
            (∀ v w, (T.deleteEdges {e | ∃ j, j.val ∉ @SimpleGraph.edgeFinset (Fin n) H instF2 ∧
              e = s(Sum.inr (u (j, 0)), Sum.inr (u (j, 1)))}).Adj v w → t v ≠ t w) ∧
            ∀ i, t (Sum.inl i) = x i)),
          (@Finset.filter ((Fin n ⊕ Fin h) → Fin 3) _ d1 (@Finset.univ _ i1)).card =
          (@Finset.filter ((Fin n ⊕ Fin h) → Fin 3) _ d2 (@Finset.univ _ i2)).card := by
        intro instF1 instF2 i1 i2 d1 d2
        refine card_filter_eq_of_iff i1 i2 d1 d2 (fun t => ?_)
        rw [hAeq instF1 instF2]
      dsimp only
      rw [hceq _ _ _ _ _ _]
      convert hfib H x

end Bridge

end PEqualNP.Outside.L_meta_61206

theorem PEqualNP.Outside.L_meta_61206 : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ n : ℕ, 4 ≤ n →
    let I := Fin n
    let C := Fin 3
    let J := {e : Sym2 I // e ∈ (⊤ : SimpleGraph I).edgeFinset}
    let legal := fun (H : SimpleGraph I) (x : I → C) =>
      ∀ i j, H.Adj i j → x i ≠ x j
    let fiber := fun (h : ℕ) (T : SimpleGraph (I ⊕ Fin h))
        (p : J → Sym2 (I ⊕ Fin h)) (H : SimpleGraph I) (x : I → C) =>
      let A := {e : Sym2 (I ⊕ Fin h) | ∃ j : J, j.val ∉ H.edgeFinset ∧ e = p j}
      ((Finset.univ : Finset ((I ⊕ Fin h) → C)).filter (fun t =>
        (∀ v w, (T.deleteEdges A).Adj v w → t v ≠ t w) ∧ ∀ i, t (Sum.inl i) = x i)).card
    (∀ (h : ℕ) (T : SimpleGraph (I ⊕ Fin h)) (p : J → Sym2 (I ⊕ Fin h)),
      Function.Injective p → (∀ j, p j ∈ T.edgeFinset) →
      (∀ v, T.degree v ≤ 4) → (∀ i : I, T.degree (Sum.inl i) ≤ 2) →
      (∀ H x, 0 < fiber h T p H x ↔ legal H x) →
      ∀ H : SimpleGraph I, (∀ i j, H.Adj i j ↔ i ≠ j ∧
        i.val ≤ j.val+2 ∧ j.val ≤ i.val+2) →
      ∀ x, legal H x → 3^(Nat.choose n 2 - n) ≤ (fiber h T p H x)^2) ∧
    ∃ h : ℕ, ∃ (T : SimpleGraph (I ⊕ Fin h)) (u : J × Fin 2 → Fin h),
      h = 4*n*(n-2) ∧ (∀ v, T.degree v ≤ 4) ∧ (∀ i : I, T.degree (Sum.inl i) ≤ 2) ∧
      Function.Injective u ∧
      let p := fun j : J => s(Sum.inr (u (j,0)), Sum.inr (u (j,1)))
      (∀ j, p j ∈ T.edgeFinset) ∧
      ∀ H x, fiber h T p H x = if legal H x then 2^(n*(n-2)) else 0
  ) := by
  exact PEqualNP.Outside.L_meta_61206.main_theorem
