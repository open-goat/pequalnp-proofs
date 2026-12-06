import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61205

open Classical

def IsProper3 {V : Type} (G : SimpleGraph V) (t : V → Fin 3) : Prop :=
  ∀ v w, G.Adj v w → t v ≠ t w

noncomputable def numCol {V : Type} (G : SimpleGraph V) : ℕ :=
  Nat.card {t : V → Fin 3 // IsProper3 G t}

noncomputable def numEdges {V : Type} (G : SimpleGraph V) : ℕ :=
  Nat.card G.edgeSet

lemma numCol_eq_filter_card {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidablePred (IsProper3 G)] :
    numCol G = ((Finset.univ : Finset (V → Fin 3)).filter (IsProper3 G)).card := by
  unfold numCol
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma edgeFinset_card_eq_numEdges {V : Type} (G : SimpleGraph V)
    [Fintype G.edgeSet] : G.edgeFinset.card = numEdges G := by
  unfold numEdges
  rw [SimpleGraph.edgeFinset, Set.toFinset_card, Nat.card_eq_fintype_card]

lemma card_filter_split {α : Type} (s : Finset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (hpq : ∀ a ∈ s, q a ↔ ¬ p a) :
    s.card = (s.filter p).card + (s.filter q).card := by
  rw [← Finset.card_union_of_disjoint]
  · refine congrArg Finset.card ?_
    ext a
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ha
      by_cases hp : p a
      · exact Or.inl ⟨ha, hp⟩
      · exact Or.inr ⟨ha, (hpq a ha).mpr hp⟩
    · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
  · rw [Finset.disjoint_left]
    intro a ha1 ha2
    have h1 := Finset.mem_filter.mp ha1
    have h2 := Finset.mem_filter.mp ha2
    exact (hpq a h1.1).mp h2.2 h1.2

lemma walk_exit_finset {V : Type} {G : SimpleGraph V} {S : Finset V}
    {u v : V} (p : G.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
  induction p with
  | nil => exact False.elim (hv hu)
  | @cons x y z hxy q ih =>
    by_cases hy : y ∈ S
    · exact ih hy hv
    · exact ⟨x, hu, y, hy, hxy⟩

lemma exists_tree_edges {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.Connected) :
    ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card V →
      ∃ (S : Finset V) (E : Finset (Sym2 V)),
        S.card = k ∧ E.card = k - 1 ∧ E ⊆ G.edgeFinset ∧
        ∀ e ∈ E, ∀ v ∈ e, v ∈ S := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    intro hle
    by_cases hm : m = 0
    · subst hm
      obtain ⟨v₀⟩ := hG.nonempty
      refine ⟨{v₀}, ∅, Finset.card_singleton v₀, rfl, Finset.empty_subset _, ?_⟩
      intro e he
      exact False.elim (Finset.notMem_empty e he)
    · have hm1 : 1 ≤ m := by omega
      have hmle : m ≤ Fintype.card V := by omega
      obtain ⟨S, E, hScard, hEcard, hEsub, hEin⟩ := ih hm1 hmle
      have hSlt : S.card < (Finset.univ : Finset V).card := by
        rw [Finset.card_univ, hScard]
        omega
      obtain ⟨w, _, hwS⟩ := Finset.exists_mem_notMem_of_card_lt_card hSlt
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u, huS⟩ := hSne
      obtain ⟨p⟩ := hG.preconnected u w
      obtain ⟨a, haS, b, hbS, hab⟩ := walk_exit_finset p huS hwS
      have hne_mem : s(a, b) ∉ E := by
        intro hmem
        exact hbS (hEin s(a, b) hmem b (Sym2.mem_mk_right a b))
      refine ⟨insert b S, insert s(a, b) E, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hbS, hScard]
      · rw [Finset.card_insert_of_notMem hne_mem, hEcard]
        omega
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | heE
        · rw [SimpleGraph.mem_edgeFinset]
          exact hab
        · exact hEsub heE
      · intro e he v hv
        rcases Finset.mem_insert.mp he with rfl | heE
        · rcases Sym2.mem_iff.mp hv with h1 | h2
          · rw [h1]; exact Finset.mem_insert_of_mem haS
          · rw [h2]; exact Finset.mem_insert_self b S
        · exact Finset.mem_insert_of_mem (hEin e heE v hv)

lemma card_le_numEdges_add_one {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.Connected) :
    Fintype.card V ≤ numEdges G + 1 := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hG.nonempty
  obtain ⟨S, E, _, hEcard, hEsub, _⟩ := exists_tree_edges G hG (Fintype.card V) hpos le_rfl
  have hle : E.card ≤ G.edgeFinset.card := Finset.card_le_card hEsub
  rw [edgeFinset_card_eq_numEdges] at hle
  omega

lemma numEdges_induce_eq_filter {V : Type} [Fintype V] (G : SimpleGraph V) (S : Set V)
    [DecidablePred (fun e : Sym2 V => ∀ v ∈ e, v ∈ S)] :
    numEdges (G.induce S) =
      (G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)).card := by
  rw [← edgeFinset_card_eq_numEdges (G.induce S)]
  refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      refine ⟨he, ?_⟩
      intro v hv
      change v ∈ s(a.1, b.1) at hv
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact a.2
      · exact b.2
  · intro e₁ _ e₂ _ heq
    exact Sym2.map.injective Subtype.val_injective heq
  · intro e he
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    obtain ⟨heG, heS⟩ := he
    induction e using Sym2.ind with
    | _ a b =>
      have ha : a ∈ S := heS a (Sym2.mem_mk_left a b)
      have hb : b ∈ S := heS b (Sym2.mem_mk_right a b)
      refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
      rw [SimpleGraph.mem_edgeFinset]
      exact heG

lemma sum_card_color_compl {V : Type} [Fintype V] (c : V → Fin 3) :
    ∑ k : Fin 3, Fintype.card {v : V // c v ≠ k} = 2 * Fintype.card V := by
  have h1 : ∀ k : Fin 3, Fintype.card {v : V // c v ≠ k} =
      (Finset.univ.filter (fun v : V => c v ≠ k)).card := fun k => Fintype.card_subtype _
  simp_rw [h1, Finset.card_filter]
  rw [Finset.sum_comm]
  have h2 : ∀ v : V, ∑ k : Fin 3, (if c v ≠ k then 1 else 0) = 2 := by
    intro v
    generalize c v = cv
    fin_cases cv <;> decide
  simp_rw [h2, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

lemma sum_numEdges_color_compl {V : Type} [Fintype V] (G : SimpleGraph V)
    (c : V → Fin 3) (hc : IsProper3 G c) :
    ∑ k : Fin 3, numEdges (G.induce {v : V | c v ≠ k}) = numEdges G := by
  have h1 : ∀ k : Fin 3, numEdges (G.induce {v : V | c v ≠ k}) =
      (G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ {v : V | c v ≠ k})).card :=
    fun k => numEdges_induce_eq_filter G {v : V | c v ≠ k}
  simp_rw [h1, Finset.card_filter]
  rw [Finset.sum_comm]
  have h2 : ∀ e ∈ G.edgeFinset,
      ∑ k : Fin 3, (if ∀ v ∈ e, v ∈ {v : V | c v ≠ k} then 1 else 0) = 1 := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : c a ≠ c b := hc a b he
      have hiff : ∀ k : Fin 3, (∀ v ∈ s(a, b), v ∈ {v : V | c v ≠ k}) ↔ c a ≠ k ∧ c b ≠ k := by
        intro k
        simp only [Sym2.mem_iff, Set.mem_ofPred_eq]
        constructor
        · intro h
          exact ⟨h a (Or.inl rfl), h b (Or.inr rfl)⟩
        · rintro ⟨ha, hb⟩ v (rfl | rfl)
          · exact ha
          · exact hb
      simp_rw [hiff]
      generalize c a = ca at hab ⊢
      generalize c b = cb at hab ⊢
      revert hab
      fin_cases ca <;> fin_cases cb <;> decide
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_one,
      edgeFinset_card_eq_numEdges]

def swapK (k c : Fin 3) : Fin 3 := -(k + c)

lemma swapK_eq_self_iff (k c : Fin 3) : swapK k c = k ↔ c = k := by
  fin_cases k <;> fin_cases c <;> decide

lemma swapK_injective (k : Fin 3) : Function.Injective (swapK k) := by
  intro a b h
  revert h
  fin_cases k <;> fin_cases a <;> fin_cases b <;> decide

lemma swapK_toggle (k a b : Fin 3) (ha : a ≠ k) (hb : b ≠ k) :
    a = b ↔ swapK k a ≠ b := by
  revert ha hb
  fin_cases k <;> fin_cases a <;> fin_cases b <;> decide

lemma exists_split_pair {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (c₀ : V → Fin 3) (hc₀ : IsProper3 G c₀)
    (hdense : numEdges G + 4 ≤ 2 * Fintype.card V) :
    ∃ u w z : V,
      u ≠ w ∧ ¬ G.Adj u w ∧ G.Adj u z ∧ G.Adj z w ∧
      (∃ c : V → Fin 3, IsProper3 G c ∧ c u ≠ c w) ∧
      (∃ c : V → Fin 3, IsProper3 G c ∧ c u = c w) := by
  have hcard2 : 2 ≤ Fintype.card V := by omega
  have hne_all : ∀ k : Fin 3, Nonempty {v : V // c₀ v ≠ k} := by
    intro k
    have ⟨a, b, hab⟩ : ∃ a b : V, a ≠ b := Fintype.exists_pair_of_one_lt_card (by omega)
    obtain ⟨p⟩ := hG.preconnected a b
    cases p with
    | nil => exact False.elim (hab rfl)
    | cons hay q =>
      rename_i y
      have hcy : c₀ a ≠ c₀ y := hc₀ a y hay
      by_cases hak : c₀ a ≠ k
      · exact ⟨⟨a, hak⟩⟩
      · push Not at hak
        exact ⟨⟨y, fun hyk => hcy (hak.trans hyk.symm)⟩⟩
  have hex_k : ∃ k : Fin 3, ¬ (G.induce {v : V | c₀ v ≠ k}).Preconnected := by
    by_contra hall
    push Not at hall
    have hsum : ∑ k : Fin 3, Fintype.card {v : V // c₀ v ≠ k} ≤
        ∑ k : Fin 3, (numEdges (G.induce {v : V | c₀ v ≠ k}) + 1) := by
      refine Finset.sum_le_sum ?_
      intro k _
      have hconn : (G.induce {v : V | c₀ v ≠ k}).Connected :=
        { preconnected := hall k, nonempty := hne_all k }
      exact card_le_numEdges_add_one (G.induce {v : V | c₀ v ≠ k}) hconn
    rw [Finset.sum_add_distrib, sum_card_color_compl c₀,
        sum_numEdges_color_compl G c₀ hc₀] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
    omega
  obtain ⟨k, hnotpre⟩ := hex_k
  let S : Set V := {v : V | c₀ v ≠ k}
  let Gk : SimpleGraph S := G.induce S
  have hnotreach : ∃ a₀ b₀ : S, ¬ Gk.Reachable a₀ b₀ := by
    unfold SimpleGraph.Preconnected at hnotpre
    push Not at hnotpre
    exact hnotpre
  obtain ⟨a₀, b₀, hab₀⟩ := hnotreach
  let K₁ : Set V := {v : V | ∃ hv : v ∈ S, Gk.Reachable a₀ ⟨v, hv⟩}
  let K₂ : Set V := S \ K₁
  have ha₀K₁ : a₀.1 ∈ K₁ := ⟨a₀.2, SimpleGraph.Reachable.refl a₀⟩
  have hb₀K₂ : b₀.1 ∈ K₂ := by
    refine ⟨b₀.2, ?_⟩
    rintro ⟨_, hr⟩
    exact hab₀ hr
  have hK₁_closed : ∀ x ∈ K₁, ∀ y ∈ S, G.Adj x y → y ∈ K₁ := by
    rintro x ⟨hxS, hrx⟩ y hyS hxy
    refine ⟨hyS, hrx.trans ?_⟩
    exact SimpleGraph.Adj.reachable (show Gk.Adj ⟨x, hxS⟩ ⟨y, hyS⟩ from hxy)
  have hK₁_not_K₂ : ∀ x ∈ K₁, ∀ y ∈ K₂, ¬ G.Adj x y := by
    intro x hx y hy hxy
    exact hy.2 (hK₁_closed x hx y hy.1 hxy)
  let P : ℕ → Prop := fun L => ∃ u ∈ K₁, ∃ w ∈ K₂, ∃ p : G.Walk u w, p.length = L
  have hPex : ∃ L, P L := by
    obtain ⟨p⟩ := hG.preconnected a₀.1 b₀.1
    exact ⟨p.length, a₀.1, ha₀K₁, b₀.1, hb₀K₂, p, rfl⟩
  let L := Nat.find hPex
  have hLspec : P L := Nat.find_spec hPex
  have hLmin : ∀ L' < L, ¬ P L' := fun L' hlt => Nat.find_min hPex hlt
  obtain ⟨u, huK₁, w₀, hw₀K₂, p, hp⟩ := hLspec
  cases p with
  | nil =>
    exact False.elim (hw₀K₂.2 huK₁)
  | cons huz p₁ =>
    rename_i z
    cases p₁ with
    | nil =>
      exact False.elim (hK₁_not_K₂ u huK₁ w₀ hw₀K₂ huz)
    | cons hzw p₂ =>
      rename_i w
      simp only [SimpleGraph.Walk.length_cons] at hp
      have hznotK₁ : z ∉ K₁ := by
        intro hzK₁
        have hlt : (SimpleGraph.Walk.cons hzw p₂).length < L := by
          simp only [SimpleGraph.Walk.length_cons]
          omega
        exact hLmin _ hlt ⟨z, hzK₁, w₀, hw₀K₂, SimpleGraph.Walk.cons hzw p₂, rfl⟩
      have hznotK₂ : z ∉ K₂ := fun hzK₂ => hK₁_not_K₂ u huK₁ z hzK₂ huz
      have hzk : c₀ z = k := by
        by_contra hzk
        exact hznotK₂ ⟨hzk, hznotK₁⟩
      have hwS : w ∈ S := by
        intro hwk
        exact hc₀ z w hzw (hzk.trans hwk.symm)
      have hwnotK₁ : w ∉ K₁ := by
        intro hwK₁
        have hlt : p₂.length < L := by omega
        exact hLmin _ hlt ⟨w, hwK₁, w₀, hw₀K₂, p₂, rfl⟩
      have hwK₂ : w ∈ K₂ := ⟨hwS, hwnotK₁⟩
      have huw : u ≠ w := fun h => hwnotK₁ (h ▸ huK₁)
      have hnadj : ¬ G.Adj u w := hK₁_not_K₂ u huK₁ w hwK₂
      let c₁ : V → Fin 3 := fun v => if v ∈ K₁ then swapK k (c₀ v) else c₀ v
      have hc₁ : IsProper3 G c₁ := by
        intro x y hxy
        by_cases hx : x ∈ K₁ <;> by_cases hy : y ∈ K₁
        · simp only [c₁, hx, hy, ↓reduceIte]
          exact fun heq => hc₀ x y hxy (swapK_injective k heq)
        · simp only [c₁, hx, hy, ↓reduceIte]
          have hyk : c₀ y = k := by
            by_contra hyS
            exact hy (hK₁_closed x hx y hyS hxy)
          rw [hyk]
          intro heq
          exact hx.1 ((swapK_eq_self_iff k (c₀ x)).mp heq)
        · simp only [c₁, hx, hy, ↓reduceIte]
          have hxk : c₀ x = k := by
            by_contra hxS
            exact hx (hK₁_closed y hy x hxS hxy.symm)
          rw [hxk]
          intro heq
          exact hy.1 ((swapK_eq_self_iff k (c₀ y)).mp heq.symm)
        · simp only [c₁, hx, hy, ↓reduceIte]
          exact hc₀ x y hxy
      have hc₁u : c₁ u = swapK k (c₀ u) := by simp [c₁, huK₁]
      have hc₁w : c₁ w = c₀ w := by simp [c₁, hwnotK₁]
      have htoggle := swapK_toggle k (c₀ u) (c₀ w) huK₁.1 hwS
      refine ⟨u, w, z, huw, hnadj, huz, hzw, ?_, ?_⟩
      · by_cases heq : c₀ u = c₀ w
        · refine ⟨c₁, hc₁, ?_⟩
          rw [hc₁u, hc₁w]
          exact htoggle.mp heq
        · exact ⟨c₀, hc₀, heq⟩
      · by_cases heq : c₀ u = c₀ w
        · exact ⟨c₀, hc₀, heq⟩
        · refine ⟨c₁, hc₁, ?_⟩
          rw [hc₁u, hc₁w]
          by_contra hne
          exact heq (htoggle.mpr hne)

def addEdgeGraph {V : Type} (G : SimpleGraph V) (u w : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∨ (a = u ∧ b = w ∧ u ≠ w) ∨ (a = w ∧ b = u ∧ u ≠ w)
  symm := ⟨fun _ _ h => by
    rcases h with h | ⟨rfl, rfl, hne⟩ | ⟨rfl, rfl, hne⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨rfl, rfl, hne⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl, hne⟩)⟩
  loopless := ⟨fun a h => by
    rcases h with h | ⟨rfl, h2, hne⟩ | ⟨rfl, h2, hne⟩
    · exact G.loopless.irrefl a h
    · exact hne h2
    · exact hne h2.symm⟩

lemma addEdgeGraph_connected {V : Type} {G : SimpleGraph V} {u w : V}
    (hG : G.Connected) : (addEdgeGraph G u w).Connected :=
  { preconnected := fun a b => by
      obtain ⟨p⟩ := hG.preconnected a b
      let f : G →g addEdgeGraph G u w := ⟨id, fun h => Or.inl h⟩
      exact ⟨p.map f⟩
    nonempty := hG.nonempty }

lemma numEdges_addEdgeGraph {V : Type} [Fintype V] (G : SimpleGraph V) {u w : V}
    (huw : u ≠ w) (hnadj : ¬ G.Adj u w) :
    numEdges (addEdgeGraph G u w) = numEdges G + 1 := by
  rw [← edgeFinset_card_eq_numEdges, ← edgeFinset_card_eq_numEdges]
  have hEq : (addEdgeGraph G u w).edgeFinset = insert s(u, w) G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, Finset.mem_insert, SimpleGraph.mem_edgeFinset, Sym2.eq_iff]
      change (G.Adj a b ∨ (a = u ∧ b = w ∧ u ≠ w) ∨ (a = w ∧ b = u ∧ u ≠ w)) ↔
        ((a = u ∧ b = w) ∨ (a = w ∧ b = u)) ∨ G.Adj a b
      constructor
      · rintro (h | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩)
        · exact Or.inr h
        · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
      · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h)
        · exact Or.inr (Or.inl ⟨rfl, rfl, huw⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl, huw⟩)
        · exact Or.inl h
  have hnotmem : s(u, w) ∉ G.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset]
    exact hnadj
  rw [hEq, Finset.card_insert_of_notMem hnotmem]

lemma numCol_addEdgeGraph {V : Type} [Fintype V] (G : SimpleGraph V) {u w : V}
    (huw : u ≠ w) :
    numCol (addEdgeGraph G u w) =
      ((Finset.univ : Finset (V → Fin 3)).filter (fun t => IsProper3 G t ∧ t u ≠ t w)).card := by
  unfold numCol
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.subtypeEquivRight ?_)
  intro t
  simp only [IsProper3, addEdgeGraph]
  constructor
  · intro h
    refine ⟨fun a b hab => h a b (Or.inl hab), h u w (Or.inr (Or.inl ⟨rfl, rfl, huw⟩))⟩
  · rintro ⟨hG, hne⟩ a b (hab | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩)
    · exact hG a b hab
    · exact hne
    · exact hne.symm

noncomputable def contractMap {V : Type} (u w : V) (huw : u ≠ w) (v : V) : {x : V // x ≠ w} :=
  if hv : v = w then ⟨u, huw⟩ else ⟨v, hv⟩

lemma contractMap_u {V : Type} {u w : V} (huw : u ≠ w) :
    contractMap u w huw u = ⟨u, huw⟩ := by
  simp [contractMap, huw]

lemma contractMap_w {V : Type} {u w : V} (huw : u ≠ w) :
    contractMap u w huw w = ⟨u, huw⟩ := by
  simp [contractMap]

lemma contractMap_val_eq_self {V : Type} {u w : V} (huw : u ≠ w) (x : {x : V // x ≠ w}) :
    contractMap u w huw x.1 = x := by
  simp [contractMap, x.2]

lemma contractMap_ne_of_adj {V : Type} {G : SimpleGraph V} {u w : V} (huw : u ≠ w)
    (hnadj : ¬ G.Adj u w) {a b : V} (hab : G.Adj a b) :
    contractMap u w huw a ≠ contractMap u w huw b := by
  intro heq
  have hne : a ≠ b := G.ne_of_adj hab
  by_cases ha : a = w <;> by_cases hb : b = w
  · exact hne (ha.trans hb.symm)
  · simp only [contractMap, ha, hb, ↓reduceDIte, Subtype.mk.injEq] at heq
    subst ha
    exact hnadj (heq ▸ hab.symm)
  · simp only [contractMap, ha, hb, ↓reduceDIte, Subtype.mk.injEq] at heq
    subst hb
    exact hnadj (heq.symm ▸ hab)
  · simp only [contractMap, ha, hb, ↓reduceDIte, Subtype.mk.injEq] at heq
    exact hne heq

noncomputable def contractGraph {V : Type} (G : SimpleGraph V) (u w : V) (huw : u ≠ w) :
    SimpleGraph {x : V // x ≠ w} where
  Adj a b := a ≠ b ∧ ∃ x y, contractMap u w huw x = a ∧ contractMap u w huw y = b ∧ G.Adj x y
  symm := ⟨fun _ _ h => by
    obtain ⟨hne, x, y, hx, hy, hxy⟩ := h
    exact ⟨hne.symm, y, x, hy, hx, hxy.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma contractGraph_connected {V : Type} {G : SimpleGraph V} {u w : V} (huw : u ≠ w)
    (hnadj : ¬ G.Adj u w) (hG : G.Connected) :
    (contractGraph G u w huw).Connected :=
  { preconnected := fun a b => by
      let f : G →g contractGraph G u w huw :=
        ⟨contractMap u w huw, fun {x y} hxy =>
          ⟨contractMap_ne_of_adj huw hnadj hxy, x, y, rfl, rfl, hxy⟩⟩
      obtain ⟨p⟩ := hG.preconnected a.1 b.1
      have hp : (contractGraph G u w huw).Walk (contractMap u w huw a.1) (contractMap u w huw b.1) :=
        p.map f
      rw [contractMap_val_eq_self huw a, contractMap_val_eq_self huw b] at hp
      exact ⟨hp⟩
    nonempty := ⟨⟨u, huw⟩⟩ }

lemma numEdges_contractGraph_le {V : Type} [Fintype V] (G : SimpleGraph V)
    {u w z : V} (huw : u ≠ w) (huz : G.Adj u z) (hzw : G.Adj z w) :
    numEdges (contractGraph G u w huw) + 1 ≤ numEdges G ∧ 2 ≤ numEdges G := by
  let π := contractMap u w huw
  have he1 : s(u, z) ∈ G.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset]; exact huz
  have he2 : s(w, z) ∈ G.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset]; exact hzw.symm
  have hzu : z ≠ u := G.ne_of_adj huz.symm
  have hne_e : s(u, z) ≠ s(w, z) := by
    intro heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact huw h1
    · exact hzu h1.symm
  have h2 : 2 ≤ G.edgeFinset.card := by
    have hsub : ({s(u, z), s(w, z)} : Finset (Sym2 V)) ⊆ G.edgeFinset := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | hmem
      · exact he1
      · rw [Finset.mem_singleton] at hmem
        exact hmem ▸ he2
    calc 2 = ({s(u, z), s(w, z)} : Finset (Sym2 V)).card :=
          (Finset.card_pair hne_e).symm
      _ ≤ G.edgeFinset.card := Finset.card_le_card hsub
  have hsub_img : (contractGraph G u w huw).edgeFinset ⊆
      (G.edgeFinset.erase s(w, z)).image (Sym2.map π) := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨_, x, y, hx, hy, hxy⟩ := he
      dsimp only at hx hy
      rw [Finset.mem_image]
      by_cases hxy2 : s(x, y) = s(w, z)
      · refine ⟨s(u, z), Finset.mem_erase.mpr ⟨hne_e, he1⟩, ?_⟩
        have hmap1 : Sym2.map π s(u, z) = s(π u, π z) := rfl
        have hmap2 : Sym2.map π s(w, z) = s(π w, π z) := rfl
        have hmap3 : Sym2.map π s(x, y) = s(π x, π y) := rfl
        have hpi : π u = π w := by simp only [π, contractMap_u huw, contractMap_w huw]
        rw [hmap1, hpi, ← hmap2, ← hxy2, hmap3]
        simp only [π, hx, hy]
      · refine ⟨s(x, y), Finset.mem_erase.mpr ⟨hxy2, by rw [SimpleGraph.mem_edgeFinset]; exact hxy⟩, ?_⟩
        change s(π x, π y) = s(a, b)
        simp only [π, hx, hy]
  have hcard_le : (contractGraph G u w huw).edgeFinset.card ≤ (G.edgeFinset.erase s(w, z)).card :=
    (Finset.card_le_card hsub_img).trans Finset.card_image_le
  rw [Finset.card_erase_of_mem he2] at hcard_le
  rw [edgeFinset_card_eq_numEdges] at hcard_le h2
  rw [edgeFinset_card_eq_numEdges] at hcard_le
  exact ⟨by omega, h2⟩

lemma numCol_contractGraph {V : Type} [Fintype V] (G : SimpleGraph V)
    {u w : V} (huw : u ≠ w) (hnadj : ¬ G.Adj u w) :
    numCol (contractGraph G u w huw) =
      ((Finset.univ : Finset (V → Fin 3)).filter (fun t => IsProper3 G t ∧ t u = t w)).card := by
  unfold numCol
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  let π := contractMap u w huw
  refine Nat.card_congr ?_
  refine
    { toFun := fun t =>
        ⟨fun v => t.1 (π v),
          ⟨fun a b hab =>
            t.2 (π a) (π b) ⟨contractMap_ne_of_adj huw hnadj hab, a, b, rfl, rfl, hab⟩,
           by simp only [π, contractMap_u huw, contractMap_w huw]⟩⟩
      invFun := fun t =>
        ⟨fun x => t.1 x.1, by
          rintro a b ⟨_, x, y, hx, hy, hxy⟩
          have hcomp : ∀ v, t.1 (π v).1 = t.1 v := by
            intro v
            by_cases hv : v = w
            · subst hv; simp only [π, contractMap_w huw, t.2.2]
            · simp only [π, contractMap, hv, ↓reduceDIte]
          have ha : t.1 a.1 = t.1 x := by rw [← hx, hcomp x]
          have hb : t.1 b.1 = t.1 y := by rw [← hy, hcomp y]
          change t.1 a.1 ≠ t.1 b.1
          rw [ha, hb]
          exact t.2.1 x y hxy⟩
      left_inv := fun t => by
        apply Subtype.ext
        funext x
        simp only [π, contractMap_val_eq_self huw x]
      right_inv := fun t => by
        apply Subtype.ext
        funext v
        by_cases hv : v = w
        · subst hv; simp only [π, contractMap_w huw, t.2.2]
        · simp only [π, contractMap, hv, ↓reduceDIte] }

lemma numCol_eq_addEdge_add_contract {V : Type} [Fintype V] (G : SimpleGraph V)
    {u w : V} (huw : u ≠ w) (hnadj : ¬ G.Adj u w) :
    numCol G = numCol (addEdgeGraph G u w) + numCol (contractGraph G u w huw) := by
  rw [numCol_eq_filter_card, numCol_addEdgeGraph G huw, numCol_contractGraph G huw hnadj]
  have h1 : (Finset.univ.filter (fun t : V → Fin 3 => IsProper3 G t ∧ t u ≠ t w)) =
      (Finset.univ.filter (IsProper3 G)).filter (fun t => t u ≠ t w) := by
    ext t; simp [and_comm]
  have h2 : (Finset.univ.filter (fun t : V → Fin 3 => IsProper3 G t ∧ t u = t w)) =
      (Finset.univ.filter (IsProper3 G)).filter (fun t => t u = t w) := by
    ext t; simp [and_comm]
  rw [h1, h2]
  exact card_filter_split (Finset.univ.filter (IsProper3 G))
    (fun t => t u ≠ t w) (fun t => t u = t w) (fun t _ => not_not.symm)

lemma six_le_numCol_of_adj {V : Type} [Fintype V] (G : SimpleGraph V)
    (c : V → Fin 3) (hc : IsProper3 G c) {a b : V} (hab : G.Adj a b) :
    6 ≤ numCol G := by
  rw [numCol_eq_filter_card]
  have hcab : c a ≠ c b := hc a b hab
  have hinj : Function.Injective (fun π : Equiv.Perm (Fin 3) => (fun v => π (c v))) := by
    intro π₁ π₂ heq
    have ha : π₁ (c a) = π₂ (c a) := congrFun heq a
    have hb : π₁ (c b) = π₂ (c b) := congrFun heq b
    apply Equiv.ext
    intro x
    by_cases hxa : x = c a
    · exact hxa ▸ ha
    · by_cases hxb : x = c b
      · exact hxb ▸ hb
      · have hne1 : π₁ x ≠ π₁ (c a) := fun h => hxa (π₁.injective h)
        have hne2 : π₁ x ≠ π₁ (c b) := fun h => hxb (π₁.injective h)
        have hne3 : π₂ x ≠ π₂ (c a) := fun h => hxa (π₂.injective h)
        have hne4 : π₂ x ≠ π₂ (c b) := fun h => hxb (π₂.injective h)
        rw [← ha] at hne3
        rw [← hb] at hne4
        have hdist : π₁ (c a) ≠ π₁ (c b) := fun h => hcab (π₁.injective h)
        generalize π₁ (c a) = p1 at hne1 hne3 hdist
        generalize π₁ (c b) = p2 at hne2 hne4 hdist
        generalize π₁ x = y1 at hne1 hne2
        generalize π₂ x = y2 at hne3 hne4
        revert hne1 hne2 hne3 hne4 hdist
        fin_cases p1 <;> fin_cases p2 <;> fin_cases y1 <;> fin_cases y2 <;> decide
  have hsub : (Finset.univ : Finset (Equiv.Perm (Fin 3))).image (fun π v => π (c v)) ⊆
      (Finset.univ : Finset (V → Fin 3)).filter (IsProper3 G) := by
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨π, _, rfl⟩ := ht
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun v w hvw heq => hc v w hvw (π.injective heq)⟩
  have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
  calc 6 = Fintype.card (Equiv.Perm (Fin 3)) := hcard.symm
    _ = ((Finset.univ : Finset (Equiv.Perm (Fin 3))).image (fun π v => π (c v))).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ((Finset.univ : Finset (V → Fin 3)).filter (IsProper3 G)).card := Finset.card_le_card hsub

lemma three_le_numCol_of_nonempty {V : Type} [Fintype V] (G : SimpleGraph V)
    (hne : Nonempty V) (c : V → Fin 3) (hc : IsProper3 G c) :
    3 ≤ numCol G := by
  rw [numCol_eq_filter_card]
  obtain ⟨v₀⟩ := hne
  have hinj : Function.Injective (fun k : Fin 3 => (fun v => c v + k)) := by
    intro k₁ k₂ heq
    have h := congrFun heq v₀
    exact add_left_cancel h
  have hsub : (Finset.univ : Finset (Fin 3)).image (fun k v => c v + k) ⊆
      (Finset.univ : Finset (V → Fin 3)).filter (IsProper3 G) := by
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨k, _, rfl⟩ := ht
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun v w hvw heq => hc v w hvw (add_right_cancel heq)⟩
  calc 3 = Fintype.card (Fin 3) := by decide
    _ = ((Finset.univ : Finset (Fin 3)).image (fun k v => c v + k)).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ((Finset.univ : Finset (V → Fin 3)).filter (IsProper3 G)).card := Finset.card_le_card hsub

lemma connected_coloring_bound :
    ∀ n : ℕ, ∀ (V : Type) [Fintype V], Fintype.card V = n →
      ∀ (G : SimpleGraph V), G.Connected → (∃ c : V → Fin 3, IsProper3 G c) →
        3 * 2 ^ (2 * n) ≤ numCol G * 2 ^ (numEdges G + 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih_n =>
    intro V _ hn G
    have inner : ∀ m : ℕ, ∀ (G : SimpleGraph V),
        Fintype.card (Sym2 V) - numEdges G = m →
        G.Connected → (∃ c : V → Fin 3, IsProper3 G c) →
        3 * 2 ^ (2 * n) ≤ numCol G * 2 ^ (numEdges G + 2) := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih_m =>
        intro G hm hG ⟨c₀, hc₀⟩
        by_cases hcase : 2 * n ≤ numEdges G + 3
        · have hpos : 1 ≤ n := by
            rw [← hn]
            exact Fintype.card_pos_iff.mpr hG.nonempty
          by_cases hn1 : n = 1
          · subst hn1
            have h3 : 3 ≤ numCol G := three_le_numCol_of_nonempty G hG.nonempty c₀ hc₀
            have hpow : 4 ≤ 2 ^ (numEdges G + 2) := by
              calc 4 = 2 ^ 2 := by norm_num
                _ ≤ 2 ^ (numEdges G + 2) := Nat.pow_le_pow_right (by omega) (by omega)
            calc 3 * 2 ^ (2 * 1) = 3 * 4 := by norm_num
              _ ≤ numCol G * 2 ^ (numEdges G + 2) := Nat.mul_le_mul h3 hpow
          · have hn2 : 2 ≤ n := by omega
            have ⟨a, b, hab⟩ : ∃ a b : V, a ≠ b :=
              Fintype.exists_pair_of_one_lt_card (by omega)
            obtain ⟨p⟩ := hG.preconnected a b
            cases p with
            | nil => exact False.elim (hab rfl)
            | cons hay _ =>
              have h6 : 6 ≤ numCol G := six_le_numCol_of_adj G c₀ hc₀ hay
              calc 3 * 2 ^ (2 * n)
                  ≤ 3 * 2 ^ (numEdges G + 3) :=
                    Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by omega) hcase)
                _ = 6 * 2 ^ (numEdges G + 2) := by ring
                _ ≤ numCol G * 2 ^ (numEdges G + 2) := Nat.mul_le_mul_right _ h6
        · have hdense : numEdges G + 4 ≤ 2 * Fintype.card V := by omega
          obtain ⟨u, w, z, huw, hnadj, huz, hzw, ⟨c₁, hc₁, hc₁ne⟩, ⟨c₂, hc₂, hc₂eq⟩⟩ :=
            exists_split_pair G hG c₀ hc₀ hdense
          let G₁ := addEdgeGraph G u w
          let G₂ := contractGraph G u w huw
          have hG₁conn : G₁.Connected := addEdgeGraph_connected hG
          have hG₁col : ∃ c : V → Fin 3, IsProper3 G₁ c := by
            refine ⟨c₁, fun a b hab => ?_⟩
            rcases hab with h | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
            · exact hc₁ a b h
            · exact hc₁ne
            · exact hc₁ne.symm
          have hG₁e : numEdges G₁ = numEdges G + 1 := numEdges_addEdgeGraph G huw hnadj
          have hG₁le : numEdges G₁ ≤ Fintype.card (Sym2 V) := by
            rw [← edgeFinset_card_eq_numEdges]
            exact Finset.card_le_univ _
          have hm₁ : Fintype.card (Sym2 V) - numEdges G₁ < m := by omega
          have hbound₁ : 3 * 2 ^ (2 * n) ≤ numCol G₁ * 2 ^ (numEdges G₁ + 2) :=
            ih_m _ hm₁ G₁ rfl hG₁conn hG₁col
          rw [hG₁e] at hbound₁
          have hG₂conn : G₂.Connected := contractGraph_connected huw hnadj hG
          have hG₂col : ∃ c : {x : V // x ≠ w} → Fin 3, IsProper3 G₂ c := by
            refine ⟨fun x => c₂ x.1, ?_⟩
            rintro a b ⟨_, x, y, hx, hy, hxy⟩
            have hcomp : ∀ v, c₂ (contractMap u w huw v).1 = c₂ v := by
              intro v
              by_cases hv : v = w
              · subst hv; simp [contractMap_w huw, hc₂eq]
              · simp [contractMap, hv]
            have ha : c₂ a.1 = c₂ x := by rw [← hx, hcomp x]
            have hb : c₂ b.1 = c₂ y := by rw [← hy, hcomp y]
            change c₂ a.1 ≠ c₂ b.1
            rw [ha, hb]
            exact hc₂ x y hxy
          have hV₂card : Fintype.card {x : V // x ≠ w} = n - 1 := by
            rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hn]
          have hn2 : 2 ≤ n := by omega
          have hbound₂ : 3 * 2 ^ (2 * (n - 1)) ≤ numCol G₂ * 2 ^ (numEdges G₂ + 2) :=
            ih_n (n - 1) (by omega) {x : V // x ≠ w} hV₂card G₂ hG₂conn hG₂col
          obtain ⟨he₂le, _⟩ := numEdges_contractGraph_le G huw huz hzw
          have he₂le' : numEdges G₂ + 1 ≤ numEdges G := he₂le
          have hbound₂' : 3 * 2 ^ (2 * n) ≤ numCol G₂ * 2 ^ (numEdges G + 3) := by
            have hstep1 : numCol G₂ * 2 ^ (numEdges G₂ + 2) ≤ numCol G₂ * 2 ^ (numEdges G + 1) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
            have hstep2 : 3 * 2 ^ (2 * (n - 1)) ≤ numCol G₂ * 2 ^ (numEdges G + 1) :=
              hbound₂.trans hstep1
            have hstep3 := Nat.mul_le_mul_left 4 hstep2
            have hpow_l : 4 * (3 * 2 ^ (2 * (n - 1))) = 3 * 2 ^ (2 * n) := by
              have h2n : 2 * n = 2 * (n - 1) + 2 := by omega
              rw [h2n, pow_add]
              ring
            have hpow_r : 4 * (numCol G₂ * 2 ^ (numEdges G + 1)) =
                numCol G₂ * 2 ^ (numEdges G + 3) := by
              have h3 : numEdges G + 3 = numEdges G + 1 + 2 := by omega
              rw [h3, pow_add]
              ring
            omega
          have hsum := Nat.add_le_add hbound₁ hbound₂'
          have hsplit : numCol G = numCol G₁ + numCol G₂ :=
            numCol_eq_addEdge_add_contract G huw hnadj
          have hpow13 : 2 ^ (numEdges G + 1 + 2) = 2 * 2 ^ (numEdges G + 2) := by
            rw [show numEdges G + 1 + 2 = numEdges G + 2 + 1 by omega, pow_succ]
            ring
          rw [hpow13] at hsum
          have hfactor : numCol G₁ * (2 * 2 ^ (numEdges G + 2)) +
              numCol G₂ * (2 * 2 ^ (numEdges G + 2)) =
              2 * (numCol G * 2 ^ (numEdges G + 2)) := by
            rw [hsplit]
            ring
          omega
    exact inner (Fintype.card (Sym2 V) - numEdges G) G rfl

lemma induce_closed_connected {V : Type} (G : SimpleGraph V) (v₀ : V) :
    (G.induce {v : V | G.Reachable v₀ v}).Connected :=
  let S : Set V := {v : V | G.Reachable v₀ v}
  { preconnected := fun a b => by
      have lift : ∀ {x y : V} (p : G.Walk x y) (hx : x ∈ S),
          (G.induce S).Reachable ⟨x, hx⟩ ⟨y, hx.trans ⟨p⟩⟩ := by
        intro x y p
        induction p with
        | nil => intro hx; exact SimpleGraph.Reachable.refl _
        | @cons u v w huv q ih =>
          intro hu
          have hv : v ∈ S := hu.trans (SimpleGraph.Adj.reachable huv)
          have h1 : (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
            SimpleGraph.Adj.reachable (show (G.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)
          exact h1.trans (ih hv)
      obtain ⟨pa⟩ := a.2
      obtain ⟨pb⟩ := b.2
      have ha : (G.induce S).Reachable ⟨v₀, SimpleGraph.Reachable.refl v₀⟩ a :=
        lift pa (SimpleGraph.Reachable.refl v₀)
      have hb : (G.induce S).Reachable ⟨v₀, SimpleGraph.Reachable.refl v₀⟩ b :=
        lift pb (SimpleGraph.Reachable.refl v₀)
      exact ha.symm.trans hb
    nonempty := ⟨⟨v₀, SimpleGraph.Reachable.refl v₀⟩⟩ }

lemma closed_split_card {V : Type} [Fintype V] (S : Set V) [Fintype S] [Fintype ↥Sᶜ] :
    Fintype.card V = Fintype.card S + Fintype.card ↥Sᶜ := by
  have h1 : Fintype.card S = Fintype.card {x : V // x ∈ S} := by
    simp only [← Nat.card_eq_fintype_card]
  have h2 : Fintype.card ↥Sᶜ = Fintype.card {x : V // ¬ (x ∈ S)} := by
    simp only [← Nat.card_eq_fintype_card]
    rfl
  rw [h1, h2, Fintype.card_subtype_compl]
  have hle : Fintype.card {x : V // x ∈ S} ≤ Fintype.card V := Fintype.card_subtype_le _
  omega

lemma closed_split_numEdges {V : Type} [Fintype V] (G : SimpleGraph V) (S : Set V)
    (hclosed : ∀ a b, G.Adj a b → (a ∈ S ↔ b ∈ S)) :
    numEdges G = numEdges (G.induce S) + numEdges (G.induce Sᶜ) := by
  rw [numEdges_induce_eq_filter G S, numEdges_induce_eq_filter G Sᶜ,
      ← edgeFinset_card_eq_numEdges G]
  refine card_filter_split G.edgeFinset
    (fun e => ∀ v ∈ e, v ∈ S) (fun e => ∀ v ∈ e, v ∈ Sᶜ) ?_
  intro e he
  rw [SimpleGraph.mem_edgeFinset] at he
  induction e using Sym2.ind with
  | _ a b =>
    have hab := hclosed a b he
    constructor
    · intro h hall
      exact h a (Sym2.mem_mk_left a b) (hall a (Sym2.mem_mk_left a b))
    · intro hnot v hv hvS
      apply hnot
      intro w hw
      rcases Sym2.mem_iff.mp hv with rfl | rfl <;> rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact hvS
      · exact hab.mp hvS
      · exact hab.mpr hvS
      · exact hvS

lemma closed_split_numCol {V : Type} (G : SimpleGraph V) (S : Set V)
    (hclosed : ∀ a b, G.Adj a b → (a ∈ S ↔ b ∈ S)) :
    numCol G = numCol (G.induce S) * numCol (G.induce Sᶜ) := by
  unfold numCol
  rw [← Nat.card_prod]
  refine Nat.card_congr ?_
  refine
    { toFun := fun t =>
        (⟨fun a => t.1 a.1, fun a b hab => t.2 a.1 b.1 hab⟩,
         ⟨fun a => t.1 a.1, fun a b hab => t.2 a.1 b.1 hab⟩)
      invFun := fun p =>
        ⟨fun v => if hv : v ∈ S then p.1.1 ⟨v, hv⟩ else p.2.1 ⟨v, hv⟩, by
          intro a b hab
          have hiff := hclosed a b hab
          by_cases ha : a ∈ S
          · have hb : b ∈ S := hiff.mp ha
            simp only [ha, hb, ↓reduceDIte]
            exact p.1.2 ⟨a, ha⟩ ⟨b, hb⟩ hab
          · have hb : b ∉ S := fun hb => ha (hiff.mpr hb)
            simp only [ha, hb, ↓reduceDIte]
            exact p.2.2 ⟨a, ha⟩ ⟨b, hb⟩ hab⟩
      left_inv := fun t => by
        apply Subtype.ext
        funext v
        by_cases hv : v ∈ S <;> simp [hv]
      right_inv := fun p => by
        apply Prod.ext
        · apply Subtype.ext; funext a; simp [a.2]
        · apply Subtype.ext; funext a; simp [show a.1 ∉ S from a.2] }

lemma connected_sq_bound {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (hcol : ∃ c : V → Fin 3, IsProper3 G c) :
    3 ^ (2 * Fintype.card V) ≤ (numCol G) ^ 2 * 3 ^ (numEdges G) := by
  obtain ⟨c₀, hc₀⟩ := hcol
  by_cases hcase : 2 * Fintype.card V ≤ numEdges G + 2
  · have h3 : 3 ≤ numCol G := three_le_numCol_of_nonempty G hG.nonempty c₀ hc₀
    have h9 : 9 ≤ (numCol G) ^ 2 := by nlinarith
    calc 3 ^ (2 * Fintype.card V)
        ≤ 3 ^ (numEdges G + 2) := Nat.pow_le_pow_right (by omega) hcase
      _ = 9 * 3 ^ (numEdges G) := by rw [pow_add]; ring
      _ ≤ (numCol G) ^ 2 * 3 ^ (numEdges G) := Nat.mul_le_mul_right _ h9
  · let m := 2 * Fintype.card V - (numEdges G + 2)
    have hm : 2 * Fintype.card V = m + (numEdges G + 2) := by omega
    have hcb := connected_coloring_bound (Fintype.card V) V rfl G hG ⟨c₀, hc₀⟩
    rw [hm, pow_add] at hcb
    have hpos : 0 < 2 ^ (numEdges G + 2) := Nat.pow_pos (by omega)
    have h1 : 3 * 2 ^ m ≤ numCol G := by
      have hcb' : (3 * 2 ^ m) * 2 ^ (numEdges G + 2) ≤ numCol G * 2 ^ (numEdges G + 2) := by
        linarith
      exact Nat.le_of_mul_le_mul_right hcb' hpos
    have h2 : 9 * 4 ^ m ≤ (numCol G) ^ 2 := by
      have hsq := Nat.mul_le_mul h1 h1
      have h4 : (3 * 2 ^ m) * (3 * 2 ^ m) = 9 * 4 ^ m := by
        calc (3 * 2 ^ m) * (3 * 2 ^ m) = 9 * (2 ^ m * 2 ^ m) := by ring
          _ = 9 * (2 * 2) ^ m := by rw [mul_pow]
          _ = 9 * 4 ^ m := by norm_num
      linarith
    have h3 : 9 * 3 ^ m ≤ (numCol G) ^ 2 :=
      (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left (by omega) m)).trans h2
    calc 3 ^ (2 * Fintype.card V)
        = 3 ^ (m + (numEdges G + 2)) := by rw [hm]
      _ = (9 * 3 ^ m) * 3 ^ (numEdges G) := by
          rw [pow_add, pow_add]
          ring
      _ ≤ (numCol G) ^ 2 * 3 ^ (numEdges G) := Nat.mul_le_mul_right _ h3

lemma general_coloring_sq_bound :
    ∀ n : ℕ, ∀ (V : Type) [Fintype V], Fintype.card V = n →
      ∀ (G : SimpleGraph V), (∃ c : V → Fin 3, IsProper3 G c) →
        3 ^ (2 * n) ≤ (numCol G) ^ 2 * 3 ^ (numEdges G) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ hn G ⟨c₀, hc₀⟩
    by_cases hn0 : n = 0
    · subst hn0
      have h1 : 1 ≤ numCol G := by
        rw [numCol_eq_filter_card]
        exact Finset.card_pos.mpr ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₀⟩⟩
      have hsq : 1 ≤ (numCol G) ^ 2 := by nlinarith
      have hp : 1 ≤ 3 ^ (numEdges G) := Nat.one_le_pow _ _ (by omega)
      calc 3 ^ (2 * 0) = 1 := by norm_num
        _ ≤ (numCol G) ^ 2 * 3 ^ (numEdges G) := Nat.mul_le_mul hsq hp
    · have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨v₀⟩ := hne
      let S : Set V := {v : V | G.Reachable v₀ v}
      have hclosed : ∀ a b, G.Adj a b → (a ∈ S ↔ b ∈ S) := by
        intro a b hab
        exact ⟨fun ha => ha.trans (SimpleGraph.Adj.reachable hab),
               fun hb => hb.trans (SimpleGraph.Adj.reachable hab.symm)⟩
      have hSconn : (G.induce S).Connected := induce_closed_connected G v₀
      have hScol : ∃ c : S → Fin 3, IsProper3 (G.induce S) c :=
        ⟨fun a => c₀ a.1, fun a b hab => hc₀ a.1 b.1 hab⟩
      have hRcol : ∃ c : ↥Sᶜ → Fin 3, IsProper3 (G.induce Sᶜ) c :=
        ⟨fun a => c₀ a.1, fun a b hab => hc₀ a.1 b.1 hab⟩
      have hcard_split : n = Fintype.card S + Fintype.card ↥Sᶜ := by
        rw [← hn]
        exact closed_split_card S
      have hSpos : 1 ≤ Fintype.card S :=
        Fintype.card_pos_iff.mpr ⟨⟨v₀, SimpleGraph.Reachable.refl v₀⟩⟩
      have hRlt : Fintype.card ↥Sᶜ < n := by omega
      have hSbound := connected_sq_bound (G.induce S) hSconn hScol
      have hRbound := ih (Fintype.card ↥Sᶜ) hRlt ↥Sᶜ rfl (G.induce Sᶜ) hRcol
      have hedg := closed_split_numEdges G S hclosed
      have hcol := closed_split_numCol G S hclosed
      have hmul := Nat.mul_le_mul hSbound hRbound
      have hlhs : 3 ^ (2 * Fintype.card S) * 3 ^ (2 * Fintype.card ↥Sᶜ) = 3 ^ (2 * n) := by
        rw [← pow_add, hcard_split]
        ring_nf
      have hrhs : ((numCol (G.induce S)) ^ 2 * 3 ^ (numEdges (G.induce S))) *
          ((numCol (G.induce Sᶜ)) ^ 2 * 3 ^ (numEdges (G.induce Sᶜ))) =
          (numCol G) ^ 2 * 3 ^ (numEdges G) := by
        rw [hcol, hedg, mul_pow, pow_add]
        ring
      linarith

lemma numCol_eq_six_mul_fiber {I V : Type}
    (G : SimpleGraph V) (ι : I → V) (x : I → Fin 3) (hx : Function.Surjective x)
    (horbit : ∀ t : V → Fin 3, IsProper3 G t →
      ∃ π : Equiv.Perm (Fin 3), ∀ i, t (ι i) = π (x i)) :
    numCol G =
      6 * Nat.card {t : V → Fin 3 // IsProper3 G t ∧ ∀ i, t (ι i) = x i} := by
  unfold numCol
  have h6 : 6 = Nat.card (Equiv.Perm (Fin 3)) := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [h6, ← Nat.card_prod]
  refine Nat.card_congr ?_
  refine
    { toFun := fun t =>
        let π := (horbit t.1 t.2).choose
        (π, ⟨fun v => π.symm (t.1 v),
          ⟨fun v w hvw heq => t.2 v w hvw (π.symm.injective heq),
           fun i => by
             have hπ := (horbit t.1 t.2).choose_spec i
             change π.symm (t.1 (ι i)) = x i
             rw [hπ, Equiv.symm_apply_apply]⟩⟩)
      invFun := fun p =>
        ⟨fun v => p.1 (p.2.1 v),
         fun v w hvw heq => p.2.2.1 v w hvw (p.1.injective heq)⟩
      left_inv := fun t => by
        apply Subtype.ext
        funext v
        dsimp only
        exact Equiv.apply_symm_apply (horbit t.1 t.2).choose (t.1 v)
      right_inv := fun p => by
        obtain ⟨π, ⟨t, ht1, ht2⟩⟩ := p
        have hπ_eq : (horbit (fun v => π (t v))
            (fun v w hvw heq => ht1 v w hvw (π.injective heq))).choose = π := by
          apply Equiv.ext
          intro c
          obtain ⟨i, rfl⟩ := hx c
          have hspec := (horbit (fun v => π (t v))
            (fun v w hvw heq => ht1 v w hvw (π.injective heq))).choose_spec i
          rw [ht2 i] at hspec
          exact hspec.symm
        apply Prod.ext
        · exact hπ_eq
        · apply Subtype.ext
          funext v
          dsimp only
          rw [hπ_eq, Equiv.symm_apply_apply] }

lemma induce_degree_le {V : Type} [Fintype V] (G : SimpleGraph V) (S : Set V)
    [Fintype S] [DecidableRel G.Adj] [DecidableRel (G.induce S).Adj] (a : S) :
    (G.induce S).degree a ≤ G.degree a.1 := by
  simp only [SimpleGraph.degree]
  have hsub : ((G.induce S).neighborFinset a).image Subtype.val ⊆ G.neighborFinset a.1 := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨b, hb, rfl⟩ := hv
    rw [SimpleGraph.mem_neighborFinset] at hb ⊢
    exact hb
  calc ((G.induce S).neighborFinset a).card
      = (((G.induce S).neighborFinset a).image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (G.neighborFinset a.1).card := Finset.card_le_card hsub

lemma nat_pow_le_of_mul_pow_le {a b k m : ℕ} (hb : 0 < b) (h1 : 1 ≤ a)
    (h : b ^ m ≤ a * b ^ k) : b ^ (m - k) ≤ a := by
  by_cases hmk : m ≤ k
  · rw [Nat.sub_eq_zero_of_le hmk, pow_zero]
    exact h1
  · have hsum : m = (m - k) + k := by omega
    rw [hsum, pow_add] at h
    exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos hb)

lemma filter_univ_card_eq_nat_card {α : Type} {i : Fintype α} {p : α → Prop} {d : DecidablePred p} :
    (@Finset.filter α p d (@Finset.univ α i)).card = Nat.card {a : α // p a} := by
  let _ := i
  let _ := d
  rw [← Fintype.card_subtype, Nat.card_eq_fintype_card]

lemma degree_eq_nat_card {V : Type} (G : SimpleGraph V) (v : V) {i : Fintype (G.neighborSet v)} :
    @SimpleGraph.degree V G v i = Nat.card (G.neighborSet v) := by
  let _ := i
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card, Nat.card_eq_fintype_card]

lemma edgeFinset_card_eq_numEdges_imp {V : Type} (G : SimpleGraph V) {i : Fintype G.edgeSet} :
    (@SimpleGraph.edgeFinset V G i).card = numEdges G := by
  let _ := i
  exact edgeFinset_card_eq_numEdges G

lemma main_proof (n : ℕ) (hn : 3 ≤ n) (x : Fin n → Fin 3) (hx : Function.Surjective x)
    (h : ℕ) (T : SimpleGraph (Fin n ⊕ Fin h))
    (horbit : ∀ y : Fin n → Fin 3,
      0 < Nat.card {t : (Fin n ⊕ Fin h) → Fin 3 // IsProper3 T t ∧ ∀ i, t (Sum.inl i) = y i} ↔
      ∃ π : Equiv.Perm (Fin 3), ∀ i, y i = π (x i)) :
    let d := 2 * (n + h) - (numEdges T + 3)
    let N := Nat.card {t : (Fin n ⊕ Fin h) → Fin 3 // IsProper3 T t ∧ ∀ i, t (Sum.inl i) = x i}
    3 ^ d ≤ N ^ 2 ∧ (T.Connected → 2 ^ d ≤ N) ∧
    ((∀ v, Nat.card (T.neighborSet v) ≤ 4) →
      (∀ i : Fin n, Nat.card (T.neighborSet (Sum.inl i)) ≤ 2) → 2 ^ (n - 3) ≤ N) := by
  dsimp only
  let I := Fin n
  let C := Fin 3
  let V := I ⊕ Fin h
  let N := Nat.card {t : V → C // IsProper3 T t ∧ ∀ i, t (Sum.inl i) = x i}
  have hNpos : 0 < N := (horbit x).mpr ⟨Equiv.refl C, fun _ => rfl⟩
  have hN1 : 1 ≤ N := hNpos
  have hne_t₀ : Nonempty {t : V → C // IsProper3 T t ∧ ∀ i, t (Sum.inl i) = x i} :=
    Nat.card_pos_iff.mp hNpos |>.1
  obtain ⟨⟨t₀, ht₀⟩⟩ := hne_t₀
  have horb_all : ∀ t : V → C, IsProper3 T t →
      ∃ π : Equiv.Perm C, ∀ i, t (Sum.inl i) = π (x i) := by
    intro t ht
    let y : I → C := fun i => t (Sum.inl i)
    have hypos : 0 < Nat.card {s : V → C // IsProper3 T s ∧ ∀ i, s (Sum.inl i) = y i} := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_pos_iff.mpr ⟨⟨t, ht, fun _ => rfl⟩⟩
    exact (horbit y).mp hypos
  have hnumT : numCol T = 6 * N := numCol_eq_six_mul_fiber T Sum.inl x hx horb_all
  have hcardV : Fintype.card V = n + h := by
    simp only [V, I, Fintype.card_sum, Fintype.card_fin]
  have hpart2 : T.Connected → 2 ^ (2 * (n + h) - (numEdges T + 3)) ≤ N := by
    intro hconn
    have hcb := connected_coloring_bound (n + h) V hcardV T hconn ⟨t₀, ht₀.1⟩
    rw [hnumT] at hcb
    have hmul : 2 ^ (2 * (n + h)) ≤ N * 2 ^ (numEdges T + 3) := by
      have h1 : 3 * 2 ^ (2 * (n + h)) ≤ 3 * (N * 2 ^ (numEdges T + 3)) := by
        calc 3 * 2 ^ (2 * (n + h))
            ≤ 6 * N * 2 ^ (numEdges T + 2) := hcb
          _ = 3 * (N * (2 * 2 ^ (numEdges T + 2))) := by ring
          _ = 3 * (N * 2 ^ (numEdges T + 3)) := by
              rw [show numEdges T + 3 = numEdges T + 2 + 1 by omega, pow_succ]
              ring
      omega
    exact nat_pow_le_of_mul_pow_le (by omega) hN1 hmul
  let i₀ : I := ⟨0, by omega⟩
  have hall_reach : ∀ i : I, T.Reachable (Sum.inl i₀) (Sum.inl i) := by
    intro i
    by_contra hnot
    let S₀ : Set V := {v : V | T.Reachable (Sum.inl i₀) v}
    have hclosed : ∀ a b, T.Adj a b → (a ∈ S₀ ↔ b ∈ S₀) := fun a b hab =>
      ⟨fun ha => ha.trans (SimpleGraph.Adj.reachable hab),
       fun hb => hb.trans (SimpleGraph.Adj.reachable hab.symm)⟩
    by_cases hxi : x i₀ = x i
    · let π : Equiv.Perm C := Equiv.addRight (1 : Fin 3)
      let t₁ : V → C := fun v => if v ∈ S₀ then π (t₀ v) else t₀ v
      have ht₁ : IsProper3 T t₁ := by
        intro a b hab
        have hiff := hclosed a b hab
        by_cases ha : a ∈ S₀
        · have hb : b ∈ S₀ := hiff.mp ha
          simp only [t₁, ha, hb, ↓reduceIte]
          exact fun heq => ht₀.1 a b hab (π.injective heq)
        · have hb : b ∉ S₀ := fun hb => ha (hiff.mpr hb)
          simp only [t₁, ha, hb, ↓reduceIte]
          exact ht₀.1 a b hab
      obtain ⟨σ, hσ⟩ := horb_all t₁ ht₁
      have h0 : t₁ (Sum.inl i₀) = π (x i₀) := by
        have hmem : Sum.inl i₀ ∈ S₀ := SimpleGraph.Reachable.refl _
        simp only [t₁, hmem, ↓reduceIte, ht₀.2 i₀]
      have hi : t₁ (Sum.inl i) = x i := by
        simp only [t₁, show Sum.inl i ∉ S₀ from hnot, ↓reduceIte, ht₀.2 i]
      have heq1 : π (x i₀) = σ (x i₀) := h0.symm.trans (hσ i₀)
      have heq2 : x i = σ (x i) := hi.symm.trans (hσ i)
      have heq3 : π (x i₀) = x i₀ :=
        calc π (x i₀) = σ (x i₀) := heq1
          _ = σ (x i) := by rw [hxi]
          _ = x i := heq2.symm
          _ = x i₀ := hxi.symm
      have hne : π (x i₀) ≠ x i₀ := by
        simp only [π, Equiv.coe_addRight]
        generalize x i₀ = c
        fin_cases c <;> decide
      exact hne heq3
    · let π : Equiv.Perm C := Equiv.swap (x i₀) (x i)
      let t₁ : V → C := fun v => if v ∈ S₀ then π (t₀ v) else t₀ v
      have ht₁ : IsProper3 T t₁ := by
        intro a b hab
        have hiff := hclosed a b hab
        by_cases ha : a ∈ S₀
        · have hb : b ∈ S₀ := hiff.mp ha
          simp only [t₁, ha, hb, ↓reduceIte]
          exact fun heq => ht₀.1 a b hab (π.injective heq)
        · have hb : b ∉ S₀ := fun hb => ha (hiff.mpr hb)
          simp only [t₁, ha, hb, ↓reduceIte]
          exact ht₀.1 a b hab
      obtain ⟨σ, hσ⟩ := horb_all t₁ ht₁
      have h0 : t₁ (Sum.inl i₀) = x i := by
        have hmem : Sum.inl i₀ ∈ S₀ := SimpleGraph.Reachable.refl _
        simp only [t₁, hmem, ↓reduceIte, ht₀.2 i₀, π, Equiv.swap_apply_left]
      have hi : t₁ (Sum.inl i) = x i := by
        simp only [t₁, show Sum.inl i ∉ S₀ from hnot, ↓reduceIte, ht₀.2 i]
      have hsame : σ (x i₀) = σ (x i) := by
        rw [← hσ i₀, ← hσ i, h0, hi]
      exact hxi (σ.injective hsame)
  let S₀ : Set V := {v : V | T.Reachable (Sum.inl i₀) v}
  have hclosed : ∀ a b, T.Adj a b → (a ∈ S₀ ↔ b ∈ S₀) := fun a b hab =>
    ⟨fun ha => ha.trans (SimpleGraph.Adj.reachable hab),
     fun hb => hb.trans (SimpleGraph.Adj.reachable hab.symm)⟩
  let T₀ := T.induce S₀
  let Trest := T.induce S₀ᶜ
  let inl₀ : I → S₀ := fun i => ⟨Sum.inl i, hall_reach i⟩
  have hT₀conn : T₀.Connected := induce_closed_connected T (Sum.inl i₀)
  have hT₀col : ∃ c : S₀ → C, IsProper3 T₀ c :=
    ⟨fun a => t₀ a.1, fun a b hab => ht₀.1 a.1 b.1 hab⟩
  have hTrest_col : ∃ c : ↥S₀ᶜ → C, IsProper3 Trest c :=
    ⟨fun a => t₀ a.1, fun a b hab => ht₀.1 a.1 b.1 hab⟩
  have horb₀ : ∀ t : S₀ → C, IsProper3 T₀ t →
      ∃ π : Equiv.Perm C, ∀ i, t (inl₀ i) = π (x i) := by
    intro t ht
    let t' : V → C := fun v => if hv : v ∈ S₀ then t ⟨v, hv⟩ else t₀ v
    have ht' : IsProper3 T t' := by
      intro a b hab
      have hiff := hclosed a b hab
      by_cases ha : a ∈ S₀
      · have hb : b ∈ S₀ := hiff.mp ha
        simp only [t', ha, hb, ↓reduceDIte]
        exact ht ⟨a, ha⟩ ⟨b, hb⟩ hab
      · have hb : b ∉ S₀ := fun hb => ha (hiff.mpr hb)
        simp only [t', ha, hb, ↓reduceDIte]
        exact ht₀.1 a b hab
    obtain ⟨π, hπ⟩ := horb_all t' ht'
    refine ⟨π, fun i => ?_⟩
    have hi := hπ i
    have hmem : Sum.inl i ∈ S₀ := hall_reach i
    simp only [t', hmem, ↓reduceDIte] at hi
    exact hi
  let N₀ := Nat.card {t : S₀ → C // IsProper3 T₀ t ∧ ∀ i, t (inl₀ i) = x i}
  have hN₀1 : 1 ≤ N₀ := by
    change 0 < Nat.card {t : S₀ → C // IsProper3 T₀ t ∧ ∀ i, t (inl₀ i) = x i}
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨⟨fun a => t₀ a.1, fun a b hab => ht₀.1 a.1 b.1 hab, fun i => ht₀.2 i⟩⟩
  have hnumT₀ : numCol T₀ = 6 * N₀ := numCol_eq_six_mul_fiber T₀ inl₀ x hx horb₀
  have hcol_split := closed_split_numCol T S₀ hclosed
  have hN_split : N = N₀ * numCol Trest := by
    have h1 : 6 * N = 6 * (N₀ * numCol Trest) := by
      calc 6 * N = numCol T := hnumT.symm
        _ = numCol T₀ * numCol Trest := hcol_split
        _ = 6 * N₀ * numCol Trest := by rw [hnumT₀]
        _ = 6 * (N₀ * numCol Trest) := by ring
    omega
  have hcard_split : n + h = Fintype.card S₀ + Fintype.card ↥S₀ᶜ := by
    rw [← hcardV]
    exact closed_split_card S₀
  have hedge_split : numEdges T = numEdges T₀ + numEdges Trest :=
    closed_split_numEdges T S₀ hclosed
  have hT₀bound : 2 ^ (2 * Fintype.card S₀) ≤ N₀ * 2 ^ (numEdges T₀ + 3) := by
    have hcb := connected_coloring_bound (Fintype.card S₀) S₀ rfl T₀ hT₀conn hT₀col
    rw [hnumT₀] at hcb
    have h1 : 3 * 2 ^ (2 * Fintype.card S₀) ≤ 3 * (N₀ * 2 ^ (numEdges T₀ + 3)) := by
      calc 3 * 2 ^ (2 * Fintype.card S₀)
          ≤ 6 * N₀ * 2 ^ (numEdges T₀ + 2) := hcb
        _ = 3 * (N₀ * (2 * 2 ^ (numEdges T₀ + 2))) := by ring
        _ = 3 * (N₀ * 2 ^ (numEdges T₀ + 3)) := by
            rw [show numEdges T₀ + 3 = numEdges T₀ + 2 + 1 by omega, pow_succ]
            ring
    omega
  have hpart1 : 3 ^ (2 * (n + h) - (numEdges T + 3)) ≤ N ^ 2 := by
    have hT₀sq : 3 ^ (2 * Fintype.card S₀) ≤ N₀ ^ 2 * 3 ^ (numEdges T₀ + 3) := by
      by_cases hcase : 2 * Fintype.card S₀ ≤ numEdges T₀ + 3
      · have hsq1 : 1 ≤ N₀ ^ 2 := by nlinarith
        calc 3 ^ (2 * Fintype.card S₀)
            ≤ 3 ^ (numEdges T₀ + 3) := Nat.pow_le_pow_right (by omega) hcase
          _ = 1 * 3 ^ (numEdges T₀ + 3) := by ring
          _ ≤ N₀ ^ 2 * 3 ^ (numEdges T₀ + 3) := Nat.mul_le_mul_right _ hsq1
      · let m := 2 * Fintype.card S₀ - (numEdges T₀ + 3)
        have hm : 2 * Fintype.card S₀ = m + (numEdges T₀ + 3) := by omega
        have h2m : 2 ^ m ≤ N₀ := nat_pow_le_of_mul_pow_le (by omega) hN₀1 hT₀bound
        have h4m : 4 ^ m ≤ N₀ ^ 2 := by
          have hsq := Nat.mul_le_mul h2m h2m
          have h4 : 2 ^ m * 2 ^ m = 4 ^ m := by
            rw [← mul_pow]
            norm_num
          linarith
        have h3m : 3 ^ m ≤ N₀ ^ 2 := (Nat.pow_le_pow_left (by omega) m).trans h4m
        calc 3 ^ (2 * Fintype.card S₀)
            = 3 ^ (m + (numEdges T₀ + 3)) := by rw [hm]
          _ = 3 ^ m * 3 ^ (numEdges T₀ + 3) := by rw [pow_add]
          _ ≤ N₀ ^ 2 * 3 ^ (numEdges T₀ + 3) := Nat.mul_le_mul_right _ h3m
    have hRsq := general_coloring_sq_bound (Fintype.card ↥S₀ᶜ) ↥S₀ᶜ rfl Trest hTrest_col
    have hmul := Nat.mul_le_mul hT₀sq hRsq
    have hlhs : 3 ^ (2 * Fintype.card S₀) * 3 ^ (2 * Fintype.card ↥S₀ᶜ) = 3 ^ (2 * (n + h)) := by
      rw [← pow_add, hcard_split]
      ring_nf
    have hrhs : (N₀ ^ 2 * 3 ^ (numEdges T₀ + 3)) * ((numCol Trest) ^ 2 * 3 ^ (numEdges Trest)) =
        N ^ 2 * 3 ^ (numEdges T + 3) := by
      rw [hN_split, hedge_split, mul_pow]
      have hpow : 3 ^ (numEdges T₀ + 3) * 3 ^ (numEdges Trest) =
          3 ^ (numEdges T₀ + numEdges Trest + 3) := by
        rw [← pow_add]
        congr 1
        omega
      calc (N₀ ^ 2 * 3 ^ (numEdges T₀ + 3)) * ((numCol Trest) ^ 2 * 3 ^ (numEdges Trest))
          = (N₀ ^ 2 * (numCol Trest) ^ 2) * (3 ^ (numEdges T₀ + 3) * 3 ^ (numEdges Trest)) := by ring
        _ = (N₀ ^ 2 * (numCol Trest) ^ 2) * 3 ^ (numEdges T₀ + numEdges Trest + 3) := by rw [hpow]
    have hfinal : 3 ^ (2 * (n + h)) ≤ N ^ 2 * 3 ^ (numEdges T + 3) := by linarith
    have hNsq1 : 1 ≤ N ^ 2 := by nlinarith
    exact nat_pow_le_of_mul_pow_le (by omega) hNsq1 hfinal
  have hpart3 : (∀ v, Nat.card (T.neighborSet v) ≤ 4) →
      (∀ i : I, Nat.card (T.neighborSet (Sum.inl i)) ≤ 2) → 2 ^ (n - 3) ≤ N := by
    intro hdeg4 hdeg2
    have hdeg4' : ∀ v, T.degree v ≤ 4 := fun v => by rw [degree_eq_nat_card]; exact hdeg4 v
    have hdeg2' : ∀ i : I, T.degree (Sum.inl i) ≤ 2 := fun i => by
      rw [degree_eq_nat_card]; exact hdeg2 i
    have hTrest_pos : 1 ≤ numCol Trest := by
      change 0 < Nat.card {c : ↥S₀ᶜ → Fin 3 // IsProper3 Trest c}
      rw [Nat.card_eq_fintype_card]
      obtain ⟨c, hc⟩ := hTrest_col
      exact Fintype.card_pos_iff.mpr ⟨⟨c, hc⟩⟩
    have hN₀leN : N₀ ≤ N := by
      rw [hN_split]
      exact Nat.le_mul_of_pos_right N₀ hTrest_pos
    have hhandshake : ∑ v : S₀, T₀.degree v = 2 * numEdges T₀ := by
      rw [SimpleGraph.sum_degrees_eq_twice_card_edges T₀, edgeFinset_card_eq_numEdges]
    let imgI : Finset S₀ := Finset.univ.image inl₀
    have hinj : Function.Injective inl₀ := by
      intro i j hij
      have hval : (inl₀ i).1 = (inl₀ j).1 := congrArg Subtype.val hij
      exact Sum.inl.inj hval
    have himgCard : imgI.card = n := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hnle : n ≤ Fintype.card S₀ :=
      calc n = imgI.card := himgCard.symm
        _ ≤ Fintype.card S₀ := Finset.card_le_univ imgI
    have hsum_split : ∑ v : S₀, T₀.degree v =
        (∑ v ∈ imgI, T₀.degree v) + ∑ v ∈ Finset.univ \ imgI, T₀.degree v := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1
      ext v
      simp
    have hsum1 : ∑ v ∈ imgI, T₀.degree v ≤ 2 * n := by
      have hle : ∑ v ∈ imgI, T₀.degree v ≤ ∑ _v ∈ imgI, 2 := by
        refine Finset.sum_le_sum ?_
        intro v hv
        rw [Finset.mem_image] at hv
        obtain ⟨i, _, rfl⟩ := hv
        exact (induce_degree_le T S₀ (inl₀ i)).trans (hdeg2' i)
      simpa only [Finset.sum_const, himgCard, smul_eq_mul, mul_comm] using hle
    have hsum2 : ∑ v ∈ Finset.univ \ imgI, T₀.degree v ≤ 4 * (Fintype.card S₀ - n) := by
      have hle : ∑ v ∈ Finset.univ \ imgI, T₀.degree v ≤ ∑ _v ∈ Finset.univ \ imgI, 4 := by
        refine Finset.sum_le_sum ?_
        intro v _
        exact (induce_degree_le T S₀ v).trans (hdeg4' v.1)
      have hcard2 : (Finset.univ \ imgI).card = Fintype.card S₀ - n := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, himgCard]
      simpa only [Finset.sum_const, hcard2, smul_eq_mul, mul_comm] using hle
    have hexp : n - 3 ≤ 2 * Fintype.card S₀ - (numEdges T₀ + 3) := by
      omega
    have h2le : 2 ^ (2 * Fintype.card S₀ - (numEdges T₀ + 3)) ≤ N₀ :=
      nat_pow_le_of_mul_pow_le (by omega) hN₀1 hT₀bound
    exact (Nat.pow_le_pow_right (by omega) hexp).trans (h2le.trans hN₀leN)
  exact ⟨hpart1, hpart2, hpart3⟩

end PEqualNP.Outside.L_meta_61205

theorem PEqualNP.Outside.L_meta_61205 : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ n : ℕ, 3 ≤ n →
    let I := Fin n
    let C := Fin 3
    ∀ x : I → C, Function.Surjective x →
      let orbit := fun y : I → C => ∃ π : Equiv.Perm C, ∀ i, y i = π (x i)
      let count := fun (h : ℕ) (T : SimpleGraph (I ⊕ Fin h)) (y : I → C) =>
        ((Finset.univ : Finset ((I ⊕ Fin h) → C)).filter (fun t =>
          (∀ v w, T.Adj v w → t v ≠ t w) ∧ ∀ i, t (Sum.inl i) = y i)).card
      ∀ (h : ℕ) (T : SimpleGraph (I ⊕ Fin h)), (∀ y, 0 < count h T y ↔ orbit y) →
        let d := 2*(n+h)-(T.edgeFinset.card+3)
        3^d ≤ (count h T x)^2 ∧ (T.Connected → 2^d ≤ count h T x) ∧
        ((∀ v, T.degree v ≤ 4) → (∀ i : I, T.degree (Sum.inl i) ≤ 2) →
          2^(n-3) ≤ count h T x)
  ) := by
  dsimp only
  intro n hn x hx h T horbit
  have horbit' : ∀ y : Fin n → Fin 3,
      0 < Nat.card {t : (Fin n ⊕ Fin h) → Fin 3 //
        PEqualNP.Outside.L_meta_61205.IsProper3 T t ∧ ∀ i, t (Sum.inl i) = y i} ↔
      ∃ π : Equiv.Perm (Fin 3), ∀ i, y i = π (x i) := by
    intro y
    have hy := horbit y
    rw [PEqualNP.Outside.L_meta_61205.filter_univ_card_eq_nat_card] at hy
    exact hy
  have hmain := PEqualNP.Outside.L_meta_61205.main_proof n hn x hx h T horbit'
  rw [PEqualNP.Outside.L_meta_61205.filter_univ_card_eq_nat_card,
      PEqualNP.Outside.L_meta_61205.edgeFinset_card_eq_numEdges_imp]
  refine ⟨hmain.1, hmain.2.1, ?_⟩
  intro hdeg4 hdeg2
  refine hmain.2.2 (fun v => ?_) (fun i => ?_)
  · have hv := hdeg4 v
    rw [PEqualNP.Outside.L_meta_61205.degree_eq_nat_card] at hv
    exact hv
  · have hi := hdeg2 i
    rw [PEqualNP.Outside.L_meta_61205.degree_eq_nat_card] at hi
    exact hi
