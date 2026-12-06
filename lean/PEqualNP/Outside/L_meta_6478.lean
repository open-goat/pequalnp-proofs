import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_6478

def ren (n m : ℕ) (σ : ℕ → ℕ) (w : ℕ) : ℕ := if w < n then σ w else w - n + m

def renG (n m : ℕ) (σ : ℕ → ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map (ren n m σ)⟩

def renC (n m : ℕ) (σ : ℕ → ℕ) (C : Circuit) : Circuit :=
  ⟨C.gates.map (renG n m σ), ren n m σ C.output⟩

theorem getD_append_lt' (l : List Bool) (b : Bool) (i : ℕ) (h : i < l.length) :
    (l ++ [b]).getD i false = l.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_eq' (l : List Bool) (b : Bool) :
    (l ++ [b]).getD l.length false = b := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_append_gt' (l : List Bool) (b : Bool) (i : ℕ) (h : l.length < i) :
    (l ++ [b]).getD i false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
  rfl

theorem getD_ge' (l : List Bool) (i : ℕ) (h : l.length ≤ i) : l.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

def Inv (n m : ℕ) (σ : ℕ → ℕ) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧ m ≤ W'.length ∧
    ∀ w, W'.getD (ren n m σ w) false = W.getD w false

theorem inv_step (n m : ℕ) (σ : ℕ → ℕ) (hσ : ∀ i, i < n → σ i < m) (W W' : List Bool)
    (h : Inv n m σ W W') (g : Gate) :
    Inv n m σ (W ++ [g.op.eval (g.inputs.map fun i => W.getD i false)])
      (W' ++ [(renG n m σ g).op.eval ((renG n m σ g).inputs.map fun i => W'.getD i false)]) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hv : (renG n m σ g).op.eval ((renG n m σ g).inputs.map fun i => W'.getD i false) =
      g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [renG, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    exact h4 i
  rw [hv]
  refine ⟨by simp; omega, by simp; omega, by simp; omega, ?_⟩
  intro w
  by_cases hw : w < n
  · have hr : ren n m σ w = σ w := by simp [ren, hw]
    rw [hr, getD_append_lt' _ _ _ (by have := hσ w hw; omega),
      getD_append_lt' _ _ _ (by omega)]
    have := h4 w
    rw [hr] at this
    exact this
  · have hr : ren n m σ w = w - n + m := by simp [ren, hw]
    rcases Nat.lt_trichotomy w W.length with hl | he | hg
    · rw [hr, getD_append_lt' _ _ _ (by omega), getD_append_lt' _ _ _ hl]
      have := h4 w
      rw [hr] at this
      exact this
    · subst he
      rw [hr, show W.length - n + m = W'.length by omega, getD_append_eq', getD_append_eq']
    · rw [hr, getD_append_gt' _ _ _ (by omega), getD_append_gt' _ _ _ hg]

theorem inv_fold (n m : ℕ) (σ : ℕ → ℕ) (hσ : ∀ i, i < n → σ i < m) :
    ∀ (gs : List Gate) (W W' : List Bool), Inv n m σ W W' →
      Inv n m σ (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) W)
        ((gs.map (renG n m σ)).foldl
          (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) W')
  | [], W, W', h => h
  | g :: gs, W, W', h => by
    simp only [List.foldl_cons, List.map_cons]
    exact inv_fold n m σ hσ gs _ _ (inv_step n m σ hσ W W' h g)

theorem renC_eval (n m : ℕ) (σ : ℕ → ℕ) (hσ : ∀ i, i < n → σ i < m) (C : Circuit)
    (x x' : List Bool) (hx : x.length = n) (hx' : x'.length = m)
    (hxx : ∀ i, i < n → x'.getD (σ i) false = x.getD i false) :
    (renC n m σ C).eval x' = C.eval x := by
  have h0 : Inv n m σ x x' := by
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro w
    by_cases hw : w < n
    · simp only [ren, hw, if_true]; exact hxx w hw
    · simp only [ren, hw, if_false]
      rw [getD_ge' _ _ (by omega), getD_ge' _ _ (by omega)]
  have := (inv_fold n m σ hσ C.gates x x' h0).2.2.2 C.output
  exact this

theorem renC_fanInTwo (n m : ℕ) (σ : ℕ → ℕ) (C : Circuit) (h : FanInTwo C) :
    FanInTwo (renC n m σ C) := by
  intro g hg
  simp only [renC, List.mem_map] at hg
  obtain ⟨g0, hg0, rfl⟩ := hg
  have := h g0 hg0
  simpa [renG] using this

theorem renC_size (n m : ℕ) (σ : ℕ → ℕ) (C : Circuit) : (renC n m σ C).size = C.size := by
  simp [renC, Circuit.size]

theorem transfer {n m : ℕ} (e : Fin m ↪ Fin n) (j0 : Fin m)
    (f : (Fin n → Bool) → Bool) (g : (Fin m → Bool) → Bool)
    (hfg : ∀ x : Fin n → Bool, f x = g (x ∘ e)) (s : ℕ) (h : HasCircuitSize n f s) :
    HasCircuitSize m g s := by
  classical
  obtain ⟨C, hC, hs, hev⟩ := h
  let inv : Fin n → Fin m := fun i => if hi : ∃ j, e j = i then hi.choose else j0
  have inv_e : ∀ j, inv (e j) = j := by
    intro j
    have hi : ∃ j', e j' = e j := ⟨j, rfl⟩
    simp only [inv, dif_pos hi]
    exact e.injective hi.choose_spec
  let σ : ℕ → ℕ := fun i => if hi : i < n then (inv ⟨i, hi⟩).val else 0
  have hσ : ∀ i, i < n → σ i < m := by
    intro i hi; simp only [σ, dif_pos hi]; exact (inv ⟨i, hi⟩).isLt
  refine ⟨renC n m σ C, renC_fanInTwo n m σ C hC, by rw [renC_size]; exact hs, ?_⟩
  intro y
  let x : Fin n → Bool := fun i => y (inv i)
  have hxe : x ∘ e = y := by funext j; simp [x, inv_e]
  rw [renC_eval n m σ hσ C (List.ofFn x) (List.ofFn y) (by simp) (by simp), hev, hfg, hxe]
  intro i hi
  simp only [σ, dif_pos hi, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hi, x]

theorem main (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [x3 : DecidableRel x2.Adj] (x4 : Finset (Fin x1))
    (hdeg : ∀ x5 ∉ x4, (x2.neighborSet x5).ncard = (3 : ℕ))
    (hgirth : ∀ (x6 : Fin x1) (x7 : x2.Walk x6 x6), x7.IsCycle → (7 : ℕ) ≤ x7.length)
    (hout : ∀ (x7 x8 : Fin x1), x2.Adj x7 x8 → x7 ∉ x4)
    (hedge : ∃ (x8 : Fin x1) (x9 : Fin x1), x2.Adj x8 x9) :
    ∃ (x9 : ℕ) (x10 : SimpleGraph (Fin x9)) (x11 : DecidableRel x10.Adj) (x12 : Fin x9 ↪ Fin x1),
      (∀ (x13 : Fin x9), (x10.neighborSet x13).ncard = (3 : ℕ)) ∧
      (∀ (x13 : Fin x9) (x14 : x10.Walk x13 x13), x14.IsCycle → (7 : ℕ) ≤ x14.length) ∧
      (∃ (x13 : Fin x9) (x14 : Fin x9), x10.Adj x13 x14) ∧
      (∀ (x13 : Fin x1 → Bool), NestedCover.graphFun x2 ∅ x13 =
        @NestedCover.graphFun x9 x10 x11 ∅ (x13 ∘ ⇑x12)) ∧
      ∀ (x13 : ℕ), HasCircuitSize x1 (NestedCover.graphFun x2 ∅) x13 →
        HasCircuitSize x9 (@NestedCover.graphFun x9 x10 x11 ∅) x13 := by
  classical
  let S : Finset (Fin x1) := Finset.univ \ x4
  let e : Fin S.card ↪ Fin x1 := (S.orderEmbOfFin rfl).toEmbedding
  have he_mem : ∀ j, e j ∈ S := fun j => S.orderEmbOfFin_mem rfl j
  have he_range : ∀ v ∈ S, ∃ j, e j = v := by
    intro v hv
    have : v ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hv
    obtain ⟨j, hj⟩ := this
    exact ⟨j, hj⟩
  have hS : ∀ v, v ∈ S ↔ v ∉ x4 := by intro v; simp [S]
  have adjS : ∀ u v, x2.Adj u v → u ∈ S ∧ v ∈ S := by
    intro u v h
    exact ⟨(hS u).2 (hout u v h), (hS v).2 (hout v u h.symm)⟩
  let G : SimpleGraph (Fin S.card) := x2.comap e
  let emb : G ↪g x2 := SimpleGraph.Embedding.comap e x2
  have hemb : ∀ j, emb j = e j := fun _ => rfl
  let inst : DecidableRel G.Adj := fun a b => decidable_of_iff (x2.Adj (e a) (e b)) Iff.rfl
  have gf : ∀ x : Fin x1 → Bool, NestedCover.graphFun x2 ∅ x =
      @NestedCover.graphFun _ G inst ∅ (x ∘ e) := by
    intro x
    unfold NestedCover.graphFun
    simp only [Finset.notMem_empty, false_and, exists_false, decide_false, Bool.false_or,
      Function.comp]
    apply Bool.decide_congr
    constructor
    · rintro ⟨u, v, huv, hu, hv⟩
      obtain ⟨a, rfl⟩ := he_range u (adjS u v huv).1
      obtain ⟨b, rfl⟩ := he_range v (adjS _ v huv).2
      exact ⟨a, b, huv, hu, hv⟩
    · rintro ⟨a, b, hab, ha, hb⟩
      exact ⟨e a, e b, hab, ha, hb⟩
  have hpos : 0 < S.card := by
    obtain ⟨u, v, huv⟩ := hedge
    exact Finset.card_pos.mpr ⟨u, (adjS u v huv).1⟩
  refine ⟨S.card, G, inst, e, ?_, ?_, ?_, gf, ?_⟩
  · intro j
    have himg : x2.neighborSet (e j) = e '' G.neighborSet j := by
      ext v
      simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
      constructor
      · intro h
        obtain ⟨b, rfl⟩ := he_range v (adjS _ v h).2
        exact ⟨b, h, rfl⟩
      · rintro ⟨b, hb, rfl⟩
        exact hb
    have := hdeg (e j) ((hS _).1 (he_mem j))
    rw [himg, Set.ncard_image_of_injective _ e.injective] at this
    exact this
  · intro j w hw
    have hc : (w.map emb.toHom).IsCycle := (SimpleGraph.Walk.map_isCycle_iff_of_injective emb.injective).2 hw
    have := hgirth _ _ hc
    rwa [SimpleGraph.Walk.length_map] at this
  · obtain ⟨u, v, huv⟩ := hedge
    obtain ⟨a, rfl⟩ := he_range u (adjS u v huv).1
    obtain ⟨b, rfl⟩ := he_range v (adjS _ v huv).2
    exact ⟨a, b, huv⟩
  · intro s h
    exact transfer e ⟨0, hpos⟩ _ _ gf s h

end PEqualNP.Outside.L_meta_6478

theorem PEqualNP.Outside.L_meta_6478 : (∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) [x3 : DecidableRel x2.Adj] (x4 : Finset (Fin x1)), (∀ x5 ∉ x4, (x2.neighborSet x5).ncard = (3 : ℕ)) → (∀ (x6 : Fin x1) (x7 : x2.Walk x6 x6), x7.IsCycle → (7 : ℕ) ≤ x7.length) → (∀ (x7 x8 : Fin x1), x2.Adj x7 x8 → x7 ∉ x4) → (∃ (x8 : Fin x1) (x9 : Fin x1), x2.Adj x8 x9) → ∃ (x9 : ℕ) (x10 : SimpleGraph (Fin x9)) (x11 : DecidableRel x10.Adj) (x12 : Fin x9 ↪ Fin x1), (∀ (x13 : Fin x9), (x10.neighborSet x13).ncard = (3 : ℕ)) ∧ (∀ (x13 : Fin x9) (x14 : x10.Walk x13 x13), x14.IsCycle → (7 : ℕ) ≤ x14.length) ∧ (∃ (x13 : Fin x9) (x14 : Fin x9), x10.Adj x13 x14) ∧ (∀ (x13 : Fin x1 → Bool), PEqualNP.MetaComplexity.NestedCover.graphFun x2 ∅ x13 = PEqualNP.MetaComplexity.NestedCover.graphFun x10 ∅ (x13 ∘ ⇑x12)) ∧ ∀ (x13 : ℕ), PEqualNP.MetaComplexity.HasCircuitSize x1 (PEqualNP.MetaComplexity.NestedCover.graphFun x2 ∅) x13 → PEqualNP.MetaComplexity.HasCircuitSize x9 (PEqualNP.MetaComplexity.NestedCover.graphFun x10 ∅) x13) := by
  intro x1 x2 x3 x4 h1 h2 h3 h4
  exact PEqualNP.Outside.L_meta_6478.main x1 x2 x4 h1 h2 h3 h4
