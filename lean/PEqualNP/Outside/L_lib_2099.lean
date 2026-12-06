import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2099

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_foldl (C : Circuit) (r : List Bool) : C.wires r = C.gates.foldl stp r := rfl

theorem foldl_len (gs : List Gate) (r : List Bool) :
    (gs.foldl stp r).length = r.length + gs.length := by
  induction gs generalizing r with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [stp]
    omega

theorem foldl_pre (gs : List Gate) (r : List Bool) : r <+: gs.foldl stp r := by
  induction gs generalizing r with
  | nil => exact List.prefix_refl r
  | cons g gs ih =>
    rw [List.foldl_cons]
    exact (List.prefix_append r _).trans (ih _)

theorem getD_pre {l1 l2 : List Bool} (h : l1 <+: l2) {i : ℕ} (hi : i < l1.length) :
    l2.getD i false = l1.getD i false := by
  obtain ⟨t, rfl⟩ := h
  exact List.getD_append _ _ _ _ hi

theorem wires_len (C : Circuit) (r : List Bool) :
    (C.wires r).length = r.length + C.gates.length :=
  foldl_len _ _

theorem wires_in (C : Circuit) (r : List Bool) {i : ℕ} (hi : i < r.length) :
    (C.wires r).getD i false = r.getD i false :=
  getD_pre (foldl_pre _ _) hi

theorem gateAt_eq (C : Circuit) {t : ℕ} (ht : t < C.gates.length) :
    gateAt C t = C.gates[t] := by
  simp only [gateAt]
  exact List.getD_eq_getElem _ _ ht

theorem wires_gate (C : Circuit) (w : ℕ) (r : List Bool) (hr : r.length = w)
    (hRB : ReadsBack w C) {t : ℕ} (ht : t < C.gates.length) :
    (C.wires r).getD (w + t) false =
      (gateAt C t).op.eval ((gateAt C t).inputs.map fun i => (C.wires r).getD i false) := by
  have e1 : C.wires r = (C.gates.drop t).foldl stp ((C.gates.take t).foldl stp r) := by
    rw [wires_foldl, ← List.foldl_append, List.take_append_drop]
  rw [List.drop_eq_getElem_cons ht, List.foldl_cons] at e1
  set r0 := (C.gates.take t).foldl stp r with hr0
  have hl0 : r0.length = w + t := by
    rw [hr0, foldl_len, List.length_take, hr]
    omega
  have hpre : stp r0 C.gates[t] <+: C.wires r := by
    rw [e1]
    exact foldl_pre _ _
  have hpre0 : r0 <+: C.wires r := (List.prefix_append r0 _).trans hpre
  rw [getD_pre hpre (by simp [stp, hl0]), gateAt_eq C ht]
  simp only [stp]
  rw [List.getD_append_right _ _ _ _ (by omega), hl0, Nat.sub_self]
  simp only [List.getD_cons_zero]
  congr 1
  apply List.map_congr_left
  intro i hi
  have := hRB t ht i (by rw [gateAt_eq C ht]; exact hi)
  exact (getD_pre hpre0 (by omega)).symm

theorem wires_char (C : Circuit) (w : ℕ) (r : List Bool) (hr : r.length = w)
    (hRB : ReadsBack w C) (V : ℕ → Bool) (hin : ∀ i < w, r.getD i false = V i)
    (hg : ∀ t < C.gates.length,
      V (w + t) = (gateAt C t).op.eval ((gateAt C t).inputs.map V)) :
    ∀ k < w + C.gates.length, (C.wires r).getD k false = V k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases hkw : k < w
    · rw [wires_in C r (by omega)]
      exact hin k hkw
    · obtain ⟨t, rfl⟩ : ∃ t, k = w + t := ⟨k - w, by omega⟩
      rw [wires_gate C w r hr hRB (by omega), hg t (by omega)]
      congr 1
      apply List.map_congr_left
      intro i hi
      have := hRB t (by omega) i hi
      exact ih i this (by omega)

def remap (ψ : ℕ → ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map ψ⟩

def psi (wD π0 : ℕ) (π : ℕ → ℕ) (i : ℕ) : ℕ := if i < wD then π i else i - wD + π0

def app (E D : Circuit) (ψ : ℕ → ℕ) : Circuit := ⟨E.gates ++ D.gates.map (remap ψ), 0⟩

theorem app_len (E D : Circuit) (ψ : ℕ → ℕ) :
    (app E D ψ).gates.length = E.gates.length + D.gates.length := by
  simp [app]

theorem gateAt_app_left (E D : Circuit) (ψ : ℕ → ℕ) {t : ℕ} (ht : t < E.gates.length) :
    gateAt (app E D ψ) t = gateAt E t := by
  simp only [gateAt, app]
  exact List.getD_append _ _ _ _ ht

theorem gateAt_app_right (E D : Circuit) (ψ : ℕ → ℕ) {t : ℕ} (ht : t < D.gates.length) :
    gateAt (app E D ψ) (E.gates.length + t) = remap ψ (gateAt D t) := by
  simp only [gateAt, app]
  rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
    List.getD_eq_getElem _ _ (by simpa using ht), List.getD_eq_getElem _ _ ht,
    List.getElem_map]

theorem app_fanin (E D : Circuit) (ψ : ℕ → ℕ) (hE : FanInTwo E) (hD : FanInTwo D) :
    FanInTwo (app E D ψ) := by
  intro g hg
  simp only [app, List.mem_append, List.mem_map] at hg
  rcases hg with hg | ⟨g', hg', rfl⟩
  · exact hE g hg
  · exact ⟨(hD g' hg').1, by simpa [remap] using (hD g' hg').2⟩

theorem app_spec (w wD : ℕ) (E D : Circuit) (π : ℕ → ℕ) (r rD : List Bool)
    (hr : r.length = w) (hrD : rD.length = wD)
    (hE : ReadsBack w E) (hD : ReadsBack wD D)
    (hπ : ∀ i < wD, π i < w + E.gates.length ∧
      rD.getD i false = (E.wires r).getD (π i) false) :
    ReadsBack w (app E D (psi wD (w + E.gates.length) π)) ∧
    (∀ k < w + E.gates.length,
      ((app E D (psi wD (w + E.gates.length) π)).wires r).getD k false =
        (E.wires r).getD k false) ∧
    (∀ k < wD + D.gates.length,
      psi wD (w + E.gates.length) π k < w + E.gates.length + D.gates.length ∧
      ((app E D (psi wD (w + E.gates.length) π)).wires r).getD
        (psi wD (w + E.gates.length) π k) false = (D.wires rD).getD k false) := by
  set ψ := psi wD (w + E.gates.length) π with hψ
  set F := app E D ψ with hF
  have hFl : F.gates.length = E.gates.length + D.gates.length := app_len E D ψ
  have hRBF : ReadsBack w F := by
    intro t ht i hi
    rw [hFl] at ht
    by_cases htE : t < E.gates.length
    · rw [hF, gateAt_app_left E D ψ htE] at hi
      exact hE t htE i hi
    · obtain ⟨t', rfl⟩ : ∃ t', t = E.gates.length + t' := ⟨t - E.gates.length, by omega⟩
      rw [hF, gateAt_app_right E D ψ (by omega)] at hi
      simp only [remap, List.mem_map] at hi
      obtain ⟨j, hj, rfl⟩ := hi
      have := hD t' (by omega) j hj
      simp only [hψ, psi]
      split_ifs with hjw
      · have := (hπ j hjw).1
        omega
      · omega
  set V : ℕ → Bool := fun k => if k < w + E.gates.length then (E.wires r).getD k false
    else (D.wires rD).getD (k - (w + E.gates.length) + wD) false with hV
  have hVψ : ∀ k < wD + D.gates.length, V (ψ k) = (D.wires rD).getD k false := by
    intro k hk
    simp only [hψ, psi]
    split_ifs with hkw
    · have h1 := hπ k hkw
      simp only [hV, if_pos h1.1]
      rw [← h1.2, wires_in D rD (by omega)]
    · simp only [hV]
      rw [if_neg (by omega)]
      congr 1
      omega
  have hchar := wires_char F w r hr hRBF V
    (by
      intro i hi
      simp only [hV, if_pos (show i < w + E.gates.length by omega)]
      rw [wires_in E r (by omega)])
    (by
      intro t ht
      rw [hFl] at ht
      by_cases htE : t < E.gates.length
      · rw [hF, gateAt_app_left E D ψ htE]
        simp only [hV, if_pos (show w + t < w + E.gates.length by omega)]
        rw [wires_gate E w r hr hE htE]
        congr 1
        apply List.map_congr_left
        intro i hi
        have := hE t htE i hi
        rw [if_pos (by omega)]
      · obtain ⟨t', rfl⟩ : ∃ t', t = E.gates.length + t' := ⟨t - E.gates.length, by omega⟩
        rw [hF, gateAt_app_right E D ψ (by omega)]
        have hval : V (w + (E.gates.length + t')) = (D.wires rD).getD (wD + t') false := by
          simp only [hV]
          rw [if_neg (by omega)]
          congr 1
          omega
        rw [hval, wires_gate D wD rD hrD hD (by omega)]
        simp only [remap, List.map_map]
        congr 1
        apply List.map_congr_left
        intro i hi
        have := hD t' (by omega) i hi
        exact (hVψ i (by omega)).symm)
  refine ⟨hRBF, ?_, ?_⟩
  · intro k hk
    rw [hchar k (by omega)]
    simp only [hV, if_pos hk]
  · intro k hk
    have hlt : ψ k < w + E.gates.length + D.gates.length := by
      simp only [hψ, psi]
      split_ifs with hkw
      · have := (hπ k hkw).1
        omega
      · omega
    refine ⟨hlt, ?_⟩
    rw [hchar (ψ k) (by omega)]
    exact hVψ k hk

def snoc (E : Circuit) (g : Gate) : Circuit := ⟨E.gates ++ [g], 0⟩

theorem snoc_wires (E : Circuit) (g : Gate) (r : List Bool) :
    (snoc E g).wires r =
      E.wires r ++ [g.op.eval (g.inputs.map fun i => (E.wires r).getD i false)] := by
  show (E.gates ++ [g]).foldl stp r = _
  rw [List.foldl_append]
  rfl

theorem snoc_len (E : Circuit) (g : Gate) :
    (snoc E g).gates.length = E.gates.length + 1 := by
  simp [snoc]

theorem snoc_spec (w : ℕ) (E : Circuit) (g : Gate) (r : List Bool) (hr : r.length = w)
    (hE : ReadsBack w E) (hg : ∀ i ∈ g.inputs, i < w + E.gates.length) :
    ReadsBack w (snoc E g) ∧
    (∀ k < w + E.gates.length, ((snoc E g).wires r).getD k false = (E.wires r).getD k false) ∧
    ((snoc E g).wires r).getD (w + E.gates.length) false =
      g.op.eval (g.inputs.map fun i => (E.wires r).getD i false) := by
  have hl : (E.wires r).length = w + E.gates.length := by rw [wires_len, hr]
  refine ⟨?_, ?_, ?_⟩
  · intro t ht i hi
    rw [snoc_len] at ht
    by_cases htE : t < E.gates.length
    · have : gateAt (snoc E g) t = gateAt E t := by
        simp only [gateAt, snoc]
        exact List.getD_append _ _ _ _ htE
      rw [this] at hi
      exact hE t htE i hi
    · have ht' : t = E.gates.length := by omega
      subst ht'
      have : gateAt (snoc E g) E.gates.length = g := by
        simp only [gateAt, snoc]
        rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
        rfl
      rw [this] at hi
      exact hg i hi
  · intro k hk
    rw [snoc_wires, List.getD_append _ _ _ _ (by omega)]
  · rw [snoc_wires, List.getD_append_right _ _ _ _ (by omega), hl, Nat.sub_self]
    rfl

theorem snoc_fanin (E : Circuit) (g : Gate) (hE : FanInTwo E)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    FanInTwo (snoc E g) := by
  intro g' hg'
  simp only [snoc, List.mem_append, List.mem_singleton] at hg'
  rcases hg' with hg' | rfl
  · exact hE g' hg'
  · exact hg


theorem empty_wires (r : List Bool) : (Circuit.mk [] 0).wires r = r := rfl

theorem build (C : Circuit) (w : ℕ) (hRB : ReadsBack w C) (n : ℕ)
    (r : (Fin n → Bool) → List Bool) (hr : ∀ x, (r x).length = w)
    (w' : ℕ) (r' : (Fin n → Bool) → List Bool) (hr' : ∀ x, (r' x).length = w')
    (Λ : Finset ℕ) (ι : ℕ → ℕ) (T : ℕ → Prop) (L : ℕ → Finset ℕ)
    (hΛ : ∀ u ∈ Λ, ι u < w' ∧ ∀ x, (r' x).getD (ι u) false = (C.wires (r x)).getD u false)
    (hleaf : ∀ v, T v → v ∈ Λ → 1 ≤ (L v).card)
    (hnode : ∀ v, T v → v ∉ Λ → w ≤ v ∧ v < w + C.gates.length ∧
        ((gateAt C (v - w)).op = GateOp.and ∨ (gateAt C (v - w)).op = GateOp.or) ∧
        ∃ a b, (gateAt C (v - w)).inputs = [a, b] ∧ T a ∧ T b ∧ Disjoint (L a) (L b) ∧
          L a ∪ L b ⊆ L v) :
    ∀ v, T v → ∃ C' : Circuit, FanInTwo C' ∧ ReadsBack w' C' ∧
      C'.gates.length + 1 ≤ (L v).card ∧
      ∃ o, o < w' + C'.gates.length ∧
        ∀ x, (C'.wires (r' x)).getD o false = (C.wires (r x)).getD v false := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hTv
    by_cases hvΛ : v ∈ Λ
    · refine ⟨⟨[], 0⟩, ?_, ?_, ?_, ι v, ?_, ?_⟩
      · intro g hg
        simp at hg
      · intro t ht
        simp at ht
      · simpa using hleaf v hTv hvΛ
      · simpa using (hΛ v hvΛ).1
      · intro x
        rw [empty_wires]
        exact (hΛ v hvΛ).2 x
    · obtain ⟨hwv, hvm, hop, a, b, hab, hTa, hTb, hdisj, hsub⟩ := hnode v hTv hvΛ
      have ha : a < v := by
        have := hRB (v - w) (by omega) a (by rw [hab]; simp)
        omega
      have hb : b < v := by
        have := hRB (v - w) (by omega) b (by rw [hab]; simp)
        omega
      obtain ⟨Ca, hFa, hRa, hsa, oa, hoa, hva⟩ := ih a ha hTa
      obtain ⟨Cb, hFb, hRb, hsb, ob, hob, hvb⟩ := ih b hb hTb
      have hF1 := fun x => app_spec w' w' Ca Cb id (r' x) (r' x) (hr' x) (hr' x) hRa hRb
        (fun i hi => ⟨by simp only [id]; omega, by
          simp only [id]
          rw [wires_in Ca (r' x) (by rw [hr' x]; exact hi)]⟩)
      set ψ := psi w' (w' + Ca.gates.length) id with hψ
      set F1 := app Ca Cb ψ with hF1def
      have hF1l : F1.gates.length = Ca.gates.length + Cb.gates.length := app_len _ _ _
      set g : Gate := ⟨(gateAt C (v - w)).op, [oa, ψ ob]⟩ with hg
      have hob' : ψ ob < w' + Ca.gates.length + Cb.gates.length :=
        ((hF1 (fun _ => false)).2.2 ob hob).1
      have hgin : ∀ i ∈ g.inputs, i < w' + F1.gates.length := by
        intro i hi
        simp only [hg, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · rw [hF1l]
          omega
        · rw [hF1l]
          omega
      refine ⟨snoc F1 g, ?_, ?_, ?_, w' + F1.gates.length, ?_, ?_⟩
      · apply snoc_fanin _ _ (app_fanin _ _ _ hFa hFb)
        refine ⟨?_, by simp [hg]⟩
        rcases hop with h | h <;> simp [hg, h]
      · exact (snoc_spec w' F1 g (r' (fun _ => false)) (hr' _) (hF1 (fun _ => false)).1 hgin).1
      · rw [snoc_len, hF1l]
        have := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj] at this
        omega
      · rw [snoc_len]
        omega
      · intro x
        have hs := snoc_spec w' F1 g (r' x) (hr' x) (hF1 x).1 hgin
        rw [hs.2.2]
        have e1 : (F1.wires (r' x)).getD oa false = (C.wires (r x)).getD a false := by
          rw [(hF1 x).2.1 oa hoa, hva x]
        have e2 : (F1.wires (r' x)).getD (ψ ob) false = (C.wires (r x)).getD b false := by
          rw [((hF1 x).2.2 ob hob).2, hvb x]
        simp only [hg, List.map_cons, List.map_nil, e1, e2]
        have := wires_gate C w (r x) (hr x) hRB (t := v - w) (by omega)
        rw [show w + (v - w) = v by omega, hab] at this
        rw [this]
        simp

def Bank (n w b : ℕ) (raw : (Fin n → Bool) → List Bool) (u v : (Fin n → Bool) → Bool) : Prop :=
  ∃ C : Circuit, FanInTwo C ∧ ReadsBack w C ∧ C.size ≤ b ∧
    ∃ p q : Fin (w + C.size), ∀ x : Fin n → Bool,
      (C.wires (raw x)).getD p.val false = u x ∧ (C.wires (raw x)).getD q.val false = v x

theorem raw_var {n : ℕ} (x : Fin n → Bool) {i : ℕ} (hi : i < n) :
    (List.ofFn x ++ [false, true]).getD i false = x ⟨i, hi⟩ := by
  rw [List.getD_append _ _ _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi),
    List.getElem_ofFn]

theorem raw_n {n : ℕ} (x : Fin n → Bool) : (List.ofFn x ++ [false, true]).getD n false = false := by
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

theorem raw_n1 {n : ℕ} (x : Fin n → Bool) :
    (List.ofFn x ++ [false, true]).getD (n + 1) false = true := by
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

theorem raw_len {n : ℕ} (x : Fin n → Bool) : (List.ofFn x ++ [false, true]).length = n + 2 := by
  simp

def sel1 {n : ℕ} (S : Finset (Fin n)) (i : ℕ) : ℕ :=
  if h : i < n then (if (⟨i, h⟩ : Fin n) ∈ S then i else n) else i

def sel2 {n : ℕ} (S : Finset (Fin n)) (c : ℕ) (i : ℕ) : ℕ :=
  if h : i < n then (if (⟨i, h⟩ : Fin n) ∈ S then i else n) else if i = n then c else i - 1

theorem reverse (n : ℕ) (f g h : (Fin n → Bool) → Bool) (A B D : Finset (Fin n))
    (bits : Finset (Fin n) → (Fin n → Bool) → List Bool)
    (hbl : ∀ S x, (bits S x).length = n)
    (hb1 : ∀ S x (i : Fin n), i ∈ S → (bits S x).getD i false = x i)
    (hb0 : ∀ S x (i : Fin n), i ∉ S → (bits S x).getD i false = false)
    (b1 b2 b3 : ℕ)
    (H1 : Bank n (n+2) b1 (fun x => bits A x ++ [false,true]) h h)
    (H2 : Bank n (n+3) b2 (fun x => bits B x ++ [h x,false,true]) f f)
    (H3 : Bank n (n+3) b3 (fun x => bits D x ++ [h x,false,true]) g g)
    (b : ℕ) (hb : b1 + b2 + b3 ≤ b) :
    Bank n (n+2) b (fun x => List.ofFn x ++ [false,true]) f g := by
  obtain ⟨C1, hF1, hR1, hs1, p1, q1, hv1⟩ := H1
  obtain ⟨C2, hF2, hR2, hs2, p2, q2, hv2⟩ := H2
  obtain ⟨C3, hF3, hR3, hs3, p3, q3, hv3⟩ := H3
  have hbits : ∀ S x (e : List Bool) (i : ℕ) (hi : i < n),
      (bits S x ++ e).getD i false =
        (List.ofFn x ++ [false, true]).getD (if (⟨i, hi⟩ : Fin n) ∈ S then i else n) false := by
    intro S x e i hi
    rw [List.getD_append _ _ _ _ (by rw [hbl]; exact hi)]
    split_ifs with hS
    · rw [hb1 S x ⟨i, hi⟩ hS, raw_var x hi]
    · rw [hb0 S x ⟨i, hi⟩ hS, raw_n x]
  have hbitsR : ∀ S x (e : List Bool) (i : ℕ), n ≤ i →
      (bits S x ++ e).getD i false = e.getD (i - n) false := by
    intro S x e i hi
    rw [List.getD_append_right _ _ _ _ (by rw [hbl]; exact hi), hbl]
  let E0 : Circuit := ⟨[], 0⟩
  have hR0 : ReadsBack (n+2) E0 := by
    intro t ht
    simp [E0] at ht
  have hF0 : FanInTwo E0 := by
    intro g hg
    simp [E0] at hg
  have hE0l : E0.gates.length = 0 := rfl
  have S1 := fun x => app_spec (n+2) (n+2) E0 C1 (sel1 A) (List.ofFn x ++ [false, true])
    (bits A x ++ [false, true]) (raw_len x) (by simp [hbl]) hR0 hR1 (by
      intro i hi
      rw [hE0l, empty_wires]
      by_cases hin : i < n
      · refine ⟨by unfold sel1; split_ifs <;> omega, ?_⟩
        rw [hbits A x _ i hin]
        unfold sel1
        rw [dif_pos hin]
      · refine ⟨by unfold sel1; rw [dif_neg hin]; omega, ?_⟩
        unfold sel1
        rw [dif_neg hin, hbitsR A x _ i (by omega)]
        rcases (show i = n ∨ i = n + 1 by omega) with rfl | rfl
        · rw [raw_n]
          simp
        · rw [raw_n1]
          simp)
  set ψ1 := psi (n+2) (n+2 + E0.gates.length) (sel1 A) with hψ1
  set E1 := app E0 C1 ψ1 with hE1
  have hE1l : E1.gates.length = C1.gates.length := by rw [hE1, app_len, hE0l, Nat.zero_add]
  have hp1 : ψ1 p1.val < n + 2 + E1.gates.length := by
    have := ((S1 (fun _ => false)).2.2 p1.val p1.isLt).1
    rw [hE1l]
    rw [hE0l] at this
    omega
  have hhx : ∀ x, (E1.wires (List.ofFn x ++ [false, true])).getD (ψ1 p1.val) false = h x := by
    intro x
    rw [((S1 x).2.2 p1.val p1.isLt).2]
    exact (hv1 x).1
  have hE1in : ∀ (x : Fin n → Bool) (k : ℕ), k < n + 2 →
      (E1.wires (List.ofFn x ++ [false, true])).getD k false =
        (List.ofFn x ++ [false, true]).getD k false := by
    intro x k hk
    rw [(S1 x).2.1 k (by rw [hE0l]; omega), empty_wires]
  have hπ2 : ∀ (S : Finset (Fin n)) (E : Circuit), n + 2 + E1.gates.length ≤ n + 2 + E.gates.length →
      (∀ (x : Fin n → Bool) (k : ℕ), k < n + 2 + E1.gates.length →
        (E.wires (List.ofFn x ++ [false, true])).getD k false =
          (E1.wires (List.ofFn x ++ [false, true])).getD k false) →
      ∀ (x : Fin n → Bool), ∀ i < n + 3, sel2 S (ψ1 p1.val) i < n + 2 + E.gates.length ∧
        (bits S x ++ [h x, false, true]).getD i false =
          (E.wires (List.ofFn x ++ [false, true])).getD (sel2 S (ψ1 p1.val) i) false := by
    intro S E hEl hEw x i hi
    by_cases hin : i < n
    · refine ⟨by unfold sel2; split_ifs <;> omega, ?_⟩
      rw [hbits S x _ i hin]
      unfold sel2
      rw [dif_pos hin]
      have hlt : (if (⟨i, hin⟩ : Fin n) ∈ S then i else n) < n + 2 := by split_ifs <;> omega
      rw [hEw x _ (by omega), hE1in x _ hlt]
    · unfold sel2
      rw [dif_neg hin, hbitsR S x _ i (by omega)]
      rcases (show i = n ∨ i = n + 1 ∨ i = n + 2 by omega) with rfl | rfl | rfl
      · rw [if_pos rfl]
        refine ⟨by omega, ?_⟩
        rw [hEw x _ hp1, hhx x]
        simp
      · rw [if_neg (by omega)]
        refine ⟨by omega, ?_⟩
        rw [hEw x _ (by omega), hE1in x _ (by omega), show n + 1 - 1 = n by omega, raw_n]
        simp
      · rw [if_neg (by omega)]
        refine ⟨by omega, ?_⟩
        rw [hEw x _ (by omega), hE1in x _ (by omega), show n + 2 - 1 = n + 1 by omega, raw_n1]
        simp
  have S2 := fun x => app_spec (n+2) (n+3) E1 C2 (sel2 B (ψ1 p1.val)) (List.ofFn x ++ [false, true])
    (bits B x ++ [h x, false, true]) (raw_len x) (by simp [hbl]) (S1 (fun _ => false)).1 hR2
    (hπ2 B E1 le_rfl (fun _ _ _ => rfl) x)
  set ψ2 := psi (n+3) (n+2 + E1.gates.length) (sel2 B (ψ1 p1.val)) with hψ2
  set E2 := app E1 C2 ψ2 with hE2
  have hE2l : E2.gates.length = E1.gates.length + C2.gates.length := by rw [hE2, app_len]
  have S3 := fun x => app_spec (n+2) (n+3) E2 C3 (sel2 D (ψ1 p1.val)) (List.ofFn x ++ [false, true])
    (bits D x ++ [h x, false, true]) (raw_len x) (by simp [hbl]) (S2 (fun _ => false)).1 hR3
    (hπ2 D E2 (by omega) (fun x k hk => (S2 x).2.1 k hk) x)
  set ψ3 := psi (n+3) (n+2 + E2.gates.length) (sel2 D (ψ1 p1.val)) with hψ3
  set E3 := app E2 C3 ψ3 with hE3
  have hE3l : E3.gates.length = E2.gates.length + C3.gates.length := by rw [hE3, app_len]
  have hpf : ψ2 p2.val < n + 2 + E2.gates.length := by
    have := ((S2 (fun _ => false)).2.2 p2.val p2.isLt).1
    rw [hE2l]
    omega
  have hpg : ψ3 p3.val < n + 2 + E3.gates.length := by
    have := ((S3 (fun _ => false)).2.2 p3.val p3.isLt).1
    rw [hE3l]
    omega
  refine ⟨E3, ?_, (S3 (fun _ => false)).1, ?_, ⟨ψ2 p2.val, by
    show _ < n + 2 + E3.gates.length
    rw [hE3l]
    omega⟩, ⟨ψ3 p3.val, hpg⟩, ?_⟩
  · exact app_fanin _ _ _ (app_fanin _ _ _ (app_fanin _ _ _ hF0 hF1) hF2) hF3
  · show E3.gates.length ≤ _
    rw [hE3l, hE2l, hE1l]
    have h1 : C1.gates.length ≤ b1 := hs1
    have h2 : C2.gates.length ≤ b2 := hs2
    have h3 : C3.gates.length ≤ b3 := hs3
    omega
  · intro x
    constructor
    · show (E3.wires (List.ofFn x ++ [false, true])).getD (ψ2 p2.val) false = f x
      rw [(S3 x).2.1 _ hpf, ((S2 x).2.2 p2.val p2.isLt).2]
      exact (hv2 x).1
    · show (E3.wires (List.ofFn x ++ [false, true])).getD (ψ3 p3.val) false = g x
      rw [((S3 x).2.2 p3.val p3.isLt).2]
      exact (hv3 x).1


def rel (C : Circuit) (j : ℕ) : List ℕ :=
  match (gateAt C j).op with
  | GateOp.not => (gateAt C j).inputs.take 1
  | _ => (gateAt C j).inputs

theorem rel_sub (C : Circuit) (j : ℕ) {i : ℕ} (hi : i ∈ rel C j) : i ∈ (gateAt C j).inputs := by
  unfold rel at hi
  split at hi
  · exact List.mem_of_mem_take hi
  · exact hi

theorem gate_mem (C : Circuit) {j : ℕ} (hj : j < C.gates.length) : gateAt C j ∈ C.gates := by
  rw [gateAt_eq C hj]
  exact List.getElem_mem hj

theorem rel_len (C : Circuit) (hF : FanInTwo C) {j : ℕ} (hj : j < C.gates.length) :
    (rel C j).length ≤ 2 := by
  have h := (hF (gateAt C j) (gate_mem C hj)).2
  unfold rel
  split
  · simp only [List.length_take]
    omega
  · exact h

theorem eval_rel (C : Circuit) (j : ℕ) (V : ℕ → Bool) :
    (gateAt C j).op.eval ((gateAt C j).inputs.map V) =
      (gateAt C j).op.eval ((rel C j).map V) := by
  unfold rel
  split
  · rename_i h
    rw [h]
    simp only [GateOp.eval]
    rcases (gateAt C j).inputs with _ | ⟨a, l⟩
    · rfl
    · rfl
  · rfl

theorem rel_two (C : Circuit) (hF : FanInTwo C) {j : ℕ} (hj : j < C.gates.length)
    (h : (rel C j).length = 2) :
    ((gateAt C j).op = GateOp.and ∨ (gateAt C j).op = GateOp.or) ∧
      rel C j = (gateAt C j).inputs := by
  have hop := (hF (gateAt C j) (gate_mem C hj)).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  unfold rel at h ⊢
  rcases hop with h1 | h1 | h1
  · rw [h1]
    exact ⟨Or.inl rfl, rfl⟩
  · rw [h1]
    exact ⟨Or.inr rfl, rfl⟩
  · rw [h1] at h
    simp only [List.length_take] at h
    omega

inductive Reach (C : Circuit) (w : ℕ) : ℕ → ℕ → Prop
  | refl (v : ℕ) : Reach C w v v
  | step {u v : ℕ} (i : ℕ) (hv : w ≤ v) (hvm : v < w + C.gates.length) (hi : i ∈ rel C (v - w))
      (h : Reach C w u i) : Reach C w u v

theorem reach_le {C : Circuit} {w : ℕ} (hRB : ReadsBack w C) {u v : ℕ} (h : Reach C w u v) :
    u ≤ v := by
  induction h with
  | refl => exact le_refl _
  | @step b i hv hvm hi _ ih =>
    have := hRB (b - w) (by omega) i (rel_sub C _ hi)
    omega

theorem reach_trans {C : Circuit} {w : ℕ} {u v z : ℕ} (h1 : Reach C w u v)
    (h2 : Reach C w v z) : Reach C w u z := by
  induction h2 with
  | refl => exact h1
  | @step b i hv hvm hi h ih => exact Reach.step i hv hvm hi ih

theorem reach_child {C : Circuit} {w : ℕ} {v i : ℕ} (hv : w ≤ v) (hvm : v < w + C.gates.length)
    (hi : i ∈ rel C (v - w)) : Reach C w i v :=
  Reach.step i hv hvm hi (Reach.refl i)

theorem reach_input {C : Circuit} {w u v : ℕ} (hv : v < w) (h : Reach C w u v) : u = v := by
  cases h with
  | refl => rfl
  | step i hv' _ _ _ => omega

theorem reach_inv {C : Circuit} {w u v : ℕ} (h : Reach C w u v) (hne : u ≠ v) :
    w ≤ v ∧ v < w + C.gates.length ∧ ∃ i ∈ rel C (v - w), Reach C w u i := by
  cases h with
  | refl => exact absurd rfl hne
  | step i hv hvm hi h => exact ⟨hv, hvm, i, hi, h⟩

theorem reach_reader {C : Circuit} {w u v : ℕ} (h : Reach C w u v) :
    u ≠ v → ∃ k, w ≤ k ∧ k < w + C.gates.length ∧ Reach C w k v ∧ u ∈ rel C (k - w) := by
  induction h with
  | refl =>
    intro hne
    exact absurd rfl hne
  | @step b i hv hvm hi h ih =>
    intro hne
    by_cases hai : u = i
    · subst hai
      exact ⟨b, hv, hvm, Reach.refl b, hi⟩
    · obtain ⟨k, hk1, hk2, hk3, hk4⟩ := ih hai
      exact ⟨k, hk1, hk2, Reach.step i hv hvm hi hk3, hk4⟩

theorem reach_lt {C : Circuit} {w : ℕ} (hRB : ReadsBack w C) {v i : ℕ} (hv : w ≤ v)
    (hvm : v < w + C.gates.length) (hi : i ∈ rel C (v - w)) : i < v := by
  have := hRB (v - w) (by omega) i (rel_sub C _ hi)
  omega

def val (C : Circuit) (n : ℕ) (x : Fin n → Bool) (k : ℕ) : Bool :=
  (C.wires (List.ofFn x ++ [false, true])).getD k false

theorem val_var (C : Circuit) (n : ℕ) (x : Fin n → Bool) {i : ℕ} (hi : i < n) :
    val C n x i = x ⟨i, hi⟩ := by
  unfold val
  rw [wires_in C _ (by simp; omega), raw_var x hi]

theorem val_n (C : Circuit) (n : ℕ) (x : Fin n → Bool) : val C n x n = false := by
  unfold val
  rw [wires_in C _ (by simp), raw_n x]

theorem val_n1 (C : Circuit) (n : ℕ) (x : Fin n → Bool) : val C n x (n + 1) = true := by
  unfold val
  rw [wires_in C _ (by simp), raw_n1 x]

theorem val_gate (C : Circuit) (n : ℕ) (hRB : ReadsBack (n+2) C) (x : Fin n → Bool) {k : ℕ}
    (hk1 : n + 2 ≤ k) (hk2 : k < n + 2 + C.gates.length) :
    val C n x k = (gateAt C (k - (n+2))).op.eval ((rel C (k - (n+2))).map (val C n x)) := by
  have := wires_gate C (n+2) (List.ofFn x ++ [false, true]) (raw_len x) hRB
    (t := k - (n+2)) (by omega)
  rw [show n + 2 + (k - (n + 2)) = k by omega] at this
  unfold val
  rw [this, eval_rel]

theorem dep (C : Circuit) (n : ℕ) (hRB : ReadsBack (n+2) C) (x y : Fin n → Bool) :
    ∀ v, v < n + 2 + C.gates.length → (∀ i : Fin n, Reach C (n+2) i.val v → x i = y i) →
      val C n x v = val C n y v := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv hxy
    by_cases hvn : v < n + 2
    · by_cases hvn' : v < n
      · rw [val_var C n x hvn', val_var C n y hvn']
        exact hxy ⟨v, hvn'⟩ (Reach.refl v)
      · rcases (show v = n ∨ v = n + 1 by omega) with rfl | rfl
        · rw [val_n, val_n]
        · rw [val_n1, val_n1]
    · rw [val_gate C n hRB x (by omega) hv, val_gate C n hRB y (by omega) hv]
      congr 1
      apply List.map_congr_left
      intro i hi
      have hiv : i < v := reach_lt hRB (by omega) hv hi
      exact ih i hiv (by omega)
        (fun j hj => hxy j (reach_trans hj (reach_child (by omega) hv hi)))

theorem supp_reach (C : Circuit) (n : ℕ) (hRB : ReadsBack (n+2) C) (u : (Fin n → Bool) → Bool)
    (p : ℕ) (hp : p < n + 2 + C.gates.length) (hu : ∀ x, val C n x p = u x) (i : Fin n)
    (hi : ∃ x, u x ≠ u (Function.update x i (!(x i)))) : Reach C (n+2) i.val p := by
  by_contra hn
  obtain ⟨x, hx⟩ := hi
  apply hx
  rw [← hu, ← hu]
  apply dep C n hRB _ _ p hp
  intro j hj
  have hji : j ≠ i := by
    rintro rfl
    exact hn hj
  rw [Function.update_of_ne hji]

def Two (C : Circuit) (w r u : ℕ) : Prop :=
  ∃ v1 v2, w ≤ v1 ∧ v1 < w + C.gates.length ∧ w ≤ v2 ∧ v2 < w + C.gates.length ∧
    Reach C w v1 r ∧ Reach C w v2 r ∧ u ∈ rel C (v1 - w) ∧ u ∈ rel C (v2 - w) ∧
    (v1 ≠ v2 ∨ 2 ≤ (rel C (v1 - w)).count u)

theorem disj_of_tree (C : Circuit) (w : ℕ) (hRB : ReadsBack w C) (r : ℕ)
    (hT : ∀ u, ¬ Two C w r u) (v : ℕ) (hv1 : w ≤ v) (hv2 : v < w + C.gates.length)
    (hvr : Reach C w v r) (a b : ℕ) (hab : rel C (v - w) = [a, b]) :
    ∀ u, Reach C w u a → Reach C w u b → False := by
  classical
  intro u0 hu0a hu0b
  have ha : a ∈ rel C (v - w) := by rw [hab]; simp
  have hb : b ∈ rel C (v - w) := by rw [hab]; simp
  have hav : a < v := reach_lt hRB hv1 hv2 ha
  have hbv : b < v := reach_lt hRB hv1 hv2 hb
  set X := (Finset.range v).filter (fun u => Reach C w u a ∧ Reach C w u b) with hX
  have hXne : X.Nonempty := ⟨u0, by
    simp only [hX, Finset.mem_filter, Finset.mem_range]
    exact ⟨by have := reach_le hRB hu0a; omega, hu0a, hu0b⟩⟩
  set u := X.max' hXne with hu
  have huX : u ∈ X := Finset.max'_mem X hXne
  simp only [hX, Finset.mem_filter, Finset.mem_range] at huX
  obtain ⟨huv, hua, hub⟩ := huX
  have hmaxX : ∀ z, Reach C w z a → Reach C w z b → z ≤ u := by
    intro z hza hzb
    apply Finset.le_max'
    simp only [hX, Finset.mem_filter, Finset.mem_range]
    exact ⟨by have := reach_le hRB hza; omega, hza, hzb⟩
  have hva : Reach C w a r := reach_trans (reach_child hv1 hv2 ha) hvr
  have hvb : Reach C w b r := reach_trans (reach_child hv1 hv2 hb) hvr
  by_cases h1 : u = a
  · by_cases h2 : u = b
    · apply hT a
      refine ⟨v, v, hv1, hv2, hv1, hv2, hvr, hvr, ha, ha, Or.inr ?_⟩
      have hab' : a = b := h1.symm.trans h2
      rw [hab, ← hab']
      simp
    · have hab2 : Reach C w a b := h1 ▸ hub
      obtain ⟨k, hk1, hk2, hk3, hk4⟩ := reach_reader hab2 (by rw [← h1]; exact h2)
      have hkv : k ≠ v := by
        have := reach_le hRB hk3
        omega
      exact hT a ⟨v, k, hv1, hv2, hk1, hk2, hvr, reach_trans hk3 hvb, ha, hk4, Or.inl hkv.symm⟩
  · by_cases h2 : u = b
    · have hba : Reach C w b a := h2 ▸ hua
      obtain ⟨k, hk1, hk2, hk3, hk4⟩ := reach_reader hba (by rw [← h2]; exact h1)
      have hkv : k ≠ v := by
        have := reach_le hRB hk3
        omega
      exact hT b ⟨v, k, hv1, hv2, hk1, hk2, hvr, reach_trans hk3 hva, hb, hk4, Or.inl hkv.symm⟩
    · obtain ⟨k1, hk11, hk12, hk13, hk14⟩ := reach_reader hua h1
      obtain ⟨k2, hk21, hk22, hk23, hk24⟩ := reach_reader hub h2
      by_cases hk : k1 = k2
      · subst hk
        have := hmaxX k1 hk13 hk23
        have := reach_lt hRB hk11 hk12 hk14
        omega
      · exact hT u ⟨k1, k2, hk11, hk12, hk21, hk22, reach_trans hk13 hva, reach_trans hk23 hvb,
          hk14, hk24, Or.inl hk⟩

theorem e3_of_tree (C : Circuit) (w : ℕ) (r s : ℕ) (hT : ∀ u, ¬ Two C w r u)
    (hsr : Reach C w s r) (v : ℕ) (hv1 : w ≤ v) (hv2 : v < w + C.gates.length)
    (hvr : Reach C w v r) (hvs : ¬ Reach C w v s) (a : ℕ) (ha : a ∈ rel C (v - w))
    (has : Reach C w a s) : a = s := by
  by_contra hne
  obtain ⟨k, hk1, hk2, hk3, hk4⟩ := reach_reader has hne
  have hkv : k ≠ v := by
    rintro rfl
    exact hvs hk3
  exact hT a ⟨v, k, hv1, hv2, hk1, hk2, hvr, reach_trans hk3 hsr, ha, hk4, Or.inl hkv.symm⟩

def neu : GateOp → Bool
  | GateOp.and => true
  | _ => false

theorem eval_comm (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (α β : Bool) :
    op.eval [α, β] = op.eval [β, α] := by
  rcases hop with rfl | rfl <;> cases α <;> cases β <;> rfl

theorem eval_neu (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (α : Bool) :
    op.eval [α, neu op] = α := by
  rcases hop with rfl | rfl <;> cases α <;> rfl

theorem eval_cc (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (c : Bool) :
    op.eval [c, c] = c := by
  rcases hop with rfl | rfl <;> cases c <;> rfl

theorem const_prop (C : Circuit) (n : ℕ) (hRB : ReadsBack (n+2) C) (r : ℕ)
    (hr : r < n + 2 + C.gates.length)
    (hnc : ∀ u, Reach C (n+2) u r → u < n + 2 → u < n)
    (hbin : ∀ v, n + 2 ≤ v → v < n + 2 + C.gates.length → Reach C (n+2) v r →
       ((gateAt C (v - (n+2))).op = GateOp.and ∨ (gateAt C (v - (n+2))).op = GateOp.or) ∧
         (rel C (v - (n+2))).length = 2)
    (c : Bool) (x : Fin n → Bool) :
    ∀ v, Reach C (n+2) v r → (∀ i : Fin n, Reach C (n+2) i.val v → x i = c) →
      val C n x v = c := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hvr hx
    have hvm : v < n + 2 + C.gates.length := by
      have := reach_le hRB hvr
      omega
    by_cases hv : v < n + 2
    · have hvn := hnc v hvr hv
      rw [val_var C n x hvn]
      exact hx ⟨v, hvn⟩ (Reach.refl v)
    · obtain ⟨hop, hlen⟩ := hbin v (by omega) hvm hvr
      obtain ⟨a, b, hab⟩ := List.length_eq_two.1 hlen
      have ha : a ∈ rel C (v - (n+2)) := by rw [hab]; simp
      have hb : b ∈ rel C (v - (n+2)) := by rw [hab]; simp
      rw [val_gate C n hRB x (by omega) hvm, hab]
      simp only [List.map_cons, List.map_nil]
      rw [ih a (reach_lt hRB (by omega) hvm ha) (reach_trans (reach_child (by omega) hvm ha) hvr)
          (fun i hi => hx i (reach_trans hi (reach_child (by omega) hvm ha))),
        ih b (reach_lt hRB (by omega) hvm hb) (reach_trans (reach_child (by omega) hvm hb) hvr)
          (fun i hi => hx i (reach_trans hi (reach_child (by omega) hvm hb)))]
      exact eval_cc _ hop c

theorem ess (C : Circuit) (n : ℕ) (hRB : ReadsBack (n+2) C) (r : ℕ)
    (hr : r < n + 2 + C.gates.length)
    (hnc : ∀ u, Reach C (n+2) u r → u < n + 2 → u < n)
    (hbin : ∀ v, n + 2 ≤ v → v < n + 2 + C.gates.length → Reach C (n+2) v r →
       ((gateAt C (v - (n+2))).op = GateOp.and ∨ (gateAt C (v - (n+2))).op = GateOp.or) ∧
         (rel C (v - (n+2))).length = 2)
    (hdisj : ∀ v, n + 2 ≤ v → v < n + 2 + C.gates.length → Reach C (n+2) v r → ∀ a b,
       rel C (v - (n+2)) = [a, b] → ∀ u, Reach C (n+2) u a → Reach C (n+2) u b → False) :
    ∀ v, Reach C (n+2) v r → ∀ i : Fin n, Reach C (n+2) i.val v →
      ∃ x, val C n x v ≠ val C n (Function.update x i (!(x i))) v := by
  classical
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hvr i hiv
    have hvm : v < n + 2 + C.gates.length := by
      have := reach_le hRB hvr
      omega
    by_cases hv : v < n + 2
    · have hvn := hnc v hvr hv
      have hiv' : i.val = v := reach_input hv hiv
      refine ⟨fun _ => false, ?_⟩
      rw [val_var C n _ hvn, val_var C n _ hvn]
      have : (⟨v, hvn⟩ : Fin n) = i := Fin.ext hiv'.symm
      rw [this, Function.update_self]
      simp
    · obtain ⟨hop, hlen⟩ := hbin v (by omega) hvm hvr
      obtain ⟨a, b, hab⟩ := List.length_eq_two.1 hlen
      have ha : a ∈ rel C (v - (n+2)) := by rw [hab]; simp
      have hb : b ∈ rel C (v - (n+2)) := by rw [hab]; simp
      have hgv : ∀ y, val C n y v =
          (gateAt C (v - (n+2))).op.eval [val C n y a, val C n y b] := by
        intro y
        rw [val_gate C n hRB y (by omega) hvm, hab]
        simp
      have hne : i.val ≠ v := by
        have := i.isLt
        omega
      obtain ⟨-, -, c0, hc0, hic0⟩ := reach_inv hiv hne
      have key : ∀ c d, c ∈ rel C (v - (n+2)) → d ∈ rel C (v - (n+2)) →
          (∀ y, val C n y v = (gateAt C (v - (n+2))).op.eval [val C n y c, val C n y d]) →
          Reach C (n+2) i.val c → (∀ u, Reach C (n+2) u c → Reach C (n+2) u d → False) →
          ∃ x, val C n x v ≠ val C n (Function.update x i (!(x i))) v := by
        intro c d hc hd hcd hic hdisj'
        have hcv : c < v := reach_lt hRB (by omega) hvm hc
        have hdv : d < v := reach_lt hRB (by omega) hvm hd
        have hcr : Reach C (n+2) c r := reach_trans (reach_child (by omega) hvm hc) hvr
        have hdr : Reach C (n+2) d r := reach_trans (reach_child (by omega) hvm hd) hvr
        obtain ⟨x0, hx0⟩ := ih c hcv hcr i hic
        set N := neu (gateAt C (v - (n+2))).op with hN
        set x : Fin n → Bool := fun j => if Reach C (n+2) j.val d then N else x0 j with hxdef
        have hid : ¬ Reach C (n+2) i.val d := fun h => hdisj' i.val hic h
        have hxi : x i = x0 i := by simp only [hxdef, if_neg hid]
        have e1 : val C n x d = N :=
          const_prop C n hRB r hr hnc hbin N x d hdr (fun j hj => by simp only [hxdef, if_pos hj])
        have e2 : val C n (Function.update x i (!(x i))) d = N := by
          apply const_prop C n hRB r hr hnc hbin N _ d hdr
          intro j hj
          have hji : j ≠ i := by
            rintro rfl
            exact hid hj
          rw [Function.update_of_ne hji]
          simp only [hxdef, if_pos hj]
        have e3 : val C n x c = val C n x0 c := by
          apply dep C n hRB x x0 c (by omega)
          intro j hj
          have : ¬ Reach C (n+2) j.val d := fun h => hdisj' j.val hj h
          simp only [hxdef, if_neg this]
        have e4 : val C n (Function.update x i (!(x i))) c =
            val C n (Function.update x0 i (!(x0 i))) c := by
          apply dep C n hRB _ _ c (by omega)
          intro j hj
          by_cases hji : j = i
          · subst hji
            rw [Function.update_self, Function.update_self, hxi]
          · rw [Function.update_of_ne hji, Function.update_of_ne hji]
            have : ¬ Reach C (n+2) j.val d := fun h => hdisj' j.val hj h
            simp only [hxdef, if_neg this]
        refine ⟨x, ?_⟩
        rw [hcd, hcd, e1, e2, e3, e4, eval_neu _ hop, eval_neu _ hop]
        exact hx0
      rw [hab] at hc0
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc0
      rcases hc0 with rfl | rfl
      · exact key c0 b ha hb hgv hic0 (hdisj v (by omega) hvm hvr c0 b hab)
      · refine key c0 a hb ha (fun y => by rw [hgv y, eval_comm _ hop]) hic0 ?_
        intro u h1 h2
        exact hdisj v (by omega) hvm hvr a c0 hab u h2 h1


theorem count_main (C : Circuit) (w : ℕ) (hRB : ReadsBack w C) (hF : FanInTwo C)
    (p q s : ℕ) (hp : p < w + C.gates.length) (hq : q < w + C.gates.length)
    (hsP : Reach C w s p) (hsQ : Reach C w s q)
    (hmax : ∀ u, Reach C w u p → Reach C w u q → u ≤ s)
    (In0 : Finset ℕ) (hIn0w : ∀ u ∈ In0, u < w)
    (hIn0U : ∀ u ∈ In0, Reach C w u p ∨ Reach C w u q)
    (hcard : C.gates.length + 1 ≤ In0.card) :
    (∀ u, (Reach C w u p ∨ Reach C w u q) → u < w → u ∈ In0) ∧
    (∀ v, w ≤ v → v < w + C.gates.length → (Reach C w v p ∨ Reach C w v q) →
      (rel C (v - w)).length = 2) ∧
    (∀ u, ¬ Two C w p u) ∧ (∀ u, ¬ Two C w q u) ∧
    (∀ u, Reach C w u p → Reach C w u q → Reach C w u s) := by
  classical
  set m := C.gates.length with hm
  set U := (Finset.range (w + m)).filter (fun u => Reach C w u p ∨ Reach C w u q) with hU
  set GW := U.filter (fun u => w ≤ u) with hGW
  set InU := U.filter (fun u => ¬ w ≤ u) with hInU
  set rc : ℕ → ℕ := fun u => ∑ v ∈ GW, (rel C (v - w)).count u with hrc
  have reachP_lt : ∀ u, Reach C w u p → u < w + m := by
    intro u h
    have := reach_le hRB h
    omega
  have reachQ_lt : ∀ u, Reach C w u q → u < w + m := by
    intro u h
    have := reach_le hRB h
    omega
  have memU : ∀ u, u ∈ U ↔ (Reach C w u p ∨ Reach C w u q) := by
    intro u
    simp only [hU, Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rcases h with h | h
      · exact reachP_lt u h
      · exact reachQ_lt u h
  have memGW : ∀ v, v ∈ GW ↔ (w ≤ v ∧ (Reach C w v p ∨ Reach C w v q)) := by
    intro v
    simp only [hGW, Finset.mem_filter, memU]
    tauto
  have GWlt : ∀ v ∈ GW, w ≤ v ∧ v < w + m := by
    intro v hv
    rw [memGW] at hv
    refine ⟨hv.1, ?_⟩
    rcases hv.2 with h | h
    · exact reachP_lt v h
    · exact reachQ_lt v h
  have hUcard : U.card = GW.card + InU.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hGWm : GW.card ≤ m := by
    calc GW.card ≤ ((Finset.range m).image (fun k => w + k)).card := Finset.card_le_card (by
          intro v hv
          have := GWlt v hv
          simp only [Finset.mem_image, Finset.mem_range]
          exact ⟨v - w, by omega, by omega⟩)
      _ ≤ (Finset.range m).card := Finset.card_image_le
      _ = m := Finset.card_range m
  have hIn0sub : In0 ⊆ InU := by
    intro u hu
    simp only [hInU, Finset.mem_filter]
    exact ⟨(memU u).2 (hIn0U u hu), by have := hIn0w u hu; omega⟩
  have hsumeq : ∑ u ∈ U, rc u = ∑ v ∈ GW, (rel C (v - w)).length := by
    simp only [hrc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v hv
    have hvv := GWlt v hv
    have hsub : ∀ a ∈ ((rel C (v - w) : List ℕ) : Multiset ℕ), a ∈ U := by
      intro a ha
      rw [Multiset.mem_coe] at ha
      rw [memGW] at hv
      rw [memU]
      rcases hv.2 with h | h
      · exact Or.inl (reach_trans (reach_child hvv.1 hvv.2 ha) h)
      · exact Or.inr (reach_trans (reach_child hvv.1 hvv.2 ha) h)
    have := Multiset.sum_count_eq_card hsub
    simpa using this
  have hsumle : ∑ v ∈ GW, (rel C (v - w)).length ≤ 2 * GW.card := by
    calc ∑ v ∈ GW, (rel C (v - w)).length ≤ ∑ v ∈ GW, 2 :=
          Finset.sum_le_sum (fun v hv => rel_len C hF (by have := GWlt v hv; omega))
      _ = 2 * GW.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hpos : ∀ u (X : Finset ℕ), X ⊆ GW → ∑ v ∈ X, (rel C (v - w)).count u ≤ rc u :=
    fun u X hX => Finset.sum_le_sum_of_subset hX
  have hread1 : ∀ u v, v ∈ GW → u ∈ rel C (v - w) → 1 ≤ rc u := by
    intro u v hv hu
    have h1 := hpos u {v} (Finset.singleton_subset_iff.2 hv)
    rw [Finset.sum_singleton] at h1
    have h2 : 0 < (rel C (v - w)).count u := List.count_pos_iff.2 hu
    omega
  have hread2 : ∀ u v1 v2, v1 ∈ GW → v2 ∈ GW → v1 ≠ v2 → u ∈ rel C (v1 - w) →
      u ∈ rel C (v2 - w) → 2 ≤ rc u := by
    intro u v1 v2 h1 h2 hne hu1 hu2
    have h3 := hpos u {v1, v2} (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption)
    rw [Finset.sum_pair hne] at h3
    have h4 : 0 < (rel C (v1 - w)).count u := List.count_pos_iff.2 hu1
    have h5 : 0 < (rel C (v2 - w)).count u := List.count_pos_iff.2 hu2
    omega
  have readerP : ∀ u, Reach C w u p → u ≠ p → ∃ k, k ∈ GW ∧ Reach C w k p ∧ u ∈ rel C (k - w) := by
    intro u h hne
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := reach_reader h hne
    exact ⟨k, (memGW k).2 ⟨hk1, Or.inl hk3⟩, hk3, hk4⟩
  have readerQ : ∀ u, Reach C w u q → u ≠ q → ∃ k, k ∈ GW ∧ Reach C w k q ∧ u ∈ rel C (k - w) := by
    intro u h hne
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := reach_reader h hne
    exact ⟨k, (memGW k).2 ⟨hk1, Or.inr hk3⟩, hk3, hk4⟩
  set Y := U.filter (fun u => 1 ≤ rc u) with hY
  have memY : ∀ u, u ∈ Y ↔ u ∈ U ∧ 1 ≤ rc u := by
    intro u
    simp only [hY, Finset.mem_filter]
  have hYU : ∑ u ∈ Y, rc u ≤ ∑ u ∈ U, rc u :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hYcard_le : ∀ Z : Finset ℕ, Z ⊆ Y → Z.card ≤ ∑ u ∈ Z, rc u := by
    intro Z hZ
    calc Z.card = ∑ u ∈ Z, 1 := by simp
      _ ≤ ∑ u ∈ Z, rc u := Finset.sum_le_sum (fun u hu => ((memY u).1 (hZ hu)).2)
  have hYsum0 : Y.card ≤ ∑ u ∈ U, rc u := le_trans (hYcard_le Y le_rfl) hYU
  have hYsum1 : ∀ u0 ∈ Y, rc u0 + (Y.card - 1) ≤ ∑ u ∈ U, rc u := by
    intro u0 hu0
    have e1 := Finset.add_sum_erase Y rc hu0
    have e2 := hYcard_le (Y.erase u0) (Finset.erase_subset _ _)
    have e3 := Finset.card_erase_of_mem hu0
    omega
  have hYsum2 : ∀ u0 ∈ Y, ∀ u1 ∈ Y, u0 ≠ u1 → rc u0 + rc u1 + (Y.card - 2) ≤ ∑ u ∈ U, rc u := by
    intro u0 hu0 u1 hu1 hne
    have hu1' : u1 ∈ Y.erase u0 := Finset.mem_erase.2 ⟨hne.symm, hu1⟩
    have e1 := Finset.add_sum_erase Y rc hu0
    have e1' := Finset.add_sum_erase (Y.erase u0) rc hu1'
    have e2 := hYcard_le ((Y.erase u0).erase u1)
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    have e3 := Finset.card_erase_of_mem hu0
    have e3' := Finset.card_erase_of_mem hu1'
    omega
  have hUY : U.card ≤ Y.card + 2 := by
    have hsub : U.filter (fun u => ¬ 1 ≤ rc u) ⊆ {p, q} := by
      intro u hu
      simp only [Finset.mem_filter] at hu
      obtain ⟨huU, hrc0⟩ := hu
      by_contra hpq
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpq
      apply hrc0
      rcases (memU u).1 huU with h | h
      · obtain ⟨k, hk1, -, hk4⟩ := readerP u h hpq.1
        exact hread1 u k hk1 hk4
      · obtain ⟨k, hk1, -, hk4⟩ := readerQ u h hpq.2
        exact hread1 u k hk1 hk4
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le p ({q} : Finset ℕ)
    have h3 := Finset.card_filter_add_card_filter_not (s := U) (fun u => 1 ≤ rc u)
    rw [Finset.card_singleton] at h2
    rw [← hY] at h3
    omega
  have hUY1 : (s = p ∨ s = q) → U.card ≤ Y.card + 1 := by
    intro hs
    rcases hs with hs | hs
    · have hpq : Reach C w p q := hs ▸ hsQ
      have hsub : U.filter (fun u => ¬ 1 ≤ rc u) ⊆ {q} := by
        intro u hu
        simp only [Finset.mem_filter] at hu
        obtain ⟨huU, hrc0⟩ := hu
        rw [Finset.mem_singleton]
        by_contra hq'
        apply hrc0
        have huQ : Reach C w u q := by
          rcases (memU u).1 huU with h | h
          · exact reach_trans h hpq
          · exact h
        obtain ⟨k, hk1, -, hk4⟩ := readerQ u huQ hq'
        exact hread1 u k hk1 hk4
      have h1 := Finset.card_le_card hsub
      have h3 := Finset.card_filter_add_card_filter_not (s := U) (fun u => 1 ≤ rc u)
      rw [Finset.card_singleton] at h1
      rw [← hY] at h3
      omega
    · have hqp : Reach C w q p := hs ▸ hsP
      have hsub : U.filter (fun u => ¬ 1 ≤ rc u) ⊆ {p} := by
        intro u hu
        simp only [Finset.mem_filter] at hu
        obtain ⟨huU, hrc0⟩ := hu
        rw [Finset.mem_singleton]
        by_contra hp'
        apply hrc0
        have huP : Reach C w u p := by
          rcases (memU u).1 huU with h | h
          · exact h
          · exact reach_trans h hqp
        obtain ⟨k, hk1, -, hk4⟩ := readerP u huP hp'
        exact hread1 u k hk1 hk4
      have h1 := Finset.card_le_card hsub
      have h3 := Finset.card_filter_add_card_filter_not (s := U) (fun u => 1 ≤ rc u)
      rw [Finset.card_singleton] at h1
      rw [← hY] at h3
      omega
  have hsU : s ∈ U := (memU s).2 (Or.inl hsP)
  have hs2 : ¬ (s = p ∨ s = q) → 2 ≤ rc s := by
    intro hs
    push_neg at hs
    obtain ⟨k1, hk1, hk1p, hk1s⟩ := readerP s hsP hs.1
    obtain ⟨k2, hk2, hk2q, hk2s⟩ := readerQ s hsQ hs.2
    have hne : k1 ≠ k2 := by
      rintro rfl
      have := hmax k1 hk1p hk2q
      have := reach_lt hRB (GWlt k1 hk1).1 (GWlt k1 hk1).2 hk1s
      omega
    exact hread2 s k1 k2 hk1 hk2 hne hk1s hk2s
  have hlow : U.card ≤ ∑ u ∈ U, rc u + 1 := by
    by_cases hs : s = p ∨ s = q
    · have := hUY1 hs
      omega
    · have h2 := hs2 hs
      have hsY : s ∈ Y := (memY s).2 ⟨hsU, by omega⟩
      have := hYsum1 s hsY
      omega
  have htight : InU.card = GW.card + 1 ∧ ∑ u ∈ U, rc u = 2 * GW.card := by
    have := Finset.card_le_card hIn0sub
    constructor <;> omega
  have hK0 : ∀ u, (Reach C w u p ∨ Reach C w u q) → u < w → u ∈ In0 := by
    have heq : In0 = InU := Finset.eq_of_subset_of_card_le hIn0sub (by omega)
    intro u hu huw
    rw [heq]
    simp only [hInU, Finset.mem_filter]
    exact ⟨(memU u).2 hu, by omega⟩
  have hK1 : ∀ v, w ≤ v → v < w + m → (Reach C w v p ∨ Reach C w v q) →
      (rel C (v - w)).length = 2 := by
    intro v hv1 hv2 hvU
    have hvGW : v ∈ GW := (memGW v).2 ⟨hv1, hvU⟩
    by_contra hne
    have hle := rel_len C hF (j := v - w) (by omega)
    have hlt : (rel C (v - w)).length < 2 := by omega
    have : ∑ u ∈ GW, (rel C (u - w)).length < ∑ u ∈ GW, 2 :=
      Finset.sum_lt_sum (fun u hu => rel_len C hF (by have := GWlt u hu; omega)) ⟨v, hvGW, hlt⟩
    rw [Finset.sum_const, smul_eq_mul] at this
    omega
  have hK2 : ∀ u, u ∈ U → u ≠ s → rc u ≤ 1 := by
    intro u huU hus
    by_contra hlt
    push_neg at hlt
    have huY : u ∈ Y := (memY u).2 ⟨huU, by omega⟩
    by_cases hs : s = p ∨ s = q
    · have := hUY1 hs
      have := hYsum1 u huY
      omega
    · have h2 := hs2 hs
      have hsY : s ∈ Y := (memY s).2 ⟨hsU, by omega⟩
      have := hYsum2 s hsY u huY (Ne.symm hus)
      omega
  have hK3 : rc s ≤ 2 := by
    by_contra hlt
    push_neg at hlt
    have hsY : s ∈ Y := (memY s).2 ⟨hsU, by omega⟩
    have := hYsum1 s hsY
    omega
  have hK3' : (s = p ∨ s = q) → rc s ≤ 1 := by
    intro hs
    by_contra hlt
    push_neg at hlt
    have hsY : s ∈ Y := (memY s).2 ⟨hsU, by omega⟩
    have := hUY1 hs
    have := hYsum1 s hsY
    omega
  have hT : ∀ r r', ((r = p ∧ r' = q) ∨ (r = q ∧ r' = p)) → ∀ u, ¬ Two C w r u := by
    intro r r' hrr' u hTwo
    have hsr : Reach C w s r := by rcases hrr' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
    have hsr' : Reach C w s r' := by rcases hrr' with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
    have hmax' : ∀ z, Reach C w z r → Reach C w z r' → z ≤ s := by
      rcases hrr' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hmax
      · exact fun z h1 h2 => hmax z h2 h1
    have hinGW : ∀ v, w ≤ v → Reach C w v r → v ∈ GW := by
      intro v hv h
      rcases hrr' with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact (memGW v).2 ⟨hv, Or.inl h⟩
      · exact (memGW v).2 ⟨hv, Or.inr h⟩
    have hinGW' : ∀ v, w ≤ v → Reach C w v r' → v ∈ GW := by
      intro v hv h
      rcases hrr' with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact (memGW v).2 ⟨hv, Or.inr h⟩
      · exact (memGW v).2 ⟨hv, Or.inl h⟩
    have hK3r : (s = r ∨ s = r') → rc s ≤ 1 := by
      intro h
      apply hK3'
      rcases hrr' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact h.symm
    obtain ⟨v1, v2, hv11, hv12, hv21, hv22, hv1r, hv2r, hu1, hu2, hor⟩ := hTwo
    have hv1GW := hinGW v1 hv11 hv1r
    have hv2GW := hinGW v2 hv21 hv2r
    have hrc2 : 2 ≤ rc u := by
      rcases hor with hne | hc
      · exact hread2 u v1 v2 hv1GW hv2GW hne hu1 hu2
      · have h1 := hpos u {v1} (Finset.singleton_subset_iff.2 hv1GW)
        rw [Finset.sum_singleton] at h1
        omega
    have huU : u ∈ U := (memU u).2 (by
      rcases hrr' with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inl (reach_trans (reach_child hv11 hv12 hu1) hv1r)
      · exact Or.inr (reach_trans (reach_child hv11 hv12 hu1) hv1r))
    have hus : u = s := by
      by_contra hne
      have := hK2 u huU hne
      omega
    subst hus
    by_cases h1 : u = r
    · have := reach_le hRB hv1r
      have := reach_lt hRB hv11 hv12 hu1
      omega
    · by_cases h2 : u = r'
      · have := hK3r (Or.inr h2)
        omega
      · obtain ⟨k, hk1, hk2, hk3, hk4⟩ := reach_reader hsr' h2
        have hkGW := hinGW' k hk1 hk3
        have hkr : ¬ Reach C w k r := by
          intro hkr
          have := hmax' k hkr hk3
          have := reach_lt hRB hk1 hk2 hk4
          omega
        have hk1' : k ≠ v1 := fun e => hkr (e ▸ hv1r)
        have hk2' : k ≠ v2 := fun e => hkr (e ▸ hv2r)
        have hck : 0 < (rel C (k - w)).count u := List.count_pos_iff.2 hk4
        rcases hor with hne | hc
        · have h3 := hpos u {v1, v2, k} (by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption)
          rw [Finset.sum_insert (by simp [hne, hk1'.symm]), Finset.sum_pair hk2'.symm] at h3
          have h4 : 0 < (rel C (v1 - w)).count u := List.count_pos_iff.2 hu1
          have h5 : 0 < (rel C (v2 - w)).count u := List.count_pos_iff.2 hu2
          omega
        · have h3 := hpos u {v1, k} (by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption)
          rw [Finset.sum_pair hk1'.symm] at h3
          omega
  have hTc : ∀ u, Reach C w u p → Reach C w u q → Reach C w u s := by
    have key : ∀ d u, s - u = d → Reach C w u p → Reach C w u q → Reach C w u s := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro u hd hup huq
        by_cases hus : u = s
        · rw [hus]
          exact Reach.refl s
        · have hule := hmax u hup huq
          have hsp := reach_le hRB hsP
          have hsq := reach_le hRB hsQ
          have hup' : u ≠ p := by
            intro e
            apply hus
            have := hmax p (e ▸ hup) (e ▸ huq)
            omega
          have huq' : u ≠ q := by
            intro e
            apply hus
            have := hmax q (e ▸ hup) (e ▸ huq)
            omega
          obtain ⟨k1, hk1, hk1p, hk1u⟩ := readerP u hup hup'
          obtain ⟨k2, hk2, hk2q, hk2u⟩ := readerQ u huq huq'
          by_cases hk : k1 = k2
          · subst hk
            have hk1s := hmax k1 hk1p hk2q
            have huk := reach_lt hRB (GWlt k1 hk1).1 (GWlt k1 hk1).2 hk1u
            have := ih (s - k1) (by omega) k1 rfl hk1p hk2q
            exact reach_trans (reach_child (GWlt k1 hk1).1 (GWlt k1 hk1).2 hk1u) this
          · have h1 := hread2 u k1 k2 hk1 hk2 hk hk1u hk2u
            have h2 := hK2 u ((memU u).2 (Or.inl hup)) hus
            omega
    intro u hup huq
    exact key (s - u) u rfl hup huq
  exact ⟨hK0, hK1, hT p q (Or.inl ⟨rfl, rfl⟩), hT q p (Or.inr ⟨rfl, rfl⟩), hTc⟩


theorem forward (n : ℕ) (f g : (Fin n → Bool) → Bool) (sf sg : Finset (Fin n))
    (hsf : ∀ i, i ∈ sf ↔ ∃ x, f x ≠ f (Function.update x i (!(x i))))
    (hsg : ∀ i, i ∈ sg ↔ ∃ x, g x ≠ g (Function.update x i (!(x i))))
    (bits : Finset (Fin n) → (Fin n → Bool) → List Bool)
    (hbl : ∀ S x, (bits S x).length = n)
    (hb1 : ∀ S x (i : Fin n), i ∈ S → (bits S x).getD i false = x i)
    (hA : (sf ∩ sg).Nonempty)
    (H : Bank n (n+2) ((sf ∪ sg).card - 1) (fun x => List.ofFn x ++ [false,true]) f g) :
    ∃ h : (Fin n → Bool) → Bool,
      Bank n (n+2) ((sf ∩ sg).card - 1) (fun x => bits (sf ∩ sg) x ++ [false,true]) h h ∧
      Bank n (n+3) (sf \ sg).card (fun x => bits (sf \ sg) x ++ [h x,false,true]) f f ∧
      Bank n (n+3) (sg \ sf).card (fun x => bits (sg \ sf) x ++ [h x,false,true]) g g := by
  classical
  obtain ⟨C, hF, hRB, hsize, ⟨p, hp⟩, ⟨q, hq⟩, hv⟩ := H
  have hsz : C.gates.length ≤ (sf ∪ sg).card - 1 := hsize
  have hp' : p < n + 2 + C.gates.length := hp
  have hq' : q < n + 2 + C.gates.length := hq
  have hvp : ∀ x, val C n x p = f x := fun x => (hv x).1
  have hvq : ∀ x, val C n x q = g x := fun x => (hv x).2
  have hfP : ∀ i ∈ sf, Reach C (n+2) i.val p :=
    fun i hi => supp_reach C n hRB f p hp' hvp i ((hsf i).1 hi)
  have hgQ : ∀ i ∈ sg, Reach C (n+2) i.val q :=
    fun i hi => supp_reach C n hRB g q hq' hvq i ((hsg i).1 hi)
  obtain ⟨a, ha⟩ := hA
  have haf : a ∈ sf := (Finset.mem_inter.1 ha).1
  have hag : a ∈ sg := (Finset.mem_inter.1 ha).2
  set X := (Finset.range (n + 2 + C.gates.length)).filter
    (fun u => Reach C (n+2) u p ∧ Reach C (n+2) u q) with hX
  have hXne : X.Nonempty := ⟨a.val, by
    simp only [hX, Finset.mem_filter, Finset.mem_range]
    exact ⟨by have := a.isLt; omega, hfP a haf, hgQ a hag⟩⟩
  set s := X.max' hXne with hs
  have hsX : s ∈ X := Finset.max'_mem X hXne
  have hsX' : s < n + 2 + C.gates.length ∧ Reach C (n+2) s p ∧ Reach C (n+2) s q := by
    simpa only [hX, Finset.mem_filter, Finset.mem_range] using hsX
  obtain ⟨hsm, hsP, hsQ⟩ := hsX'
  have hmax : ∀ u, Reach C (n+2) u p → Reach C (n+2) u q → u ≤ s := by
    intro u h1 h2
    apply Finset.le_max'
    simp only [hX, Finset.mem_filter, Finset.mem_range]
    exact ⟨by have := reach_le hRB h1; omega, h1, h2⟩
  set In0 := (sf ∪ sg).image Fin.val with hIn0
  have hIn0card : In0.card = (sf ∪ sg).card :=
    Finset.card_image_of_injective _ Fin.val_injective
  have hScard : 1 ≤ (sf ∪ sg).card := Finset.card_pos.2 ⟨a, Finset.mem_union_left _ haf⟩
  obtain ⟨hK0, hK1, hTp, hTq, hTc⟩ := count_main C (n+2) hRB hF p q s hp' hq' hsP hsQ hmax In0
    (by
      intro u hu
      simp only [hIn0, Finset.mem_image] at hu
      obtain ⟨i, -, rfl⟩ := hu
      have := i.isLt
      omega)
    (by
      intro u hu
      simp only [hIn0, Finset.mem_image, Finset.mem_union] at hu
      obtain ⟨i, hi, rfl⟩ := hu
      rcases hi with hi | hi
      · exact Or.inl (hfP i hi)
      · exact Or.inr (hgQ i hi))
    (by rw [hIn0card]; omega)
  have hnc : ∀ u, (Reach C (n+2) u p ∨ Reach C (n+2) u q) → u < n + 2 → u < n := by
    intro u hu huw
    have := hK0 u hu huw
    simp only [hIn0, Finset.mem_image] at this
    obtain ⟨i, -, rfl⟩ := this
    exact i.isLt
  have hbinP : ∀ v, n + 2 ≤ v → v < n + 2 + C.gates.length → Reach C (n+2) v p →
      ((gateAt C (v - (n+2))).op = GateOp.and ∨ (gateAt C (v - (n+2))).op = GateOp.or) ∧
        (rel C (v - (n+2))).length = 2 := by
    intro v h1 h2 h3
    have hl := hK1 v h1 h2 (Or.inl h3)
    exact ⟨(rel_two C hF (by omega) hl).1, hl⟩
  have hbinQ : ∀ v, n + 2 ≤ v → v < n + 2 + C.gates.length → Reach C (n+2) v q →
      ((gateAt C (v - (n+2))).op = GateOp.and ∨ (gateAt C (v - (n+2))).op = GateOp.or) ∧
        (rel C (v - (n+2))).length = 2 := by
    intro v h1 h2 h3
    have hl := hK1 v h1 h2 (Or.inr h3)
    exact ⟨(rel_two C hF (by omega) hl).1, hl⟩
  have hdisjP : ∀ v, n + 2 ≤ v → v < n + 2 + C.gates.length → Reach C (n+2) v p → ∀ a b,
      rel C (v - (n+2)) = [a, b] → ∀ u, Reach C (n+2) u a → Reach C (n+2) u b → False :=
    fun v h1 h2 h3 a b hab => disj_of_tree C (n+2) hRB p hTp v h1 h2 h3 a b hab
  have hdisjQ : ∀ v, n + 2 ≤ v → v < n + 2 + C.gates.length → Reach C (n+2) v q → ∀ a b,
      rel C (v - (n+2)) = [a, b] → ∀ u, Reach C (n+2) u a → Reach C (n+2) u b → False :=
    fun v h1 h2 h3 a b hab => disj_of_tree C (n+2) hRB q hTq v h1 h2 h3 a b hab
  have hncP : ∀ u, Reach C (n+2) u p → u < n + 2 → u < n := fun u h hw => hnc u (Or.inl h) hw
  have hncQ : ∀ u, Reach C (n+2) u q → u < n + 2 → u < n := fun u h hw => hnc u (Or.inr h) hw
  have essP : ∀ i : Fin n, Reach C (n+2) i.val p → i ∈ sf := by
    intro i hi
    obtain ⟨x, hx⟩ := ess C n hRB p hp' hncP hbinP hdisjP p (Reach.refl p) i hi
    rw [hvp, hvp] at hx
    exact (hsf i).2 ⟨x, hx⟩
  have essQ : ∀ i : Fin n, Reach C (n+2) i.val q → i ∈ sg := by
    intro i hi
    obtain ⟨x, hx⟩ := ess C n hRB q hq' hncQ hbinQ hdisjQ q (Reach.refl q) i hi
    rw [hvq, hvq] at hx
    exact (hsg i).2 ⟨x, hx⟩
  have node : ∀ (r : ℕ) (T : ℕ → Prop) (Λ : Finset ℕ),
      (∀ v, n + 2 ≤ v → v < n + 2 + C.gates.length → Reach C (n+2) v r →
        ((gateAt C (v - (n+2))).op = GateOp.and ∨ (gateAt C (v - (n+2))).op = GateOp.or) ∧
          (rel C (v - (n+2))).length = 2) →
      (∀ v, n + 2 ≤ v → v < n + 2 + C.gates.length → Reach C (n+2) v r → ∀ a b,
        rel C (v - (n+2)) = [a, b] → ∀ u, Reach C (n+2) u a → Reach C (n+2) u b → False) →
      (∀ v, T v → v ∉ Λ → n + 2 ≤ v ∧ v < n + 2 + C.gates.length ∧ Reach C (n+2) v r ∧
        ∀ c ∈ rel C (v - (n+2)), T c) →
      ∀ v, T v → v ∉ Λ → n + 2 ≤ v ∧ v < n + 2 + C.gates.length ∧
        ((gateAt C (v - (n+2))).op = GateOp.and ∨ (gateAt C (v - (n+2))).op = GateOp.or) ∧
        ∃ a b, (gateAt C (v - (n+2))).inputs = [a, b] ∧ T a ∧ T b ∧
          Disjoint (Λ.filter (fun z => Reach C (n+2) z a)) (Λ.filter (fun z => Reach C (n+2) z b)) ∧
          Λ.filter (fun z => Reach C (n+2) z a) ∪ Λ.filter (fun z => Reach C (n+2) z b) ⊆
            Λ.filter (fun z => Reach C (n+2) z v) := by
    intro r T Λ hbin hdisj hT v hTv hvΛ
    obtain ⟨hvn, hvm, hvr, hch⟩ := hT v hTv hvΛ
    obtain ⟨hop, hlen⟩ := hbin v hvn hvm hvr
    obtain ⟨a, b, hab⟩ := List.length_eq_two.1 hlen
    have hinp := (rel_two C hF (by omega) hlen).2
    have ha : a ∈ rel C (v - (n+2)) := by rw [hab]; simp
    have hb : b ∈ rel C (v - (n+2)) := by rw [hab]; simp
    refine ⟨hvn, hvm, hop, a, b, by rw [← hinp, hab], hch a ha, hch b hb, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact hdisj v hvn hvm hvr a b hab z (Finset.mem_filter.1 hz1).2 (Finset.mem_filter.1 hz2).2
    · intro z hz
      rw [Finset.mem_union] at hz
      rcases hz with hz | hz
      · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hz).1,
          reach_trans (Finset.mem_filter.1 hz).2 (reach_child hvn hvm ha)⟩
      · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hz).1,
          reach_trans (Finset.mem_filter.1 hz).2 (reach_child hvn hvm hb)⟩
  refine ⟨fun x => val C n x s, ?_, ?_, ?_⟩
  · set Λ := (Finset.range (n+2)).filter (fun u => Reach C (n+2) u s) with hΛ
    have hΛA : ∀ u ∈ Λ, ∃ hu : u < n, (⟨u, hu⟩ : Fin n) ∈ sf ∩ sg := by
      intro u hu
      simp only [hΛ, Finset.mem_filter, Finset.mem_range] at hu
      have hup := reach_trans hu.2 hsP
      have huq := reach_trans hu.2 hsQ
      have hun := hncP u hup hu.1
      exact ⟨hun, Finset.mem_inter.2 ⟨essP ⟨u, hun⟩ hup, essQ ⟨u, hun⟩ huq⟩⟩
    obtain ⟨C', hF', hR', hsz', o, ho, hvo⟩ := build C (n+2) hRB n
      (fun x => List.ofFn x ++ [false, true]) (fun x => raw_len x)
      (n+2) (fun x => bits (sf ∩ sg) x ++ [false, true]) (fun x => by simp [hbl])
      Λ id (fun v => Reach C (n+2) v s) (fun v => Λ.filter (fun z => Reach C (n+2) z v))
      (by
        intro u hu
        obtain ⟨hun, huA⟩ := hΛA u hu
        refine ⟨by simp only [id]; omega, fun x => ?_⟩
        simp only [id]
        rw [List.getD_append _ _ _ _ (by rw [hbl]; exact hun), hb1 _ x ⟨u, hun⟩ huA]
        exact (val_var C n x hun).symm)
      (by
        intro v hvs hvΛ
        apply Finset.card_pos.2
        exact ⟨v, Finset.mem_filter.2 ⟨hvΛ, Reach.refl v⟩⟩)
      (node p (fun v => Reach C (n+2) v s) Λ hbinP hdisjP (by
        intro v hvs hvΛ
        have hvn : n + 2 ≤ v := by
          by_contra hlt
          apply hvΛ
          simp only [hΛ, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, hvs⟩
        have hvm : v < n + 2 + C.gates.length := by
          have := reach_le hRB hvs
          omega
        exact ⟨hvn, hvm, reach_trans hvs hsP,
          fun c hc => reach_trans (reach_child hvn hvm hc) hvs⟩))
      s (Reach.refl s)
    refine ⟨C', hF', hR', ?_, ⟨o, ho⟩, ⟨o, ho⟩, fun x => ⟨hvo x, hvo x⟩⟩
    have h1 : (Λ.filter (fun z => Reach C (n+2) z s)).card ≤ Λ.card := Finset.card_filter_le _ _
    have h2 : Λ.card ≤ (sf ∩ sg).card := by
      calc Λ.card ≤ ((sf ∩ sg).image Fin.val).card := Finset.card_le_card (by
            intro u hu
            obtain ⟨hun, huA⟩ := hΛA u hu
            exact Finset.mem_image.2 ⟨⟨u, hun⟩, huA, rfl⟩)
        _ ≤ (sf ∩ sg).card := Finset.card_image_le
    show C'.gates.length ≤ _
    omega
  · set Λ0 := (Finset.range n).filter (fun u => Reach C (n+2) u p ∧ ¬ Reach C (n+2) u s) with hΛ0
    set Λ := insert s Λ0 with hΛ
    have hΛB : ∀ u ∈ Λ0, ∃ hu : u < n, (⟨u, hu⟩ : Fin n) ∈ sf \ sg := by
      intro u hu
      simp only [hΛ0, Finset.mem_filter, Finset.mem_range] at hu
      exact ⟨hu.1, Finset.mem_sdiff.2 ⟨essP ⟨u, hu.1⟩ hu.2.1,
        fun hg => hu.2.2 (hTc u hu.2.1 (hgQ ⟨u, hu.1⟩ hg))⟩⟩
    have hsΛ0 : s ∉ Λ0 := by
      intro h
      simp only [hΛ0, Finset.mem_filter, Finset.mem_range] at h
      exact h.2.2 (Reach.refl s)
    obtain ⟨C', hF', hR', hsz', o, ho, hvo⟩ := build C (n+2) hRB n
      (fun x => List.ofFn x ++ [false, true]) (fun x => raw_len x)
      (n+3) (fun x => bits (sf \ sg) x ++ [val C n x s, false, true]) (fun x => by simp [hbl])
      Λ (fun u => if u = s then n else u)
      (fun v => Reach C (n+2) v p ∧ (Reach C (n+2) v s → v = s))
      (fun v => Λ.filter (fun z => Reach C (n+2) z v))
      (by
        intro u hu
        rw [hΛ, Finset.mem_insert] at hu
        rcases hu with rfl | hu
        · refine ⟨by rw [if_pos rfl]; omega, fun x => ?_⟩
          rw [if_pos rfl]
          rw [List.getD_append_right _ _ _ _ (by rw [hbl]), hbl, Nat.sub_self]
          rfl
        · have hus : u ≠ s := fun e => hsΛ0 (e ▸ hu)
          obtain ⟨hun, huB⟩ := hΛB u hu
          refine ⟨by simp only [if_neg hus]; omega, fun x => ?_⟩
          simp only [if_neg hus]
          rw [List.getD_append _ _ _ _ (by rw [hbl]; exact hun), hb1 _ x ⟨u, hun⟩ huB]
          exact (val_var C n x hun).symm)
      (by
        intro v hvs hvΛ
        apply Finset.card_pos.2
        exact ⟨v, Finset.mem_filter.2 ⟨hvΛ, Reach.refl v⟩⟩)
      (node p (fun v => Reach C (n+2) v p ∧ (Reach C (n+2) v s → v = s)) Λ hbinP hdisjP (by
        intro v hTv hvΛ
        have hvs : v ≠ s := fun e => hvΛ (by rw [e, hΛ]; exact Finset.mem_insert_self _ _)
        have hvs' : ¬ Reach C (n+2) v s := fun h => hvs (hTv.2 h)
        have hvn : n + 2 ≤ v := by
          by_contra hlt
          have hvn' := hncP v hTv.1 (by omega)
          apply hvΛ
          rw [hΛ, Finset.mem_insert]
          right
          simp only [hΛ0, Finset.mem_filter, Finset.mem_range]
          exact ⟨hvn', hTv.1, hvs'⟩
        have hvm : v < n + 2 + C.gates.length := by
          have := reach_le hRB hTv.1
          omega
        refine ⟨hvn, hvm, hTv.1, fun c hc => ⟨reach_trans (reach_child hvn hvm hc) hTv.1, ?_⟩⟩
        intro hcs
        exact e3_of_tree C (n+2) p s hTp hsP v hvn hvm hTv.1 hvs' c hc hcs))
      p ⟨Reach.refl p, fun h => le_antisymm (reach_le hRB h) (reach_le hRB hsP)⟩
    refine ⟨C', hF', hR', ?_, ⟨o, ho⟩, ⟨o, ho⟩, fun x => ⟨(hvo x).trans (hvp x), (hvo x).trans (hvp x)⟩⟩
    have h1 : (Λ.filter (fun z => Reach C (n+2) z p)).card ≤ Λ.card := Finset.card_filter_le _ _
    have h2 : Λ.card ≤ Λ0.card + 1 := Finset.card_insert_le _ _
    have h3 : Λ0.card ≤ (sf \ sg).card := by
      calc Λ0.card ≤ ((sf \ sg).image Fin.val).card := Finset.card_le_card (by
            intro u hu
            obtain ⟨hun, huB⟩ := hΛB u hu
            exact Finset.mem_image.2 ⟨⟨u, hun⟩, huB, rfl⟩)
        _ ≤ (sf \ sg).card := Finset.card_image_le
    show C'.gates.length ≤ _
    omega
  · set Λ0 := (Finset.range n).filter (fun u => Reach C (n+2) u q ∧ ¬ Reach C (n+2) u s) with hΛ0
    set Λ := insert s Λ0 with hΛ
    have hΛD : ∀ u ∈ Λ0, ∃ hu : u < n, (⟨u, hu⟩ : Fin n) ∈ sg \ sf := by
      intro u hu
      simp only [hΛ0, Finset.mem_filter, Finset.mem_range] at hu
      exact ⟨hu.1, Finset.mem_sdiff.2 ⟨essQ ⟨u, hu.1⟩ hu.2.1,
        fun hf => hu.2.2 (hTc u (hfP ⟨u, hu.1⟩ hf) hu.2.1)⟩⟩
    have hsΛ0 : s ∉ Λ0 := by
      intro h
      simp only [hΛ0, Finset.mem_filter, Finset.mem_range] at h
      exact h.2.2 (Reach.refl s)
    obtain ⟨C', hF', hR', hsz', o, ho, hvo⟩ := build C (n+2) hRB n
      (fun x => List.ofFn x ++ [false, true]) (fun x => raw_len x)
      (n+3) (fun x => bits (sg \ sf) x ++ [val C n x s, false, true]) (fun x => by simp [hbl])
      Λ (fun u => if u = s then n else u)
      (fun v => Reach C (n+2) v q ∧ (Reach C (n+2) v s → v = s))
      (fun v => Λ.filter (fun z => Reach C (n+2) z v))
      (by
        intro u hu
        rw [hΛ, Finset.mem_insert] at hu
        rcases hu with rfl | hu
        · refine ⟨by rw [if_pos rfl]; omega, fun x => ?_⟩
          rw [if_pos rfl]
          rw [List.getD_append_right _ _ _ _ (by rw [hbl]), hbl, Nat.sub_self]
          rfl
        · have hus : u ≠ s := fun e => hsΛ0 (e ▸ hu)
          obtain ⟨hun, huD⟩ := hΛD u hu
          refine ⟨by simp only [if_neg hus]; omega, fun x => ?_⟩
          simp only [if_neg hus]
          rw [List.getD_append _ _ _ _ (by rw [hbl]; exact hun), hb1 _ x ⟨u, hun⟩ huD]
          exact (val_var C n x hun).symm)
      (by
        intro v hvs hvΛ
        apply Finset.card_pos.2
        exact ⟨v, Finset.mem_filter.2 ⟨hvΛ, Reach.refl v⟩⟩)
      (node q (fun v => Reach C (n+2) v q ∧ (Reach C (n+2) v s → v = s)) Λ hbinQ hdisjQ (by
        intro v hTv hvΛ
        have hvs : v ≠ s := fun e => hvΛ (by rw [e, hΛ]; exact Finset.mem_insert_self _ _)
        have hvs' : ¬ Reach C (n+2) v s := fun h => hvs (hTv.2 h)
        have hvn : n + 2 ≤ v := by
          by_contra hlt
          have hvn' := hncQ v hTv.1 (by omega)
          apply hvΛ
          rw [hΛ, Finset.mem_insert]
          right
          simp only [hΛ0, Finset.mem_filter, Finset.mem_range]
          exact ⟨hvn', hTv.1, hvs'⟩
        have hvm : v < n + 2 + C.gates.length := by
          have := reach_le hRB hTv.1
          omega
        refine ⟨hvn, hvm, hTv.1, fun c hc => ⟨reach_trans (reach_child hvn hvm hc) hTv.1, ?_⟩⟩
        intro hcs
        exact e3_of_tree C (n+2) q s hTq hsQ v hvn hvm hTv.1 hvs' c hc hcs))
      q ⟨Reach.refl q, fun h => le_antisymm (reach_le hRB h) (reach_le hRB hsQ)⟩
    refine ⟨C', hF', hR', ?_, ⟨o, ho⟩, ⟨o, ho⟩, fun x => ⟨(hvo x).trans (hvq x), (hvo x).trans (hvq x)⟩⟩
    have h1 : (Λ.filter (fun z => Reach C (n+2) z q)).card ≤ Λ.card := Finset.card_filter_le _ _
    have h2 : Λ.card ≤ Λ0.card + 1 := Finset.card_insert_le _ _
    have h3 : Λ0.card ≤ (sg \ sf).card := by
      calc Λ0.card ≤ ((sg \ sf).image Fin.val).card := Finset.card_le_card (by
            intro u hu
            obtain ⟨hun, huD⟩ := hΛD u hu
            exact Finset.mem_image.2 ⟨⟨u, hun⟩, huD, rfl⟩)
        _ ≤ (sg \ sf).card := Finset.card_image_le
    show C'.gates.length ≤ _
    omega

theorem forward' (n : ℕ) {dec : DecidableEq (Fin n)} (f g : (Fin n → Bool) → Bool)
    (sf sg : Finset (Fin n))
    (hsf : ∀ i, i ∈ sf ↔ ∃ x, f x ≠ f (Function.update x i (!(x i))))
    (hsg : ∀ i, i ∈ sg ↔ ∃ x, g x ≠ g (Function.update x i (!(x i))))
    (bits : Finset (Fin n) → (Fin n → Bool) → List Bool)
    (hbl : ∀ S x, (bits S x).length = n)
    (hb1 : ∀ S x (i : Fin n), i ∈ S → (bits S x).getD i false = x i)
    (hA : (sf ∩ sg).Nonempty)
    (H : Bank n (n+2) ((sf ∪ sg).card - 1) (fun x => List.ofFn x ++ [false,true]) f g) :
    ∃ h : (Fin n → Bool) → Bool,
      Bank n (n+2) ((sf ∩ sg).card - 1) (fun x => bits (sf ∩ sg) x ++ [false,true]) h h ∧
      Bank n (n+3) (sf \ sg).card (fun x => bits (sf \ sg) x ++ [h x,false,true]) f f ∧
      Bank n (n+3) (sg \ sf).card (fun x => bits (sg \ sf) x ++ [h x,false,true]) g g := by
  obtain rfl : dec = instDecidableEqFin n := Subsingleton.elim _ _
  exact forward n f g sf sg hsf hsg bits hbl hb1 hA H

theorem mem_filter_any {α : Type} {p : α → Prop} {dp : DecidablePred p} (s : Finset α) (a : α) :
    a ∈ @Finset.filter α p dp s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter α p dp s a

theorem card_id (n : ℕ) {dec : DecidableEq (Fin n)} (s t : Finset (Fin n))
    (h : (s ∩ t).Nonempty) :
    (s ∩ t).card - 1 + (s \ t).card + (t \ s).card ≤ (s ∪ t).card - 1 := by
  obtain rfl : dec = instDecidableEqFin n := Subsingleton.elim _ _
  have e1 := Finset.card_union_add_card_inter s t
  have e2 := Finset.card_sdiff_add_card_inter s t
  have e3 := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm] at e3
  have e4 := Finset.card_pos.2 h
  omega

end PEqualNP.Outside.L_lib_2099

theorem PEqualNP.Outside.L_lib_2099 : (
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  ∀ (n : Nat) (f g : (Fin n → Bool) → Bool),
    let support := fun (u : (Fin n → Bool) → Bool) =>
      (Finset.univ : Finset (Fin n)).filter (fun i =>
        ∃ x : Fin n → Bool, u x ≠ u (Function.update x i (!(x i))))
    let A := support f ∩ support g
    let B := support f \ support g
    let D := support g \ support f
    let bits := fun (S : Finset (Fin n)) (x : Fin n → Bool) =>
      List.ofFn (fun i : Fin n => if i ∈ S then x i else false)
    let bank := fun (w b : Nat) (raw : (Fin n → Bool) → List Bool)
        (u v : (Fin n → Bool) → Bool) =>
      ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack w C ∧ C.size ≤ b ∧
        ∃ p q : Fin (w+C.size), ∀ x : Fin n → Bool,
          let z := C.wires (raw x)
          z.getD p.val false = u x ∧ z.getD q.val false = v x
    A.Nonempty →
      (bank (n+2) ((support f ∪ support g).card-1) (fun x => List.ofFn x ++ [false,true]) f g ↔
        ∃ h : (Fin n → Bool) → Bool,
          bank (n+2) (A.card-1) (fun x => bits A x ++ [false,true]) h h ∧
          bank (n+3) B.card (fun x => bits B x ++ [h x,false,true]) f f ∧
          bank (n+3) D.card (fun x => bits D x ++ [h x,false,true]) g g)
  ) := by
  intro n f g support A B D bits bank hA
  have hsupp : ∀ (u : (Fin n → Bool) → Bool) (i : Fin n),
      i ∈ support u ↔ ∃ x, u x ≠ u (@Function.update (Fin n) (fun _ => Bool)
        (fun a b => Classical.propDecidable (a = b)) x i (!(x i))) := by
    intro u i
    exact ⟨fun h => ((PEqualNP.Outside.L_lib_2099.mem_filter_any _ i).1 h).2,
      fun h => (PEqualNP.Outside.L_lib_2099.mem_filter_any _ i).2 ⟨Finset.mem_univ _, h⟩⟩
  have hbl : ∀ (S : Finset (Fin n)) (x : Fin n → Bool), (bits S x).length = n := by
    intro S x
    change (List.ofFn _).length = n
    simp
  have hb1 : ∀ (S : Finset (Fin n)) (x : Fin n → Bool) (i : Fin n), i ∈ S →
      (bits S x).getD i false = x i := by
    intro S x i hi
    change (List.ofFn _).getD i false = x i
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    simp [hi]
  have hb0 : ∀ (S : Finset (Fin n)) (x : Fin n → Bool) (i : Fin n), i ∉ S →
      (bits S x).getD i false = false := by
    intro S x i hi
    change (List.ofFn _).getD i false = false
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    simp [hi]
  constructor
  · intro H
    exact PEqualNP.Outside.L_lib_2099.forward' n f g (support f) (support g) (hsupp f) (hsupp g)
      bits hbl hb1 hA H
  · rintro ⟨h, H1, H2, H3⟩
    exact PEqualNP.Outside.L_lib_2099.reverse n f g h A B D bits hbl hb1 hb0 _ _ _ H1 H2 H3 _
      (PEqualNP.Outside.L_lib_2099.card_id n (support f) (support g) hA)
