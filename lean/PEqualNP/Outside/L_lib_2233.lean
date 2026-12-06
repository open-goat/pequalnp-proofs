import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2233

namespace S2130

lemma exists_min_int {α : Type*} [DecidableEq α] (S : Finset α) (hS : S.Nonempty) (f : α → ℤ) :
    ∃ x ∈ S, ∀ y ∈ S, f x ≤ f y := by
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm, hmin⟩ := ih hs
      by_cases hle : f a ≤ f m
      · refine ⟨a, Finset.mem_insert_self a s, fun y hy => ?_⟩
        rw [Finset.mem_insert] at hy
        rcases hy with rfl | hy
        · exact le_refl _
        · exact le_trans hle (hmin y hy)
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun y hy => ?_⟩
        rw [Finset.mem_insert] at hy
        rcases hy with rfl | hy
        · omega
        · exact hmin y hy
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨a, Finset.mem_singleton_self a, fun y hy => by rw [Finset.mem_singleton.1 hy]⟩

def pathEdges {V : Type*} : List V → List (V × V)
  | [] => []
  | [_] => []
  | a :: b :: tl => (a, b) :: pathEdges (b :: tl)

lemma mem_pathEdges_append_right {V : Type*} (M N : List V) {e : V × V}
    (he : e ∈ pathEdges N) : e ∈ pathEdges (M ++ N) := by
  induction M with
  | nil => exact he
  | cons a tl ih =>
    cases h : tl ++ N with
    | nil =>
      have : N = [] := (List.append_eq_nil_iff.1 h).2
      subst this; cases he
    | cons b r =>
      have h1 : (a :: tl) ++ N = a :: b :: r := by simp [h]
      rw [h1, pathEdges]
      exact List.mem_cons_of_mem _ (h ▸ ih)

lemma mem_pathEdges_append_singleton {V : Type*} (L : List V) (c : V) {e : V × V}
    (he : e ∈ pathEdges (L ++ [c])) : e ∈ pathEdges L ∨ (L.getLast? = some e.1 ∧ e.2 = c) := by
  induction L with
  | nil => simp [pathEdges] at he
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.cons_append, List.nil_append, pathEdges, List.mem_cons, List.not_mem_nil,
        or_false] at he
      right
      cases he
      exact ⟨rfl, rfl⟩
    | cons b tl' =>
      simp only [List.cons_append, pathEdges, List.mem_cons] at he ⊢
      rcases he with rfl | he
      · exact Or.inl (Or.inl rfl)
      · rcases ih he with h1 | ⟨h2, h3⟩
        · exact Or.inl (Or.inr h1)
        · exact Or.inr ⟨by simpa [List.getLast?_cons_cons] using h2, h3⟩

lemma mem_pathEdges_skip_loop {V : Type*} (p1 p2 p3 : List V) (x : V) {e : V × V}
    (he : e ∈ pathEdges (p1 ++ x :: p3)) : e ∈ pathEdges (p1 ++ x :: p2 ++ x :: p3) := by
  induction p1 with
  | nil =>
    have heq : [] ++ x :: p2 ++ x :: p3 = (x :: p2) ++ (x :: p3) := by simp
    rw [heq]
    exact mem_pathEdges_append_right (x :: p2) (x :: p3) he
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.cons_append, List.nil_append, pathEdges, List.mem_cons] at he ⊢
      rcases he with rfl | he
      · exact Or.inl rfl
      · exact Or.inr (mem_pathEdges_append_right (x :: p2) (x :: p3) he)
    | cons b tl' =>
      simp only [List.cons_append, pathEdges, List.mem_cons] at he ⊢
      rcases he with rfl | he
      · exact Or.inl rfl
      · exact Or.inr (ih he)

lemma exists_simple_path {V : Type*} [DecidableEq V] (R : V → V → Prop) {s t : V}
    (h : Relation.ReflTransGen R s t) :
    ∃ L : List V, L.Nodup ∧ L.head? = some s ∧ L.getLast? = some t ∧
      ∀ e ∈ pathEdges L, R e.1 e.2 := by
  have hraw : ∃ L : List V, L.head? = some s ∧ L.getLast? = some t ∧
      ∀ e ∈ pathEdges L, R e.1 e.2 := by
    induction h with
    | refl => exact ⟨[s], rfl, rfl, fun e he => nomatch he⟩
    | @tail b c _ hbc ih =>
      obtain ⟨L, hhd, hlt, hch⟩ := ih
      cases L with
      | nil => cases hhd
      | cons a tl =>
        refine ⟨(a :: tl) ++ [c], by simpa using hhd, by rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c [])]; rfl, fun e he => ?_⟩
        rcases mem_pathEdges_append_singleton (a :: tl) c he with h1 | ⟨h2, h3⟩
        · exact hch e h1
        · rw [hlt] at h2
          cases h2
          cases h3
          exact hbc
  have hmin : ∀ k : ℕ, ∀ L : List V, L.length ≤ k →
      L.head? = some s → L.getLast? = some t → (∀ e ∈ pathEdges L, R e.1 e.2) →
      ∃ L' : List V, L'.Nodup ∧ L'.head? = some s ∧ L'.getLast? = some t ∧
        ∀ e ∈ pathEdges L', R e.1 e.2 := by
    intro k
    induction k with
    | zero =>
      intro L hlen hhd _ _
      cases L with
      | nil => cases hhd
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro L hlen hhd hlt hch
      by_cases hnd : L.Nodup
      · exact ⟨L, hnd, hhd, hlt, hch⟩
      · have hex : ∃ (p1 p2 p3 : List V) (x : V), L = p1 ++ x :: p2 ++ x :: p3 := by
          clear hlen hhd hlt hch ih
          induction L with
          | nil => exact (hnd List.nodup_nil).elim
          | cons a tl ihl =>
            rw [List.nodup_cons] at hnd
            by_cases ha : a ∈ tl
            · obtain ⟨p2, p3, rfl⟩ := List.append_of_mem ha
              exact ⟨[], p2, p3, a, rfl⟩
            · have hnd' : ¬tl.Nodup := fun h => hnd ⟨ha, h⟩
              obtain ⟨p1, p2, p3, x, rfl⟩ := ihl hnd'
              exact ⟨a :: p1, p2, p3, x, rfl⟩
        obtain ⟨p1, p2, p3, x, rfl⟩ := hex
        let L' := p1 ++ x :: p3
        have hlen' : L'.length ≤ k := by
          simp only [L', List.length_append, List.length_cons] at hlen ⊢
          omega
        have hhd' : L'.head? = some s := by
          cases p1 with
          | nil => simpa [L'] using hhd
          | cons a _ => simpa [L'] using hhd
        have hlt' : L'.getLast? = some t := by
          have h1 : (p1 ++ x :: p2 ++ x :: p3).getLast? = (x :: p3).getLast? := by
            have heq : p1 ++ x :: p2 ++ x :: p3 = (p1 ++ x :: p2) ++ (x :: p3) := by simp [List.append_assoc]
            rw [heq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x p3)]
          have h2 : L'.getLast? = (x :: p3).getLast? :=
            List.getLast?_append_of_ne_nil p1 (List.cons_ne_nil x p3)
          rw [h2, ← h1, hlt]
        have hch' : ∀ e ∈ pathEdges L', R e.1 e.2 :=
          fun e he => hch e (mem_pathEdges_skip_loop p1 p2 p3 x he)
        exact ih L' hlen' hhd' hlt' hch'
  obtain ⟨L, hhd, hlt, hch⟩ := hraw
  exact hmin L.length L (le_refl _) hhd hlt hch

lemma pathEdges_nodup_undir {V : Type*} {L : List V} (hnd : L.Nodup) :
    (pathEdges L).Nodup ∧ ∀ u w, (u, w) ∈ pathEdges L → (w, u) ∉ pathEdges L := by
  have hmem_sub : ∀ (M : List V) (e : V × V), e ∈ pathEdges M → e.1 ∈ M ∧ e.2 ∈ M := by
    intro M
    induction M with
    | nil => intro e he; cases he
    | cons a tl ih =>
      cases tl with
      | nil => intro e he; cases he
      | cons b tl' =>
        intro e he
        simp only [pathEdges, List.mem_cons] at he
        rcases he with rfl | he
        · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
        · obtain ⟨h1, h2⟩ := ih e he
          exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
  induction L with
  | nil => exact ⟨List.nodup_nil, fun _ _ h => nomatch h⟩
  | cons a tl ih =>
    cases tl with
    | nil => exact ⟨List.nodup_nil, fun _ _ h => nomatch h⟩
    | cons b tl' =>
      rw [List.nodup_cons] at hnd
      obtain ⟨ih1, ih2⟩ := ih hnd.2
      have hnot_ab : (a, b) ∉ pathEdges (b :: tl') := fun h => hnd.1 (hmem_sub _ _ h).1
      have hnot_ba : (b, a) ∉ pathEdges (b :: tl') := fun h => hnd.1 (hmem_sub _ _ h).2
      have hab : a ≠ b := fun h => hnd.1 (h ▸ List.mem_cons_self)
      refine ⟨List.nodup_cons.2 ⟨hnot_ab, ih1⟩, fun u w huw hwu => ?_⟩
      simp only [pathEdges, List.mem_cons, Prod.mk.injEq] at huw hwu
      rcases huw with ⟨rfl, rfl⟩ | huw
      · rcases hwu with ⟨h1, _⟩ | hwu
        · exact hab h1.symm
        · exact hnot_ba hwu
      · rcases hwu with ⟨rfl, rfl⟩ | hwu
        · exact hnot_ba huw
        · exact ih2 u w huw hwu

lemma pathEdges_degree {V : Type*} [Fintype V] [DecidableEq V] {L : List V}
    {s t : V} (hhd : L.head? = some s) (hlt : L.getLast? = some t) :
    ∀ v : V,
      ((pathEdges L).filter (fun e => e.1 == v)).length -
      ((pathEdges L).filter (fun e => e.2 == v)).length =
        ((if v = s then (1 : ℤ) else 0) - (if v = t then (1 : ℤ) else 0)) := by
  induction L generalizing s with
  | nil => cases hhd
  | cons a tl ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    cases tl with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlt
      subst hlt
      intro v; simp [pathEdges]
    | cons b tl' =>
      have hlt' : (b :: tl').getLast? = some t := by
        simpa [List.getLast?_cons_cons] using hlt
      have ih' := ih rfl hlt'
      intro v
      have hv := ih' v
      simp only [pathEdges, List.filter_cons]
      by_cases hva : a = v <;> by_cases hvb : b = v
      · subst hva; subst hvb
        simp only [beq_self_eq_true, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one] at hv ⊢
        omega
      · subst hva
        have hvb' : (b == a) = false := beq_false_of_ne hvb
        simp only [beq_self_eq_true, hvb', ↓reduceIte, Bool.false_eq_true, List.length_cons,
          Nat.cast_add, Nat.cast_one, if_true, if_neg (Ne.symm hvb)] at hv ⊢
        omega
      · subst hvb
        have hva' : (a == b) = false := beq_false_of_ne hva
        simp only [hva', beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, List.length_cons,
          Nat.cast_add, Nat.cast_one, if_true, if_neg (Ne.symm hva)] at hv ⊢
        omega
      · have hva' : (a == v) = false := beq_false_of_ne hva
        have hvb' : (b == v) = false := beq_false_of_ne hvb
        simp only [hva', hvb', Bool.false_eq_true, ↓reduceIte,
          if_neg (Ne.symm hva), if_neg (Ne.symm hvb)] at hv ⊢
        exact hv

lemma integral_transshipment {V : Type*} [Fintype V] [DecidableEq V]
    (cap : V → V → ℕ) (B : V → ℤ)
    (hsumB : ∑ v : V, B v = 0)
    (hcut : ∀ W : Finset V, ∑ v ∈ W, B v ≤ ∑ u ∈ W, ∑ w ∈ Wᶜ, (cap u w : ℤ)) :
    ∃ φ : V → V → ℕ, (∀ u w, φ u w ≤ cap u w) ∧
      ∀ v : V, (∑ w : V, (φ v w : ℤ)) - (∑ w : V, (φ w v : ℤ)) = B v := by
  classical
  let net : (V → V → ℕ) → V → ℤ := fun φ v => (∑ w : V, (φ v w : ℤ)) - (∑ w : V, (φ w v : ℤ))
  have hnet_sum : ∀ φ, ∑ v : V, net φ v = 0 := by
    intro φ
    simp only [net, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    exact sub_self _
  have hnet_cut : ∀ (φ : V → V → ℕ) (W : Finset V),
      ∑ u ∈ W, net φ u = ∑ u ∈ W, ∑ w ∈ Wᶜ, ((φ u w : ℤ) - (φ w u : ℤ)) := by
    intro φ W
    have hsplit : ∀ f : V → V → ℤ,
        ∑ u ∈ W, ∑ w : V, f u w = (∑ u ∈ W, ∑ w ∈ W, f u w) + (∑ u ∈ W, ∑ w ∈ Wᶜ, f u w) := by
      intro f
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      exact (Finset.sum_add_sum_compl W (f u)).symm
    simp only [net, Finset.sum_sub_distrib]
    rw [hsplit (fun u w => (φ u w : ℤ)), hsplit (fun u w => (φ w u : ℤ))]
    have hdiag : (∑ u ∈ W, ∑ w ∈ W, (φ u w : ℤ)) = ∑ u ∈ W, ∑ w ∈ W, (φ w u : ℤ) :=
      Finset.sum_comm
    rw [hdiag]
    ring
  let defic : (V → V → ℕ) → ℕ := fun φ => ∑ v : V, (B v - net φ v).natAbs
  have hstep : ∀ k : ℕ, ∀ φ : V → V → ℕ, (∀ u w, φ u w ≤ cap u w) → defic φ ≤ k →
      ∃ ψ : V → V → ℕ, (∀ u w, ψ u w ≤ cap u w) ∧ ∀ v : V, net ψ v = B v := by
    intro k
    induction k with
    | zero =>
      intro φ hcap hdef
      refine ⟨φ, hcap, fun v => ?_⟩
      have h0 : defic φ = 0 := by omega
      have hv0 := Finset.sum_eq_zero_iff.1 h0 v (Finset.mem_univ v)
      have hsub : B v - net φ v = 0 := Int.natAbs_eq_zero.1 hv0
      omega
    | succ k ih =>
      intro φ hcap hdef
      by_cases hdone : defic φ = 0
      · exact ih φ hcap (by omega)
      · have hex_s : ∃ s : V, net φ s < B s := by
          by_contra hall
          have hge : ∀ v : V, B v ≤ net φ v := fun v => by
            by_contra hlt; exact hall ⟨v, by omega⟩
          have hsum_eq : ∑ v : V, (net φ v - B v) = 0 := by
            rw [Finset.sum_sub_distrib, hnet_sum φ, hsumB, sub_self]
          have hall_eq : ∀ v : V, net φ v = B v := by
            intro v
            by_contra hne
            have hpos : 0 < net φ v - B v := by have := hge v; omega
            have hsum_pos : 0 < ∑ u : V, (net φ u - B u) := by
              have h1 : (∑ u ∈ (Finset.univ.erase v), (0 : ℤ)) ≤ ∑ u ∈ (Finset.univ.erase v), (net φ u - B u) :=
                Finset.sum_le_sum (fun u _ => by have := hge u; omega)
              rw [Finset.sum_const_zero] at h1
              have h2 := Finset.add_sum_erase Finset.univ (fun u => net φ u - B u) (Finset.mem_univ v)
              omega
            omega
          apply hdone
          apply Finset.sum_eq_zero
          intro v _; rw [hall_eq v, sub_self]; rfl
        let Res : V → V → Prop := fun u w => φ u w < cap u w ∨ 0 < φ w u
        let W : Finset V := Finset.univ.filter (fun w => ∃ s : V, net φ s < B s ∧ Relation.ReflTransGen Res s w)
        by_cases hreach_t : ∃ t ∈ W, B t < net φ t
        · obtain ⟨t, htW, hBt⟩ := hreach_t
          obtain ⟨s, hBs, hpath⟩ := (Finset.mem_filter.1 htW).2
          obtain ⟨L, hnd, hhd, hlt, hE_res⟩ := exists_simple_path Res hpath
          obtain ⟨hE_nd, hE_anti⟩ := pathEdges_nodup_undir hnd
          let E : List (V × V) := pathEdges L
          let fwd : V → V → Bool := fun u w => decide ((u, w) ∈ E ∧ φ u w < cap u w)
          let bwd : V → V → Bool := fun u w => decide ((w, u) ∈ E ∧ ¬(φ w u < cap w u))
          let φ' : V → V → ℕ := fun u w =>
            if fwd u w then φ u w + 1
            else if bwd u w then φ u w - 1
            else φ u w
          have hdisj_fb : ∀ u w, ¬(fwd u w = true ∧ bwd u w = true) := by
            intro u w ⟨hf, hb⟩
            simp only [fwd, bwd, decide_eq_true_eq] at hf hb
            exact hE_anti u w hf.1 hb.1
          have hcap' : ∀ u w, φ' u w ≤ cap u w := by
            intro u w
            dsimp only [φ']
            split_ifs with h1 h2
            · simp only [fwd, decide_eq_true_eq] at h1; omega
            · have := hcap u w; omega
            · exact hcap u w
          have hdiff : ∀ u w, (φ' u w : ℤ) - (φ u w : ℤ) =
              (if fwd u w then 1 else 0) - (if bwd u w then 1 else 0) := by
            intro u w
            dsimp only [φ']
            by_cases hf : fwd u w = true
            · have hb : bwd u w = false := by
                cases h : bwd u w
                · rfl
                · exfalso; exact hdisj_fb u w ⟨hf, h⟩
              simp [hf, hb]
            · have hf' : fwd u w = false := by cases h : fwd u w <;> simp_all
              by_cases hb : bwd u w = true
              · have hpos : 0 < φ u w := by
                  simp only [bwd, decide_eq_true_eq] at hb
                  rcases hE_res (w, u) hb.1 with hlt_c | hpos
                  · exact (hb.2 hlt_c).elim
                  · exact hpos
                simp only [hf', hb, Bool.false_eq_true, ↓reduceIte]
                omega
              · have hb' : bwd u w = false := by cases h : bwd u w <;> simp_all
                simp [hf', hb']
          have hnet_diff : ∀ v : V, net φ' v - net φ v =
              (if v = s then 1 else 0) - (if v = t then 1 else 0) := by
            intro v
            have h1 : net φ' v - net φ v =
                (∑ w : V, ((φ' v w : ℤ) - (φ v w : ℤ))) - (∑ w : V, ((φ' w v : ℤ) - (φ w v : ℤ))) := by
              simp only [net, Finset.sum_sub_distrib]; ring
            rw [h1]
            have hterm : ∀ w : V,
                (((φ' v w : ℤ) - (φ v w : ℤ)) - ((φ' w v : ℤ) - (φ w v : ℤ))) =
                (if (v, w) ∈ E then (1 : ℤ) else 0) - (if (w, v) ∈ E then (1 : ℤ) else 0) := by
              intro w
              rw [hdiff v w, hdiff w v]
              by_cases hvw : (v, w) ∈ E
              · have hwv : (w, v) ∉ E := hE_anti v w hvw
                have hfb1 : bwd v w = false := by simp [bwd, hwv]
                have hfb2 : fwd w v = false := by simp [fwd, hwv]
                by_cases hlt_c : φ v w < cap v w
                · have hf1 : fwd v w = true := by simp [fwd, hvw, hlt_c]
                  have hb2 : bwd w v = false := by simp [bwd, hvw, hlt_c]
                  simp [hvw, hwv, hf1, hfb1, hfb2, hb2]
                · have hf1 : fwd v w = false := decide_eq_false (fun h => hlt_c h.2)
                  have hb2 : bwd w v = true := decide_eq_true ⟨hvw, hlt_c⟩
                  simp [hvw, hwv, hf1, hfb1, hfb2, hb2]
              · by_cases hwv : (w, v) ∈ E
                · have hfb1 : fwd v w = false := by simp [fwd, hvw]
                  have hfb2 : bwd w v = false := by simp [bwd, hvw]
                  by_cases hlt_c : φ w v < cap w v
                  · have hb1 : bwd v w = false := by simp [bwd, hwv, hlt_c]
                    have hf2 : fwd w v = true := by simp [fwd, hwv, hlt_c]
                    simp [hvw, hwv, hfb1, hb1, hf2, hfb2]
                  · have hb1 : bwd v w = true := decide_eq_true ⟨hwv, hlt_c⟩
                    have hf2 : fwd w v = false := decide_eq_false (fun h => hlt_c h.2)
                    simp [hvw, hwv, hfb1, hb1, hf2, hfb2]
                · have hf1 : fwd v w = false := decide_eq_false (fun h => hvw h.1)
                  have hb1 : bwd v w = false := decide_eq_false (fun h => hwv h.1)
                  have hf2 : fwd w v = false := decide_eq_false (fun h => hwv h.1)
                  have hb2 : bwd w v = false := decide_eq_false (fun h => hvw h.1)
                  simp [hvw, hwv, hf1, hb1, hf2, hb2]
            have hcomb : (∑ w : V, ((φ' v w : ℤ) - (φ v w : ℤ))) - (∑ w : V, ((φ' w v : ℤ) - (φ w v : ℤ))) =
                ∑ w : V, (((φ' v w : ℤ) - (φ v w : ℤ)) - ((φ' w v : ℤ) - (φ w v : ℤ))) := by
              symm; exact Finset.sum_sub_distrib _ _
            rw [hcomb]
            simp_rw [hterm]
            rw [Finset.sum_sub_distrib]
            have hcnt1 : (∑ w : V, (if (v, w) ∈ E then (1 : ℤ) else 0)) =
                ((E.filter (fun e => e.1 == v)).length : ℤ) := by
              have hcard : (Finset.univ.filter (fun w : V => (v, w) ∈ E)).card =
                  (E.filter (fun e => e.1 == v)).length := by
                have hnd_f : (E.filter (fun e => e.1 == v)).Nodup := hE_nd.filter _
                rw [← List.toFinset_card_of_nodup hnd_f]
                apply Finset.card_bij (fun w _ => (v, w))
                · intro w hw
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter, beq_self_eq_true, and_true] at hw ⊢
                  exact hw
                · intro w1 _ w2 _ h; exact (Prod.mk.inj h).2
                · intro e he
                  simp only [List.mem_toFinset, List.mem_filter, beq_iff_eq] at he
                  exact ⟨e.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [← he.2]; exact he.1⟩, Prod.ext he.2.symm rfl⟩
              rw [Finset.sum_boole, hcard]
            have hcnt2 : (∑ w : V, (if (w, v) ∈ E then (1 : ℤ) else 0)) =
                ((E.filter (fun e => e.2 == v)).length : ℤ) := by
              have hcard : (Finset.univ.filter (fun w : V => (w, v) ∈ E)).card =
                  (E.filter (fun e => e.2 == v)).length := by
                have hnd_f : (E.filter (fun e => e.2 == v)).Nodup := hE_nd.filter _
                rw [← List.toFinset_card_of_nodup hnd_f]
                apply Finset.card_bij (fun w _ => (w, v))
                · intro w hw
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filter, beq_self_eq_true, and_true] at hw ⊢
                  exact hw
                · intro w1 _ w2 _ h; exact (Prod.mk.inj h).1
                · intro e he
                  simp only [List.mem_toFinset, List.mem_filter, beq_iff_eq] at he
                  exact ⟨e.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [← he.2]; exact he.1⟩, Prod.ext rfl he.2.symm⟩
              rw [Finset.sum_boole, hcard]
            rw [hcnt1, hcnt2]
            exact pathEdges_degree hhd hlt v
          have hst_ne : s ≠ t := fun h => by subst h; omega
          have hdef_lt : defic φ' < defic φ := by
            have hpt : ∀ v : V, (B v - net φ' v).natAbs ≤ (B v - net φ v).natAbs := by
              intro v
              have hd := hnet_diff v
              by_cases hvs : v = s
              · subst hvs; rw [if_pos rfl, if_neg hst_ne] at hd; omega
              · by_cases hvt : v = t
                · subst hvt; rw [if_neg (Ne.symm hst_ne), if_pos rfl] at hd; omega
                · rw [if_neg hvs, if_neg hvt] at hd
                  have : net φ' v = net φ v := by omega
                  rw [this]
            have hstrict : (B s - net φ' s).natAbs < (B s - net φ s).natAbs := by
              have hd := hnet_diff s
              rw [if_pos rfl, if_neg hst_ne] at hd
              omega
            exact Finset.sum_lt_sum (fun v _ => hpt v) ⟨s, Finset.mem_univ s, hstrict⟩
          exact ih φ' hcap' (by omega)
        · exfalso
          obtain ⟨s, hBs⟩ := hex_s
          have hsW : s ∈ W := Finset.mem_filter.2 ⟨Finset.mem_univ s, ⟨s, hBs, Relation.ReflTransGen.refl⟩⟩
          have hle_W : ∀ v ∈ W, net φ v ≤ B v := fun v hv => by
            by_contra hgt; exact hreach_t ⟨v, hv, by omega⟩
          have hsum_lt : ∑ v ∈ W, net φ v < ∑ v ∈ W, B v :=
            Finset.sum_lt_sum hle_W ⟨s, hsW, hBs⟩
          have hsat_cut : ∑ u ∈ W, ∑ w ∈ Wᶜ, ((φ u w : ℤ) - (φ w u : ℤ)) =
              ∑ u ∈ W, ∑ w ∈ Wᶜ, (cap u w : ℤ) := by
            apply Finset.sum_congr rfl
            intro u hu
            apply Finset.sum_congr rfl
            intro w hw
            have hwNot : w ∉ W := Finset.mem_compl.1 hw
            have hno_res : ¬Res u w := by
              intro hres
              obtain ⟨s0, hBs0, hp0⟩ := (Finset.mem_filter.1 hu).2
              exact hwNot (Finset.mem_filter.2 ⟨Finset.mem_univ w, ⟨s0, hBs0, hp0.tail hres⟩⟩)
            have h1 : φ u w = cap u w := by
              have := hcap u w
              have hnot : ¬(φ u w < cap u w) := fun h => hno_res (Or.inl h)
              omega
            have h2 : φ w u = 0 := by
              have hnot : ¬(0 < φ w u) := fun h => hno_res (Or.inr h)
              omega
            rw [h1, h2]; simp
          have hcutW := hcut W
          rw [hnet_cut φ W, hsat_cut] at hsum_lt
          omega
  exact hstep (defic (fun _ _ => 0)) (fun _ _ => 0) (fun _ _ => Nat.zero_le _) (le_refl _)

def step3 (u v : Fin 3) : ℤ := if (u.val + 1) % 3 = v.val then 1 else -1

lemma step3_mod {u v : Fin 3} (hne : u ≠ v) :
    ((u.val : ℤ) + step3 u v) % 3 = (v.val : ℤ) := by
  have hu := u.isLt; have hv := v.isLt
  have hne' : u.val ≠ v.val := fun h => hne (Fin.ext h)
  unfold step3
  split_ifs <;> omega

lemma step3_of_mod {u v : Fin 3} {d : ℤ} (hd : d = 1 ∨ d = -1)
    (hmod : ((u.val : ℤ) + d) % 3 = (v.val : ℤ)) :
    u ≠ v ∧ step3 u v = d := by
  have hu := u.isLt; have hv := v.isLt
  unfold step3
  rcases hd with rfl | rfl
  · constructor
    · intro h; subst h; omega
    · rw [if_pos (by omega)]
  · constructor
    · intro h; subst h; omega
    · rw [if_neg (by omega)]

lemma fin3_eq_of_step {u v1 v2 : Fin 3} (h1 : u ≠ v1) (h2 : u ≠ v2)
    (hs : step3 u v1 = step3 u v2) : v1 = v2 := by
  have m1 := step3_mod h1
  have m2 := step3_mod h2
  rw [hs] at m1
  ext; omega

lemma square_circ_zero (c00 c10 c11 c01 : Fin 3)
    (h1 : c00 ≠ c10) (h2 : c10 ≠ c11) (h3 : c01 ≠ c11) (h4 : c00 ≠ c01) :
    step3 c00 c10 + step3 c10 c11 - step3 c01 c11 - step3 c00 c01 = 0 := by
  have a := step3_mod h1
  have b := step3_mod h2
  have c := step3_mod h3
  have d := step3_mod h4
  have h00 := c00.isLt; have h10 := c10.isLt; have h11 := c11.isLt; have h01 := c01.isLt
  unfold step3 at a b c d ⊢
  split_ifs at a b c d ⊢ <;> omega

def cellCirc (hx hy : ℕ → ℕ → ℤ) (x y : ℕ) : ℤ :=
  hx x y + hy (x + 1) y - hx x (y + 1) - hy x y

lemma sum_cellCirc_rect (hx hy : ℕ → ℕ → ℤ) (x0 y0 lx ly : ℕ) :
    (∑ i ∈ Finset.range lx, ∑ j ∈ Finset.range ly, cellCirc hx hy (x0 + i) (y0 + j)) =
      (∑ i ∈ Finset.range lx, (hx (x0 + i) y0 - hx (x0 + i) (y0 + ly))) +
      (∑ j ∈ Finset.range ly, (hy (x0 + lx) (y0 + j) - hy x0 (y0 + j))) := by
  have h1 : ∀ i, ∑ j ∈ Finset.range ly, (hx (x0 + i) (y0 + j) - hx (x0 + i) (y0 + j + 1)) =
      hx (x0 + i) y0 - hx (x0 + i) (y0 + ly) := by
    intro i
    induction ly with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have : y0 + k + 1 = y0 + (k + 1) := by omega
      rw [this]; ring
  have h2 : ∀ j, ∑ i ∈ Finset.range lx, (hy (x0 + i + 1) (y0 + j) - hy (x0 + i) (y0 + j)) =
      hy (x0 + lx) (y0 + j) - hy x0 (y0 + j) := by
    intro j
    induction lx with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have : x0 + k + 1 = x0 + (k + 1) := by omega
      rw [this]; ring
  have hsplit : ∀ i j, cellCirc hx hy (x0 + i) (y0 + j) =
      (hx (x0 + i) (y0 + j) - hx (x0 + i) (y0 + j + 1)) +
      (hy (x0 + i + 1) (y0 + j) - hy (x0 + i) (y0 + j)) := by
    intro i j; unfold cellCirc
    have ha : x0 + i + 1 = x0 + i + 1 := rfl
    have hb : y0 + j + 1 = y0 + j + 1 := rfl
    ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.range lx) (t := Finset.range ly)
    (f := fun i j => hy (x0 + i + 1) (y0 + j) - hy (x0 + i) (y0 + j))]
  simp_rw [h1, h2]

lemma sum_cellCirc_green (D : ℕ) (hD : 0 < D) (hx hy : ℕ → ℕ → ℤ)
    (U : Finset (ℕ × ℕ)) (hU : U ⊆ (Finset.range D) ×ˢ (Finset.range D)) :
    (∑ v ∈ U, cellCirc hx hy v.1 v.2) =
      (∑ i ∈ Finset.range D,
        ((if (i, 0) ∈ U then hx i 0 else 0) + (if (D - 1, i) ∈ U then hy D i else 0) -
         (if (i, D - 1) ∈ U then hx i D else 0) - (if (0, i) ∈ U then hy 0 i else 0))) +
      (∑ v ∈ (Finset.range D) ×ˢ (Finset.range D),
        ((if v.1 + 1 < D then
            (if v ∈ U ∧ (v.1 + 1, v.2) ∉ U then hy (v.1 + 1) v.2
             else if v ∉ U ∧ (v.1 + 1, v.2) ∈ U then -hy (v.1 + 1) v.2
             else 0)
          else 0) +
         (if v.2 + 1 < D then
            (if v ∈ U ∧ (v.1, v.2 + 1) ∉ U then -hx v.1 (v.2 + 1)
             else if v ∉ U ∧ (v.1, v.2 + 1) ∈ U then hx v.1 (v.2 + 1)
             else 0)
          else 0))) := by
  classical
  let cells := (Finset.range D) ×ˢ (Finset.range D)
  have hsumU : (∑ v ∈ U, cellCirc hx hy v.1 v.2) =
      ∑ v ∈ cells, if v ∈ U then cellCirc hx hy v.1 v.2 else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext v
    simp only [Finset.mem_filter]
    exact ⟨fun hv => ⟨hU hv, hv⟩, fun h => h.2⟩
  rw [hsumU]
  have hprod : ∀ g : ℕ → ℕ → ℤ, (∑ v ∈ cells, g v.1 v.2) =
      ∑ x ∈ Finset.range D, ∑ y ∈ Finset.range D, g x y :=
    fun g => Finset.sum_product (Finset.range D) (Finset.range D) (fun v : ℕ × ℕ => g v.1 v.2)
  have hX : ∀ x ∈ Finset.range D,
      (∑ y ∈ Finset.range D, if (x, y) ∈ U then (hx x y - hx x (y + 1)) else 0) =
      (if (x, 0) ∈ U then hx x 0 else 0) - (if (x, D - 1) ∈ U then hx x D else 0) +
      (∑ y ∈ Finset.range D, if y + 1 < D then
        (if (x, y) ∈ U ∧ (x, y + 1) ∉ U then -hx x (y + 1)
         else if (x, y) ∉ U ∧ (x, y + 1) ∈ U then hx x (y + 1)
         else 0) else 0) := by
    intro x hx_mem; clear hx_mem
    obtain ⟨m, rfl⟩ : ∃ m, D = m + 1 := ⟨D - 1, by omega⟩
    clear hU hsumU hD cells hprod
    induction m with
    | zero =>
      simp only [Finset.sum_range_one, Nat.add_sub_cancel, Nat.zero_add, lt_self_iff_false, ↓reduceIte]
      split_ifs <;> ring
    | succ m ih =>
      have hsub : m + 1 + 1 - 1 = m + 1 := by omega
      have hsub0 : m + 1 - 1 = m := by omega
      rw [hsub]
      rw [hsub0] at ih
      conv_lhs => rw [Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [lt_self_iff_false, ↓reduceIte, add_zero]
      have hrew : (∑ y ∈ Finset.range (m + 1), if y + 1 < m + 1 + 1 then
          (if (x, y) ∈ U ∧ (x, y + 1) ∉ U then -hx x (y + 1)
           else if (x, y) ∉ U ∧ (x, y + 1) ∈ U then hx x (y + 1)
           else 0) else 0) =
          (∑ y ∈ Finset.range (m + 1), if y + 1 < m + 1 then
            (if (x, y) ∈ U ∧ (x, y + 1) ∉ U then -hx x (y + 1)
             else if (x, y) ∉ U ∧ (x, y + 1) ∈ U then hx x (y + 1)
             else 0) else 0) +
          (if (x, m) ∈ U ∧ (x, m + 1) ∉ U then -hx x (m + 1)
           else if (x, m) ∉ U ∧ (x, m + 1) ∈ U then hx x (m + 1)
           else 0) := by
        conv_lhs => rw [Finset.sum_range_succ]
        conv_rhs => rw [Finset.sum_range_succ]
        simp only [lt_self_iff_false, ↓reduceIte, add_zero]
        rw [if_pos (by omega : m + 1 < m + 1 + 1)]
        congr 1
        apply Finset.sum_congr rfl
        intro y hy
        rw [Finset.mem_range] at hy
        rw [if_pos (by omega : y + 1 < m + 1 + 1), if_pos (by omega : y + 1 < m + 1)]
      rw [hrew, ih]
      by_cases h1 : (x, m) ∈ U <;> by_cases h2 : (x, m + 1) ∈ U <;> simp [h1, h2] <;> ring
  have hY : ∀ y ∈ Finset.range D,
      (∑ x ∈ Finset.range D, if (x, y) ∈ U then (hy (x + 1) y - hy x y) else 0) =
      (if (D - 1, y) ∈ U then hy D y else 0) - (if (0, y) ∈ U then hy 0 y else 0) +
      (∑ x ∈ Finset.range D, if x + 1 < D then
        (if (x, y) ∈ U ∧ (x + 1, y) ∉ U then hy (x + 1) y
         else if (x, y) ∉ U ∧ (x + 1, y) ∈ U then -hy (x + 1) y
         else 0) else 0) := by
    intro y hy_mem; clear hy_mem
    obtain ⟨m, rfl⟩ : ∃ m, D = m + 1 := ⟨D - 1, by omega⟩
    clear hU hsumU hD cells hprod hX
    induction m with
    | zero =>
      simp only [Finset.sum_range_one, Nat.add_sub_cancel, Nat.zero_add, lt_self_iff_false, ↓reduceIte]
      split_ifs <;> ring
    | succ m ih =>
      have hsub : m + 1 + 1 - 1 = m + 1 := by omega
      have hsub0 : m + 1 - 1 = m := by omega
      rw [hsub]
      rw [hsub0] at ih
      conv_lhs => rw [Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [lt_self_iff_false, ↓reduceIte, add_zero]
      have hrew : (∑ x ∈ Finset.range (m + 1), if x + 1 < m + 1 + 1 then
          (if (x, y) ∈ U ∧ (x + 1, y) ∉ U then hy (x + 1) y
           else if (x, y) ∉ U ∧ (x + 1, y) ∈ U then -hy (x + 1) y
           else 0) else 0) =
          (∑ x ∈ Finset.range (m + 1), if x + 1 < m + 1 then
            (if (x, y) ∈ U ∧ (x + 1, y) ∉ U then hy (x + 1) y
             else if (x, y) ∉ U ∧ (x + 1, y) ∈ U then -hy (x + 1) y
             else 0) else 0) +
          (if (m, y) ∈ U ∧ (m + 1, y) ∉ U then hy (m + 1) y
           else if (m, y) ∉ U ∧ (m + 1, y) ∈ U then -hy (m + 1) y
           else 0) := by
        conv_lhs => rw [Finset.sum_range_succ]
        conv_rhs => rw [Finset.sum_range_succ]
        simp only [lt_self_iff_false, ↓reduceIte, add_zero]
        rw [if_pos (by omega : m + 1 < m + 1 + 1)]
        congr 1
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.mem_range] at hx
        rw [if_pos (by omega : x + 1 < m + 1 + 1), if_pos (by omega : x + 1 < m + 1)]
      rw [hrew, ih]
      by_cases h1 : (m, y) ∈ U <;> by_cases h2 : (m + 1, y) ∈ U <;> simp [h1, h2] <;> ring
  have hcell_split : ∀ v : ℕ × ℕ,
      (if v ∈ U then cellCirc hx hy v.1 v.2 else 0) =
      (if v ∈ U then (hx v.1 v.2 - hx v.1 (v.2 + 1)) else 0) +
      (if v ∈ U then (hy (v.1 + 1) v.2 - hy v.1 v.2) else 0) := by
    intro v; unfold cellCirc; split_ifs <;> ring
  simp_rw [hcell_split, Finset.sum_add_distrib]
  rw [hprod (fun x y => if (x, y) ∈ U then (hx x y - hx x (y + 1)) else 0),
      hprod (fun x y => if (x, y) ∈ U then (hy (x + 1) y - hy x y) else 0)]
  rw [Finset.sum_comm (s := Finset.range D) (t := Finset.range D)
      (f := fun x y => if (x, y) ∈ U then (hy (x + 1) y - hy x y) else 0)]
  have hsumX : (∑ x ∈ Finset.range D, ∑ y ∈ Finset.range D, if (x, y) ∈ U then (hx x y - hx x (y + 1)) else 0) =
      ∑ x ∈ Finset.range D, ((if (x, 0) ∈ U then hx x 0 else 0) - (if (x, D - 1) ∈ U then hx x D else 0) +
        ∑ y ∈ Finset.range D, if y + 1 < D then
          (if (x, y) ∈ U ∧ (x, y + 1) ∉ U then -hx x (y + 1)
           else if (x, y) ∉ U ∧ (x, y + 1) ∈ U then hx x (y + 1)
           else 0) else 0) :=
    Finset.sum_congr rfl hX
  have hsumY : (∑ y ∈ Finset.range D, ∑ x ∈ Finset.range D, if (x, y) ∈ U then (hy (x + 1) y - hy x y) else 0) =
      ∑ y ∈ Finset.range D, ((if (D - 1, y) ∈ U then hy D y else 0) - (if (0, y) ∈ U then hy 0 y else 0) +
        ∑ x ∈ Finset.range D, if x + 1 < D then
          (if (x, y) ∈ U ∧ (x + 1, y) ∉ U then hy (x + 1) y
           else if (x, y) ∉ U ∧ (x + 1, y) ∈ U then -hy (x + 1) y
           else 0) else 0) :=
    Finset.sum_congr rfl hY
  rw [hsumX, hsumY]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.range D) (t := Finset.range D)
      (f := fun y x => if x + 1 < D then
        (if (x, y) ∈ U ∧ (x + 1, y) ∉ U then hy (x + 1) y
         else if (x, y) ∉ U ∧ (x + 1, y) ∈ U then -hy (x + 1) y
         else 0) else 0)]
  rw [← hprod (fun x y => if y + 1 < D then
        (if (x, y) ∈ U ∧ (x, y + 1) ∉ U then -hx x (y + 1)
         else if (x, y) ∉ U ∧ (x, y + 1) ∈ U then hx x (y + 1)
         else 0) else 0),
      ← hprod (fun x y => if x + 1 < D then
        (if (x, y) ∈ U ∧ (x + 1, y) ∉ U then hy (x + 1) y
         else if (x, y) ∉ U ∧ (x + 1, y) ∈ U then -hy (x + 1) y
         else 0) else 0)]
  ring

set_option maxHeartbeats 1600000 in
theorem main_proof (s b l : ℕ) (hs : 2 ≤ s) (hb : 0 < b) (hl : 2 ≤ l) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let p := b + l
    let D := s * p + b
    let C := ℕ → ℕ → Fin 3
    let F := Fin s × Fin s
    let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
    let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
      (x < D → mesh (x + 1) y → f x y ≠ f (x + 1) y) ∧
      (y < D → mesh x (y + 1) → f x y ≠ f x (y + 1))
    let step := fun (u v : Fin 3) => if (u.val + 1) % 3 = v.val then (1 : ℤ) else -1
    let dx := fun (f : C) x y => step (f x y) (f (x + 1) y)
    let dy := fun (f : C) x y => step (f x y) (f x (y + 1))
    let around := fun (f : C) (x y len : ℕ) => ∑ i ∈ Finset.range len,
      (dx f (x + i) y + dy f (x + len) (y + i) - dx f (x + i) (y + len) - dy f x (y + i))
    let loc := fun a : F => (a.1.val * p + b, a.2.val * p + b)
    let cells := (Finset.range D) ×ˢ (Finset.range D)
    let region := fun (U : Finset (ℕ × ℕ)) => U ⊆ cells ∧ ∀ a : F,
      ∀ x < l, ∀ y < l, ((loc a).1 + x, (loc a).2 + y) ∈ U ↔ loc a ∈ U
    let holes := fun U : Finset (ℕ × ℕ) => Finset.univ.filter (fun a : F => loc a ∈ U)
    let crossed := fun (U : Finset (ℕ × ℕ)) (v w : ℕ × ℕ) =>
      if (v ∈ U ↔ w ∈ U) then (0 : ℤ) else 1
    let boundary := fun U : Finset (ℕ × ℕ) => ∑ v ∈ cells,
      ((if v.1 + 1 < D then crossed U v (v.1 + 1, v.2) else 0) +
       (if v.2 + 1 < D then crossed U v (v.1, v.2 + 1) else 0))
    ∀ rim : C, (∀ i < D, rim i 0 ≠ rim (i + 1) 0 ∧ rim i D ≠ rim (i + 1) D ∧
      rim 0 i ≠ rim 0 (i + 1) ∧ rim D i ≠ rim D (i + 1)) →
    let charge := fun U : Finset (ℕ × ℕ) => boundary U + ∑ i ∈ Finset.range D,
      ((if (i, 0) ∈ U then dx rim i 0 else 0) + (if (D - 1, i) ∈ U then dy rim D i else 0) -
       (if (i, D - 1) ∈ U then dx rim i D else 0) - (if (0, i) ∈ U then dy rim 0 i else 0))
    let realizes := fun z : F → ℤ => ∃ f : C, legal f ∧
      (∀ i ≤ D, f i 0 = rim i 0 ∧ f i D = rim i D ∧ f 0 i = rim 0 i ∧ f D i = rim D i) ∧
      ∀ a : F, around f (loc a).1 (loc a).2 l = 6 * z a
    ∃ pick : Finset F → Finset (ℕ × ℕ),
      (∀ S, region (pick S) ∧ holes (pick S) = S ∧
        ∀ U, region U → holes U = S → charge (pick S) ≤ charge U) ∧
      ∀ z, realizes z ↔ (6 * ∑ a, z a) = around rim 0 0 D ∧
        ∀ S : Finset F, 6 * (∑ a ∈ S, z a) ≤ charge (pick S) := by
  classical
  intro p D C F mesh legal step dx dy around loc cells region holes crossed boundary rim hrim charge realizes
  have hstep_eq : step = step3 := by
    funext u v; dsimp only [step, step3]; by_cases h : (u.val + 1) % 3 = v.val <;> simp [h]
  have hholes_iff : ∀ (U : Finset (ℕ × ℕ)) (a : F), a ∈ holes U ↔ loc a ∈ U := fun U a => by
    dsimp only [holes]
    rw [@Finset.mem_filter _ (fun a => loc a ∈ U) (fun a => Classical.propDecidable _)]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ a, h⟩⟩
  have hp_eq : p = b + l := rfl
  have hp_pos : 0 < p := by omega
  have hD_pos : 0 < D := by
    have : 2 * p ≤ s * p := Nat.mul_le_mul_right p hs
    dsimp [D, p] at this ⊢; omega
  let holeBox : F → Finset (ℕ × ℕ) := fun a =>
    ((Finset.range l) ×ˢ (Finset.range l)).image (fun q => ((loc a).1 + q.1, (loc a).2 + q.2))
  have hbox_sub : ∀ a : F, holeBox a ⊆ cells := by
    intro a v hv
    simp only [holeBox, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hv
    obtain ⟨⟨qx, qy⟩, ⟨hqx, hqy⟩, rfl⟩ := hv
    have h1 : (a.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.1.isLt
    have h2 : (a.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.2.isLt
    have hx : a.1.val * p + b + qx < D := by dsimp [D, p] at h1 ⊢; nlinarith only [h1, hqx, hb]
    have hy : a.2.val * p + b + qy < D := by dsimp [D, p] at h2 ⊢; nlinarith only [h2, hqy, hb]
    exact Finset.mem_product.2 ⟨Finset.mem_range.2 hx, Finset.mem_range.2 hy⟩
  have hbox_mem_iff : ∀ (a : F) (v : ℕ × ℕ), v ∈ holeBox a ↔
      v.1 / p = a.1.val ∧ b ≤ v.1 % p ∧ v.2 / p = a.2.val ∧ b ≤ v.2 % p := by
    intro a ⟨vx, vy⟩
    simp only [holeBox, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨qx, qy⟩, ⟨hqx, hqy⟩, rfl, rfl⟩
      have h1 : b + qx < p := by dsimp [p]; omega
      have h2 : b + qy < p := by dsimp [p]; omega
      have hxdiv : (a.1.val * p + (b + qx)) / p = a.1.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt h1, add_zero]
      have hxmod : (a.1.val * p + (b + qx)) % p = b + qx := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
      have hydiv : (a.2.val * p + (b + qy)) / p = a.2.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt h2, add_zero]
      have hymod : (a.2.val * p + (b + qy)) % p = b + qy := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
      have ha1 : a.1.val * p + b + qx = a.1.val * p + (b + qx) := by omega
      have ha2 : a.2.val * p + b + qy = a.2.val * p + (b + qy) := by omega
      dsimp only [loc]
      rw [ha1, ha2, hxdiv, hxmod, hydiv, hymod]
      exact ⟨rfl, by omega, rfl, by omega⟩
    · rintro ⟨hxd, hxm, hyd, hym⟩
      have hxl : vx % p < p := Nat.mod_lt vx hp_pos
      have hyl : vy % p < p := Nat.mod_lt vy hp_pos
      refine ⟨(vx % p - b, vy % p - b), ⟨by omega, by omega⟩, ?_, ?_⟩
      · have hd := Nat.div_add_mod vx p; dsimp only [loc]; rw [hxd, Nat.mul_comm p] at hd; omega
      · have hd := Nat.div_add_mod vy p; dsimp only [loc]; rw [hyd, Nat.mul_comm p] at hd; omega
  have hbox_disj : ∀ a1 a2 : F, a1 ≠ a2 → Disjoint (holeBox a1) (holeBox a2) := by
    intro a1 a2 hne
    rw [Finset.disjoint_left]
    intro v h1 h2
    rw [hbox_mem_iff] at h1 h2
    exact hne (Prod.ext (Fin.ext (h1.1.symm.trans h2.1)) (Fin.ext (h1.2.2.1.symm.trans h2.2.2.1)))
  have hloc_mem : ∀ a : F, loc a ∈ holeBox a := fun a =>
    Finset.mem_image.2 ⟨(0, 0), Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩,
      by simp [loc]⟩
  have hpick_ex : ∀ S : Finset F, ∃ U : Finset (ℕ × ℕ), region U ∧ holes U = S ∧
      ∀ U', region U' → holes U' = S → charge U ≤ charge U' := by
    intro S
    let cands := cells.powerset.filter (fun U => region U ∧ holes U = S)
    have hnonempty : cands.Nonempty := by
      let U0 := S.biUnion holeBox
      refine ⟨U0, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, ⟨?_, ?_⟩, ?_⟩⟩
      · intro v hv
        rw [Finset.mem_biUnion] at hv
        obtain ⟨a, _, ha⟩ := hv
        exact hbox_sub a ha
      · intro v hv
        rw [Finset.mem_biUnion] at hv
        obtain ⟨a, _, ha⟩ := hv
        exact hbox_sub a ha
      · intro a x hx y hy
        simp only [U0, Finset.mem_biUnion]
        constructor
        · rintro ⟨a', ha', hmem⟩
          have hmem_a : ((loc a).1 + x, (loc a).2 + y) ∈ holeBox a :=
            Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨Finset.mem_range.2 hx, Finset.mem_range.2 hy⟩, rfl⟩
          have heq : a' = a := by
            by_contra hne
            exact Finset.disjoint_left.1 (hbox_disj a' a hne) hmem hmem_a
          subst heq
          exact ⟨a', ha', hloc_mem a'⟩
        · rintro ⟨a', ha', hmem⟩
          have heq : a' = a := by
            by_contra hne
            exact Finset.disjoint_left.1 (hbox_disj a' a hne) hmem (hloc_mem a)
          subst heq
          exact ⟨a', ha', Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨Finset.mem_range.2 hx, Finset.mem_range.2 hy⟩, rfl⟩⟩
      · ext a
        simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and, U0, Finset.mem_biUnion]
        constructor
        · rintro ⟨a', ha', hmem⟩
          have heq : a' = a := by
            by_contra hne
            exact Finset.disjoint_left.1 (hbox_disj a' a hne) hmem (hloc_mem a)
          rwa [← heq]
        · intro ha; exact ⟨a, ha, hloc_mem a⟩
    obtain ⟨U, hUc, hmin⟩ := exists_min_int cands hnonempty charge
    obtain ⟨_, hreg, hhol⟩ := Finset.mem_filter.1 hUc
    refine ⟨U, hreg, hhol, fun U' hreg' hhol' => hmin U' (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hreg'.1, hreg', hhol'⟩)⟩
  let pick : Finset F → Finset (ℕ × ℕ) := fun S => Classical.choose (hpick_ex S)
  have hpick_spec : ∀ S, region (pick S) ∧ holes (pick S) = S ∧
      ∀ U, region U → holes U = S → charge (pick S) ≤ charge U :=
    fun S => Classical.choose_spec (hpick_ex S)
  let isHoleCell : ℕ × ℕ → Prop := fun v => b ≤ v.1 % p ∧ b ≤ v.2 % p
  have hcell_hole_iff : ∀ v ∈ cells, isHoleCell v ↔ ∃ a : F, v ∈ holeBox a := by
    intro v hv
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hv
    constructor
    · rintro ⟨h1, h2⟩
      have hxd : v.1 / p < s := by
        have hd := Nat.div_add_mod v.1 p
        rw [Nat.mul_comm p] at hd
        by_contra hge
        have hle : s * p ≤ (v.1 / p) * p := Nat.mul_le_mul_right p (by omega)
        dsimp only [D] at hv; omega
      have hyd : v.2 / p < s := by
        have hd := Nat.div_add_mod v.2 p
        rw [Nat.mul_comm p] at hd
        by_contra hge
        have hle : s * p ≤ (v.2 / p) * p := Nat.mul_le_mul_right p (by omega)
        dsimp only [D] at hv; omega
      exact ⟨(⟨v.1 / p, hxd⟩, ⟨v.2 / p, hyd⟩), (hbox_mem_iff _ v).2 ⟨rfl, h1, rfl, h2⟩⟩
    · rintro ⟨a, ha⟩
      rw [hbox_mem_iff] at ha
      exact ⟨ha.2.1, ha.2.2.2⟩
  have hsolid_mesh : ∀ v ∈ cells, ¬isHoleCell v →
      mesh v.1 v.2 ∧ mesh (v.1 + 1) v.2 ∧ mesh v.1 (v.2 + 1) ∧ mesh (v.1 + 1) (v.2 + 1) := by
    intro ⟨vx, vy⟩ _ hsol
    dsimp only [isHoleCell] at hsol
    have hlt : vx % p < b ∨ vy % p < b := by
      by_contra h; exact hsol ⟨by omega, by omega⟩
    dsimp only [mesh]
    rcases hlt with hx | hy
    · have hx1 : (vx + 1) % p = vx % p + 1 := by
        have := Nat.div_add_mod vx p
        have hltp : vx % p + 1 < p := by omega
        have heq : vx + 1 = p * (vx / p) + (vx % p + 1) := by omega
        rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hltp]
      exact ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩
    · have hy1 : (vy + 1) % p = vy % p + 1 := by
        have := Nat.div_add_mod vy p
        have hltp : vy % p + 1 < p := by omega
        have heq : vy + 1 = p * (vy / p) + (vy % p + 1) := by omega
        rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hltp]
      exact ⟨Or.inr (by omega), Or.inr (by omega), Or.inr (by omega), Or.inr (by omega)⟩
  have hbox_sum : ∀ (hx hy : ℕ → ℕ → ℤ) (a : F),
      (∑ v ∈ holeBox a, cellCirc hx hy v.1 v.2) =
      ∑ i ∈ Finset.range l,
        (hx ((loc a).1 + i) (loc a).2 + hy ((loc a).1 + l) ((loc a).2 + i) -
         hx ((loc a).1 + i) ((loc a).2 + l) - hy (loc a).1 ((loc a).2 + i)) := by
    intro hx hy a
    have hinj : Set.InjOn (fun q : ℕ × ℕ => ((loc a).1 + q.1, (loc a).2 + q.2))
        (((Finset.range l) ×ˢ (Finset.range l) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (by omega)
    rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h), Finset.sum_product, sum_cellCirc_rect]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have hregion_part : ∀ (U : Finset (ℕ × ℕ)), region U →
      ∀ (g : ℕ × ℕ → ℤ), (∀ v ∈ cells, ¬isHoleCell v → g v = 0) →
      (∑ v ∈ U, g v) = ∑ a ∈ holes U, ∑ v ∈ holeBox a, g v := by
    intro U hreg g hg_sol
    have hdisj_all : Set.PairwiseDisjoint (holes U : Set F) holeBox :=
      fun a1 _ a2 _ hne => hbox_disj a1 a2 hne
    rw [← Finset.sum_biUnion hdisj_all]
    have hsub : (holes U).biUnion holeBox ⊆ U := by
      intro v hv
      rw [Finset.mem_biUnion] at hv
      obtain ⟨a, ha, hvbox⟩ := hv
      have hloc_in : loc a ∈ U := (hholes_iff U a).1 ha
      simp only [holeBox, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hvbox
      obtain ⟨⟨qx, qy⟩, ⟨hqx, hqy⟩, rfl⟩ := hvbox
      exact (hreg.2 a qx hqx qy hqy).2 hloc_in
    rw [← Finset.sum_subset hsub]
    intro v hvU hvNot
    have hv_cell : v ∈ cells := hreg.1 hvU
    apply hg_sol v hv_cell
    intro hhole
    obtain ⟨a, hva⟩ := (hcell_hole_iff v hv_cell).1 hhole
    simp only [holeBox, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hva
    obtain ⟨⟨qx, qy⟩, ⟨hqx, hqy⟩, rfl⟩ := hva
    have hloc_in : loc a ∈ U := (hreg.2 a qx hqx qy hqy).1 hvU
    have ha_in : a ∈ holes U := (hholes_iff U a).2 hloc_in
    exact hvNot (Finset.mem_biUnion.2 ⟨a, ha_in, Finset.mem_image.2 ⟨(qx, qy),
      Finset.mem_product.2 ⟨Finset.mem_range.2 hqx, Finset.mem_range.2 hqy⟩, rfl⟩⟩)
  refine ⟨pick, hpick_spec, fun z => ?_⟩
  constructor
  · rintro ⟨f, hleg, hrim_f, hwind⟩
    have hsol0 : ∀ v ∈ cells, ¬isHoleCell v → cellCirc (dx f) (dy f) v.1 v.2 = 0 := by
      intro ⟨vx, vy⟩ hv hsol
      obtain ⟨hm00, hm10, hm01, hm11⟩ := hsolid_mesh (vx, vy) hv hsol
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hv
      have h1 : f vx vy ≠ f (vx + 1) vy := (hleg vx (by omega) vy (by omega) hm00).1 hv.1 hm10
      have h2 : f (vx + 1) vy ≠ f (vx + 1) (vy + 1) := (hleg (vx + 1) (by omega) vy (by omega) hm10).2 hv.2 hm11
      have h3 : f vx (vy + 1) ≠ f (vx + 1) (vy + 1) := (hleg vx (by omega) (vy + 1) (by omega) hm01).1 hv.1 hm11
      have h4 : f vx vy ≠ f vx (vy + 1) := (hleg vx (by omega) vy (by omega) hm00).2 hv.2 hm01
      dsimp only [cellCirc, dx, dy]
      rw [hstep_eq]
      exact square_circ_zero (f vx vy) (f (vx + 1) vy) (f (vx + 1) (vy + 1)) (f vx (vy + 1)) h1 h2 h3 h4
    have hdx_rim0 : ∀ i < D, dx f i 0 = dx rim i 0 := fun i hi => by
      dsimp only [dx]; rw [(hrim_f i (by omega)).1, (hrim_f (i + 1) (by omega)).1]
    have hdx_rimD : ∀ i < D, dx f i D = dx rim i D := fun i hi => by
      dsimp only [dx]; rw [(hrim_f i (by omega)).2.1, (hrim_f (i + 1) (by omega)).2.1]
    have hdy_rim0 : ∀ i < D, dy f 0 i = dy rim 0 i := fun i hi => by
      dsimp only [dy]; rw [(hrim_f i (by omega)).2.2.1, (hrim_f (i + 1) (by omega)).2.2.1]
    have hdy_rimD : ∀ i < D, dy f D i = dy rim D i := fun i hi => by
      dsimp only [dy]; rw [(hrim_f i (by omega)).2.2.2, (hrim_f (i + 1) (by omega)).2.2.2]
    have hreg_cells : region cells := by
      refine ⟨Finset.Subset.refl _, fun a x hx y hy => ?_⟩
      have h1 : ((loc a).1 + x, (loc a).2 + y) ∈ cells :=
        hbox_sub a (Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨Finset.mem_range.2 hx, Finset.mem_range.2 hy⟩, rfl⟩)
      have h2 : loc a ∈ cells := hbox_sub a (hloc_mem a)
      simp [h1, h2]
    have hhol_cells : holes cells = Finset.univ := by
      ext a; simp [holes, hbox_sub a (hloc_mem a)]
    constructor
    · have h1 := hregion_part cells hreg_cells (fun v => cellCirc (dx f) (dy f) v.1 v.2) hsol0
      rw [hhol_cells] at h1
      have h2 : (∑ a : F, ∑ v ∈ holeBox a, cellCirc (dx f) (dy f) v.1 v.2) = 6 * ∑ a : F, z a := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [hbox_sum]
        exact hwind a
      rw [h2] at h1
      have h3 : (∑ v ∈ cells, cellCirc (dx f) (dy f) v.1 v.2) = around rim 0 0 D := by
        rw [Finset.sum_product]
        have := sum_cellCirc_rect (dx f) (dy f) 0 0 D D
        simp only [Nat.zero_add] at this
        rw [this]
        dsimp only [around]
        simp only [Nat.zero_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have s1 : ∑ i ∈ Finset.range D, dx f i 0 = ∑ i ∈ Finset.range D, dx rim i 0 :=
          Finset.sum_congr rfl (fun i hi => hdx_rim0 i (Finset.mem_range.1 hi))
        have s2 : ∑ i ∈ Finset.range D, dx f i D = ∑ i ∈ Finset.range D, dx rim i D :=
          Finset.sum_congr rfl (fun i hi => hdx_rimD i (Finset.mem_range.1 hi))
        have s3 : ∑ i ∈ Finset.range D, dy f D i = ∑ i ∈ Finset.range D, dy rim D i :=
          Finset.sum_congr rfl (fun i hi => hdy_rimD i (Finset.mem_range.1 hi))
        have s4 : ∑ i ∈ Finset.range D, dy f 0 i = ∑ i ∈ Finset.range D, dy rim 0 i :=
          Finset.sum_congr rfl (fun i hi => hdy_rim0 i (Finset.mem_range.1 hi))
        rw [s1, s2, s3, s4]; ring
      rw [← h1, h3]
    · intro S
      let U := pick S
      obtain ⟨hregU, hholU, _⟩ := hpick_spec S
      have h1 := hregion_part U hregU (fun v => cellCirc (dx f) (dy f) v.1 v.2) hsol0
      rw [hholU] at h1
      have h2 : (∑ a ∈ S, ∑ v ∈ holeBox a, cellCirc (dx f) (dy f) v.1 v.2) = 6 * ∑ a ∈ S, z a := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [hbox_sum]
        exact hwind a
      rw [h2] at h1
      rw [← h1, sum_cellCirc_green D hD_pos (dx f) (dy f) U hregU.1]
      have hrim_eq : (∑ i ∈ Finset.range D,
          ((if (i, 0) ∈ U then dx f i 0 else 0) + (if (D - 1, i) ∈ U then dy f D i else 0) -
           (if (i, D - 1) ∈ U then dx f i D else 0) - (if (0, i) ∈ U then dy f 0 i else 0))) =
          (∑ i ∈ Finset.range D,
          ((if (i, 0) ∈ U then dx rim i 0 else 0) + (if (D - 1, i) ∈ U then dy rim D i else 0) -
           (if (i, D - 1) ∈ U then dx rim i D else 0) - (if (0, i) ∈ U then dy rim 0 i else 0))) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        rw [hdx_rim0 i hi, hdx_rimD i hi, hdy_rim0 i hi, hdy_rimD i hi]
      have hstep_le : ∀ u v : Fin 3, step u v ≤ 1 ∧ -step u v ≤ 1 := fun u v => by
        dsimp only [step]; split_ifs <;> omega
      have hbd_le : (∑ v ∈ cells,
          ((if v.1 + 1 < D then
              (if v ∈ U ∧ (v.1 + 1, v.2) ∉ U then dy f (v.1 + 1) v.2
               else if v ∉ U ∧ (v.1 + 1, v.2) ∈ U then -dy f (v.1 + 1) v.2
               else 0)
            else 0) +
           (if v.2 + 1 < D then
              (if v ∈ U ∧ (v.1, v.2 + 1) ∉ U then -dx f v.1 (v.2 + 1)
               else if v ∉ U ∧ (v.1, v.2 + 1) ∈ U then dx f v.1 (v.2 + 1)
               else 0)
            else 0))) ≤ boundary U := by
        apply Finset.sum_le_sum
        intro v _
        have hA : (if v.1 + 1 < D then
              (if v ∈ U ∧ (v.1 + 1, v.2) ∉ U then dy f (v.1 + 1) v.2
               else if v ∉ U ∧ (v.1 + 1, v.2) ∈ U then -dy f (v.1 + 1) v.2
               else 0)
            else 0) ≤ (if v.1 + 1 < D then crossed U v (v.1 + 1, v.2) else 0) := by
          by_cases hlt : v.1 + 1 < D
          · simp only [hlt, ↓reduceIte, crossed]
            by_cases h1 : v ∈ U <;> by_cases h2 : (v.1 + 1, v.2) ∈ U
            · simp [h1, h2]
            · simp only [h1, h2, not_false_eq_true, and_self, ↓reduceIte, iff_false, not_true_eq_false]
              exact (hstep_le _ _).1
            · simp only [h1, h2, not_false_eq_true, and_self, false_and, ↓reduceIte, false_iff, not_true_eq_false]
              exact (hstep_le _ _).2
            · simp [h1, h2]
          · simp only [hlt, ↓reduceIte]; exact le_refl 0
        have hB : (if v.2 + 1 < D then
              (if v ∈ U ∧ (v.1, v.2 + 1) ∉ U then -dx f v.1 (v.2 + 1)
               else if v ∉ U ∧ (v.1, v.2 + 1) ∈ U then dx f v.1 (v.2 + 1)
               else 0)
            else 0) ≤ (if v.2 + 1 < D then crossed U v (v.1, v.2 + 1) else 0) := by
          by_cases hlt : v.2 + 1 < D
          · simp only [hlt, ↓reduceIte, crossed]
            by_cases h1 : v ∈ U <;> by_cases h2 : (v.1, v.2 + 1) ∈ U
            · simp [h1, h2]
            · simp only [h1, h2, not_false_eq_true, and_self, ↓reduceIte, iff_false, not_true_eq_false]
              exact (hstep_le _ _).2
            · simp only [h1, h2, not_false_eq_true, and_self, false_and, ↓reduceIte, false_iff, not_true_eq_false]
              exact (hstep_le _ _).1
            · simp [h1, h2]
          · simp only [hlt, ↓reduceIte]; exact le_refl 0
        convert add_le_add hA hB
      have hfin : (∑ i ∈ Finset.range D,
          ((if (i, 0) ∈ U then dx f i 0 else 0) + (if (D - 1, i) ∈ U then dy f D i else 0) -
           (if (i, D - 1) ∈ U then dx f i D else 0) - (if (0, i) ∈ U then dy f 0 i else 0))) +
          (∑ v ∈ cells,
            ((if v.1 + 1 < D then
                (if v ∈ U ∧ (v.1 + 1, v.2) ∉ U then dy f (v.1 + 1) v.2
                 else if v ∉ U ∧ (v.1 + 1, v.2) ∈ U then -dy f (v.1 + 1) v.2
                 else 0)
              else 0) +
             (if v.2 + 1 < D then
                (if v ∈ U ∧ (v.1, v.2 + 1) ∉ U then -dx f v.1 (v.2 + 1)
                 else if v ∉ U ∧ (v.1, v.2 + 1) ∈ U then dx f v.1 (v.2 + 1)
                 else 0)
              else 0))) ≤ boundary U +
          (∑ i ∈ Finset.range D,
            ((if (i, 0) ∈ U then dx rim i 0 else 0) + (if (D - 1, i) ∈ U then dy rim D i else 0) -
             (if (i, D - 1) ∈ U then dx rim i D else 0) - (if (0, i) ∈ U then dy rim 0 i else 0))) := by
        linarith only [hrim_eq, hbd_le]
      dsimp only [charge]
      convert hfin
  · rintro ⟨htot, hcuts_pick⟩
    have hcuts : ∀ U, region U → 6 * (∑ a ∈ holes U, z a) ≤ charge U := fun U hregU =>
      le_trans (hcuts_pick (holes U)) ((hpick_spec (holes U)).2.2 U hregU rfl)
    let solidCells : Finset (ℕ × ℕ) := cells.filter (fun v => ¬isHoleCell v)
    let V := Sum F {v : ℕ × ℕ // v ∈ solidCells}
    let cellsOf : V → Finset (ℕ × ℕ) := fun u =>
      match u with
      | Sum.inl a => holeBox a
      | Sum.inr c => {c.val}
    have hcellsOf_sub : ∀ u : V, cellsOf u ⊆ cells := by
      intro u; cases u with
      | inl a => exact hbox_sub a
      | inr c => intro v hv; rw [Finset.mem_singleton.1 hv]; exact (Finset.mem_filter.1 c.property).1
    have hcellsOf_disj : ∀ u1 u2 : V, u1 ≠ u2 → Disjoint (cellsOf u1) (cellsOf u2) := by
      intro u1 u2 hne
      cases u1 with
      | inl a1 =>
        cases u2 with
        | inl a2 => exact hbox_disj a1 a2 (fun h => hne (congrArg Sum.inl h))
        | inr c2 =>
          rw [Finset.disjoint_right]
          intro v hv hbox
          rw [Finset.mem_singleton.1 hv] at hbox
          exact (Finset.mem_filter.1 c2.property).2 ((hcell_hole_iff c2.val (Finset.mem_filter.1 c2.property).1).2 ⟨a1, hbox⟩)
      | inr c1 =>
        cases u2 with
        | inl a2 =>
          rw [Finset.disjoint_left]
          intro v hv hbox
          rw [Finset.mem_singleton.1 hv] at hbox
          exact (Finset.mem_filter.1 c1.property).2 ((hcell_hole_iff c1.val (Finset.mem_filter.1 c1.property).1).2 ⟨a2, hbox⟩)
        | inr c2 =>
          rw [Finset.disjoint_singleton]
          exact fun h => hne (congrArg Sum.inr (Subtype.ext h))
    have hcellsOf_cover : ∀ v ∈ cells, ∃ u : V, v ∈ cellsOf u := by
      intro v hv
      by_cases hh : isHoleCell v
      · obtain ⟨a, ha⟩ := (hcell_hole_iff v hv).1 hh
        exact ⟨Sum.inl a, ha⟩
      · exact ⟨Sum.inr ⟨v, Finset.mem_filter.2 ⟨hv, hh⟩⟩, Finset.mem_singleton_self v⟩
    let proj : ℕ × ℕ → V := fun v =>
      if hv : v ∈ cells then Classical.choose (hcellsOf_cover v hv)
      else Sum.inl (⟨0, by omega⟩, ⟨0, by omega⟩)
    have hproj_mem : ∀ v ∈ cells, v ∈ cellsOf (proj v) := fun v hv => by
      dsimp only [proj]; rw [dif_pos hv]; exact Classical.choose_spec (hcellsOf_cover v hv)
    have hproj_eq : ∀ (v : ℕ × ℕ) (u : V), v ∈ cellsOf u → proj v = u := by
      intro v u hvu
      have hv : v ∈ cells := hcellsOf_sub u hvu
      by_contra hne
      exact Finset.disjoint_left.1 (hcellsOf_disj (proj v) u hne) (hproj_mem v hv) hvu
    have hproj_hole : ∀ (v : ℕ × ℕ), v ∈ cells → ∀ a : F, proj v = Sum.inl a → v ∈ holeBox a := by
      intro v hv a ha
      have h := hproj_mem v hv
      rw [ha] at h
      exact h
    have hproj_solid : ∀ (v : ℕ × ℕ), v ∈ cells → ∀ c : {v : ℕ × ℕ // v ∈ solidCells},
        proj v = Sum.inr c → v = c.val := by
      intro v hv c hc
      have h := hproj_mem v hv
      rw [hc] at h
      exact Finset.mem_singleton.1 h
    let Uof : Finset V → Finset (ℕ × ℕ) := fun W => W.biUnion cellsOf
    have hUof_mem : ∀ (W : Finset V) (v : ℕ × ℕ), v ∈ cells → (v ∈ Uof W ↔ proj v ∈ W) := by
      intro W v hv
      simp only [Uof, Finset.mem_biUnion]
      constructor
      · rintro ⟨u, huW, hvu⟩; rwa [hproj_eq v u hvu]
      · intro h; exact ⟨proj v, h, hproj_mem v hv⟩
    have hUof_reg : ∀ W : Finset V, region (Uof W) := by
      intro W
      refine ⟨fun v hv => by
        rw [Finset.mem_biUnion] at hv; obtain ⟨u, _, hvu⟩ := hv; exact hcellsOf_sub u hvu,
        fun a x hx y hy => ?_⟩
      have h1 : ((loc a).1 + x, (loc a).2 + y) ∈ cellsOf (Sum.inl a) :=
        Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨Finset.mem_range.2 hx, Finset.mem_range.2 hy⟩, rfl⟩
      have h2 : loc a ∈ cellsOf (Sum.inl a) := hloc_mem a
      rw [hUof_mem W _ (hcellsOf_sub (Sum.inl a) h1), hUof_mem W _ (hcellsOf_sub (Sum.inl a) h2),
        hproj_eq _ (Sum.inl a) h1, hproj_eq _ (Sum.inl a) h2]
    have hUof_holes : ∀ W : Finset V, holes (Uof W) = Finset.univ.filter (fun a : F => Sum.inl a ∈ W) := by
      intro W; ext a
      have h2 : loc a ∈ cellsOf (Sum.inl a) := hloc_mem a
      simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hUof_mem W _ (hcellsOf_sub (Sum.inl a) h2), hproj_eq _ (Sum.inl a) h2]
    let E_h : Finset (ℕ × ℕ) := cells.filter (fun v => v.1 + 1 < D ∧ proj v ≠ proj (v.1 + 1, v.2))
    let E_v : Finset (ℕ × ℕ) := cells.filter (fun v => v.2 + 1 < D ∧ proj v ≠ proj (v.1, v.2 + 1))
    let cap : V → V → ℕ := fun u w =>
      (E_h.filter (fun v => proj v = u ∧ proj (v.1 + 1, v.2) = w)).card +
      (E_v.filter (fun v => proj v = u ∧ proj (v.1, v.2 + 1) = w)).card
    have hhole_interior : ∀ (a : F) (v : ℕ × ℕ), v ∈ holeBox a →
        0 < v.1 ∧ v.1 + 1 < D ∧ 0 < v.2 ∧ v.2 + 1 < D := by
      intro a v hv
      simp only [holeBox, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hv
      obtain ⟨⟨qx, qy⟩, ⟨hqx, hqy⟩, rfl⟩ := hv
      have h1 : (a.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.1.isLt
      have h2 : (a.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.2.isLt
      dsimp only [loc, D, p] at h1 h2 ⊢
      refine ⟨by omega, by nlinarith only [h1, hqx, hb], by omega, by nlinarith only [h2, hqy, hb]⟩
    have hcap_le1 : ∀ u w : V, cap u w ≤ 1 ∧ ¬(0 < cap u w ∧ 0 < cap w u) := by
      have hno_hole_adj : ∀ a1 a2 : F, a1 ≠ a2 →
          ∀ v1 ∈ holeBox a1, ∀ v2 ∈ holeBox a2,
            v2 ≠ (v1.1 + 1, v1.2) ∧ v2 ≠ (v1.1, v1.2 + 1) := by
        intro a1 a2 hne v1 h1 v2 h2
        rw [hbox_mem_iff] at h1 h2
        constructor
        · intro heq
          have hx : v2.1 = v1.1 + 1 := (Prod.mk.inj heq).1
          have hy : v2.2 = v1.2 := (Prod.mk.inj heq).2
          have ha2 : a1.2 = a2.2 := Fin.ext (h1.2.2.1.symm.trans (by rw [← hy]; exact h2.2.2.1))
          have ha1 : a1.1 ≠ a2.1 := fun h => hne (Prod.ext h ha2)
          have h1d := Nat.div_add_mod v1.1 p
          have h2d := Nat.div_add_mod v2.1 p
          rw [h1.1, Nat.mul_comm p] at h1d; rw [h2.1, Nat.mul_comm p] at h2d
          have hm1 : v1.1 % p < p := Nat.mod_lt _ hp_pos
          have hm2 : v2.1 % p < p := Nat.mod_lt _ hp_pos
          have hne_val : a1.1.val ≠ a2.1.val := fun h => ha1 (Fin.ext h)
          by_cases hlt : a1.1.val < a2.1.val
          · have hle : (a1.1.val + 1) * p ≤ a2.1.val * p := Nat.mul_le_mul_right p hlt
            nlinarith only [hle, h1d, h2d, hx, h1.2.1, h2.2.1, hm1, hm2, hb, hp_eq]
          · have hle : (a2.1.val + 1) * p ≤ a1.1.val * p := Nat.mul_le_mul_right p (by omega)
            nlinarith only [hle, h1d, h2d, hx, h1.2.1, h2.2.1, hm1, hm2, hb, hp_eq]
        · intro heq
          have hx : v2.1 = v1.1 := (Prod.mk.inj heq).1
          have hy : v2.2 = v1.2 + 1 := (Prod.mk.inj heq).2
          have ha1 : a1.1 = a2.1 := Fin.ext (h1.1.symm.trans (by rw [← hx]; exact h2.1))
          have ha2 : a1.2 ≠ a2.2 := fun h => hne (Prod.ext ha1 h)
          have h1d := Nat.div_add_mod v1.2 p
          have h2d := Nat.div_add_mod v2.2 p
          rw [h1.2.2.1, Nat.mul_comm p] at h1d; rw [h2.2.2.1, Nat.mul_comm p] at h2d
          have hm1 : v1.2 % p < p := Nat.mod_lt _ hp_pos
          have hm2 : v2.2 % p < p := Nat.mod_lt _ hp_pos
          have hne_val : a1.2.val ≠ a2.2.val := fun h => ha2 (Fin.ext h)
          by_cases hlt : a1.2.val < a2.2.val
          · have hle : (a1.2.val + 1) * p ≤ a2.2.val * p := Nat.mul_le_mul_right p hlt
            nlinarith only [hle, h1d, h2d, hy, h1.2.2.2, h2.2.2.2, hm1, hm2, hb, hp_eq]
          · have hle : (a2.2.val + 1) * p ≤ a1.2.val * p := Nat.mul_le_mul_right p (by omega)
            nlinarith only [hle, h1d, h2d, hy, h1.2.2.2, h2.2.2.2, hm1, hm2, hb, hp_eq]
      have hcard_le_one : ∀ (S : Finset (ℕ × ℕ)), (∀ x ∈ S, ∀ y ∈ S, x = y) → S.card ≤ 1 := by
        intro S huniq
        by_cases he : S.Nonempty
        · obtain ⟨x, hx⟩ := he
          have : S = {x} := by ext y; simp only [Finset.mem_singleton]; exact ⟨fun hy => huniq y hy x hx, fun hy => hy ▸ hx⟩
          rw [this, Finset.card_singleton]
        · rw [Finset.not_nonempty_iff_eq_empty.1 he, Finset.card_empty]; omega
      have hEh_sub : ∀ v, v ∈ E_h → v ∈ cells ∧ (v.1 + 1, v.2) ∈ cells := by
        intro v hv
        simp only [E_h, Finset.mem_filter] at hv
        refine ⟨hv.1, Finset.mem_product.2 ⟨Finset.mem_range.2 hv.2.1, (Finset.mem_product.1 hv.1).2⟩⟩
      have hEv_sub : ∀ v, v ∈ E_v → v ∈ cells ∧ (v.1, v.2 + 1) ∈ cells := by
        intro v hv
        simp only [E_v, Finset.mem_filter] at hv
        refine ⟨hv.1, Finset.mem_product.2 ⟨(Finset.mem_product.1 hv.1).1, Finset.mem_range.2 hv.2.1⟩⟩
      intro u w
      have hcap0_hh : ∀ a1 a2 : F, cap (Sum.inl a1) (Sum.inl a2) = 0 := by
        intro a1 a2
        have h1 : E_h.filter (fun v => proj v = Sum.inl a1 ∧ proj (v.1 + 1, v.2) = Sum.inl a2) = ∅ := by
          ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hv, h1, h2⟩
          have hne : a1 ≠ a2 := fun h => (Finset.mem_filter.1 hv).2.2 (by rw [h1, h2, h])
          exact (hno_hole_adj a1 a2 hne v (hproj_hole v (hEh_sub v hv).1 a1 h1) _
            (hproj_hole _ (hEh_sub v hv).2 a2 h2)).1 rfl
        have h2 : E_v.filter (fun v => proj v = Sum.inl a1 ∧ proj (v.1, v.2 + 1) = Sum.inl a2) = ∅ := by
          ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hv, h1, h2⟩
          have hne : a1 ≠ a2 := fun h => (Finset.mem_filter.1 hv).2.2 (by rw [h1, h2, h])
          exact (hno_hole_adj a1 a2 hne v (hproj_hole v (hEv_sub v hv).1 a1 h1) _
            (hproj_hole _ (hEv_sub v hv).2 a2 h2)).2 rfl
        simp [cap, h1, h2]
      have hbox_bounds : ∀ (a : F) (v : ℕ × ℕ), v ∈ holeBox a →
          (loc a).1 ≤ v.1 ∧ v.1 < (loc a).1 + l ∧ (loc a).2 ≤ v.2 ∧ v.2 < (loc a).2 + l := by
        intro a v hv
        simp only [holeBox, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hv
        obtain ⟨⟨qx, qy⟩, ⟨hqx, hqy⟩, rfl⟩ := hv
        exact ⟨by omega, by omega, by omega, by omega⟩
      cases u with
      | inl a1 =>
        cases w with
        | inl a2 => rw [hcap0_hh]; simp
        | inr c2 =>
          have hEh1 : (E_h.filter (fun v => proj v = Sum.inl a1 ∧ proj (v.1 + 1, v.2) = Sum.inr c2)).card ≤ 1 := by
            apply hcard_le_one
            intro v1 h1 v2 h2
            simp only [Finset.mem_filter] at h1 h2
            have e1 : (v1.1 + 1, v1.2) = c2.val := hproj_solid _ (hEh_sub v1 h1.1).2 c2 h1.2.2
            have e2 : (v2.1 + 1, v2.2) = c2.val := hproj_solid _ (hEh_sub v2 h2.1).2 c2 h2.2.2
            have he := e1.trans e2.symm
            exact Prod.ext (by have := congrArg Prod.fst he; dsimp at this; omega) (by have := congrArg Prod.snd he; exact this)
          have hEv1 : (E_v.filter (fun v => proj v = Sum.inl a1 ∧ proj (v.1, v.2 + 1) = Sum.inr c2)).card ≤ 1 := by
            apply hcard_le_one
            intro v1 h1 v2 h2
            simp only [Finset.mem_filter] at h1 h2
            have e1 : (v1.1, v1.2 + 1) = c2.val := hproj_solid _ (hEv_sub v1 h1.1).2 c2 h1.2.2
            have e2 : (v2.1, v2.2 + 1) = c2.val := hproj_solid _ (hEv_sub v2 h2.1).2 c2 h2.2.2
            have he := e1.trans e2.symm
            exact Prod.ext (by have := congrArg Prod.fst he; exact this) (by have := congrArg Prod.snd he; dsimp at this; omega)
          have hnot_both : ¬((E_h.filter (fun v => proj v = Sum.inl a1 ∧ proj (v.1 + 1, v.2) = Sum.inr c2)).Nonempty ∧
              (E_v.filter (fun v => proj v = Sum.inl a1 ∧ proj (v.1, v.2 + 1) = Sum.inr c2)).Nonempty) := by
            rintro ⟨⟨v1, h1⟩, ⟨v2, h2⟩⟩
            simp only [Finset.mem_filter] at h1 h2
            have hm1 : v1 ∈ holeBox a1 := hproj_hole v1 (hEh_sub v1 h1.1).1 a1 h1.2.1
            have hm2 : v2 ∈ holeBox a1 := hproj_hole v2 (hEv_sub v2 h2.1).1 a1 h2.2.1
            have e1 : (v1.1 + 1, v1.2) = c2.val := hproj_solid _ (hEh_sub v1 h1.1).2 c2 h1.2.2
            have e2 : (v2.1, v2.2 + 1) = c2.val := hproj_solid _ (hEv_sub v2 h2.1).2 c2 h2.2.2
            have hb1 := hbox_bounds a1 v1 hm1
            have hb2 := hbox_bounds a1 v2 hm2
            have hcs : c2.val ∈ holeBox a1 := by
              refine Finset.mem_image.2 ⟨(c2.val.1 - (loc a1).1, c2.val.2 - (loc a1).2),
                Finset.mem_product.2 ⟨Finset.mem_range.2 ?_, Finset.mem_range.2 ?_⟩, ?_⟩
              · rw [← e2]; dsimp only; omega
              · rw [← e1]; dsimp only; omega
              · ext <;> dsimp only
                · rw [← e1]; omega
                · rw [← e2]; omega
            exact (Finset.mem_filter.1 c2.property).2 ((hcell_hole_iff c2.val (Finset.mem_filter.1 c2.property).1).2 ⟨a1, hcs⟩)
          have hno_rev : ¬(0 < cap (Sum.inl a1) (Sum.inr c2) ∧ 0 < cap (Sum.inr c2) (Sum.inl a1)) := by
            rintro ⟨hf, hb_r⟩
            have h1 : ∃ v ∈ holeBox a1, (v.1 + 1, v.2) = c2.val ∨ (v.1, v.2 + 1) = c2.val := by
              by_cases hc : 0 < (E_h.filter (fun v => proj v = Sum.inl a1 ∧ proj (v.1 + 1, v.2) = Sum.inr c2)).card
              · obtain ⟨v, hv⟩ := Finset.card_pos.1 hc
                simp only [Finset.mem_filter] at hv
                exact ⟨v, hproj_hole v (hEh_sub v hv.1).1 a1 hv.2.1,
                  Or.inl (hproj_solid _ (hEh_sub v hv.1).2 c2 hv.2.2)⟩
              · have hc2 : 0 < (E_v.filter (fun v => proj v = Sum.inl a1 ∧ proj (v.1, v.2 + 1) = Sum.inr c2)).card := by dsimp [cap] at hf; omega
                obtain ⟨v, hv⟩ := Finset.card_pos.1 hc2
                simp only [Finset.mem_filter] at hv
                exact ⟨v, hproj_hole v (hEv_sub v hv.1).1 a1 hv.2.1,
                  Or.inr (hproj_solid _ (hEv_sub v hv.1).2 c2 hv.2.2)⟩
            have h2 : ∃ v ∈ holeBox a1, (c2.val.1 + 1, c2.val.2) = v ∨ (c2.val.1, c2.val.2 + 1) = v := by
              by_cases hc : 0 < (E_h.filter (fun v => proj v = Sum.inr c2 ∧ proj (v.1 + 1, v.2) = Sum.inl a1)).card
              · obtain ⟨v, hv⟩ := Finset.card_pos.1 hc
                simp only [Finset.mem_filter] at hv
                have ev : v = c2.val := hproj_solid v (hEh_sub v hv.1).1 c2 hv.2.1
                exact ⟨(v.1 + 1, v.2), hproj_hole _ (hEh_sub v hv.1).2 a1 hv.2.2, Or.inl (by rw [ev])⟩
              · have hc2 : 0 < (E_v.filter (fun v => proj v = Sum.inr c2 ∧ proj (v.1, v.2 + 1) = Sum.inl a1)).card := by dsimp [cap] at hb_r; omega
                obtain ⟨v, hv⟩ := Finset.card_pos.1 hc2
                simp only [Finset.mem_filter] at hv
                have ev : v = c2.val := hproj_solid v (hEv_sub v hv.1).1 c2 hv.2.1
                exact ⟨(v.1, v.2 + 1), hproj_hole _ (hEv_sub v hv.1).2 a1 hv.2.2, Or.inr (by rw [ev])⟩
            obtain ⟨v1, hv1, hr1⟩ := h1
            obtain ⟨v2, hv2, hr2⟩ := h2
            have hb1 := hbox_bounds a1 v1 hv1
            have hb2 := hbox_bounds a1 v2 hv2
            have hcs : c2.val ∈ holeBox a1 := by
              refine Finset.mem_image.2 ⟨(c2.val.1 - (loc a1).1, c2.val.2 - (loc a1).2),
                Finset.mem_product.2 ⟨Finset.mem_range.2 ?_, Finset.mem_range.2 ?_⟩, ?_⟩
              · rcases hr1 with e1 | e1 <;> rcases hr2 with e2 | e2 <;>
                  (have h1a := congrArg Prod.fst e1; have h1b := congrArg Prod.snd e1;
                   have h2a := congrArg Prod.fst e2; have h2b := congrArg Prod.snd e2;
                   dsimp only at h1a h1b h2a h2b; omega)
              · rcases hr1 with e1 | e1 <;> rcases hr2 with e2 | e2 <;>
                  (have h1a := congrArg Prod.fst e1; have h1b := congrArg Prod.snd e1;
                   have h2a := congrArg Prod.fst e2; have h2b := congrArg Prod.snd e2;
                   dsimp only at h1a h1b h2a h2b; omega)
              · ext <;> dsimp only <;>
                  (rcases hr1 with e1 | e1 <;> rcases hr2 with e2 | e2 <;>
                   (have h1a := congrArg Prod.fst e1; have h1b := congrArg Prod.snd e1;
                    have h2a := congrArg Prod.fst e2; have h2b := congrArg Prod.snd e2;
                    dsimp only at h1a h1b h2a h2b; omega))
            exact (Finset.mem_filter.1 c2.property).2 ((hcell_hole_iff c2.val (Finset.mem_filter.1 c2.property).1).2 ⟨a1, hcs⟩)
          refine ⟨?_, hno_rev⟩
          dsimp only [cap]
          by_cases h1 : (E_h.filter (fun v => proj v = Sum.inl a1 ∧ proj (v.1 + 1, v.2) = Sum.inr c2)).Nonempty
          · have h2 : (E_v.filter (fun v => proj v = Sum.inl a1 ∧ proj (v.1, v.2 + 1) = Sum.inr c2)) = ∅ :=
              Finset.not_nonempty_iff_eq_empty.1 (fun hn => hnot_both ⟨h1, hn⟩)
            rw [h2, Finset.card_empty, add_zero]; exact hEh1
          · rw [Finset.not_nonempty_iff_eq_empty.1 h1, Finset.card_empty, zero_add]; exact hEv1
      | inr c1 =>
        cases w with
        | inl a2 =>
          have hEh1 : (E_h.filter (fun v => proj v = Sum.inr c1 ∧ proj (v.1 + 1, v.2) = Sum.inl a2)).card ≤ 1 := by
            apply hcard_le_one
            intro v1 h1 v2 h2
            simp only [Finset.mem_filter] at h1 h2
            have e1 : v1 = c1.val := hproj_solid v1 (hEh_sub v1 h1.1).1 c1 h1.2.1
            have e2 : v2 = c1.val := hproj_solid v2 (hEh_sub v2 h2.1).1 c1 h2.2.1
            exact e1.trans e2.symm
          have hEv1 : (E_v.filter (fun v => proj v = Sum.inr c1 ∧ proj (v.1, v.2 + 1) = Sum.inl a2)).card ≤ 1 := by
            apply hcard_le_one
            intro v1 h1 v2 h2
            simp only [Finset.mem_filter] at h1 h2
            have e1 : v1 = c1.val := hproj_solid v1 (hEv_sub v1 h1.1).1 c1 h1.2.1
            have e2 : v2 = c1.val := hproj_solid v2 (hEv_sub v2 h2.1).1 c1 h2.2.1
            exact e1.trans e2.symm
          have hnot_both : ¬((E_h.filter (fun v => proj v = Sum.inr c1 ∧ proj (v.1 + 1, v.2) = Sum.inl a2)).Nonempty ∧
              (E_v.filter (fun v => proj v = Sum.inr c1 ∧ proj (v.1, v.2 + 1) = Sum.inl a2)).Nonempty) := by
            rintro ⟨⟨v1, h1⟩, ⟨v2, h2⟩⟩
            simp only [Finset.mem_filter] at h1 h2
            have e1 : v1 = c1.val := hproj_solid v1 (hEh_sub v1 h1.1).1 c1 h1.2.1
            have e2 : v2 = c1.val := hproj_solid v2 (hEv_sub v2 h2.1).1 c1 h2.2.1
            have hm1 : (c1.val.1 + 1, c1.val.2) ∈ holeBox a2 := by
              rw [← e1]; exact hproj_hole _ (hEh_sub v1 h1.1).2 a2 h1.2.2
            have hm2 : (c1.val.1, c1.val.2 + 1) ∈ holeBox a2 := by
              rw [← e2]; exact hproj_hole _ (hEv_sub v2 h2.1).2 a2 h2.2.2
            have hb1 := hbox_bounds a2 _ hm1
            have hb2 := hbox_bounds a2 _ hm2
            have hcs : c1.val ∈ holeBox a2 := by
              refine Finset.mem_image.2 ⟨(c1.val.1 - (loc a2).1, c1.val.2 - (loc a2).2),
                Finset.mem_product.2 ⟨Finset.mem_range.2 (by dsimp at hb1 hb2; omega),
                  Finset.mem_range.2 (by dsimp at hb1 hb2; omega)⟩, ?_⟩
              ext <;> (dsimp at hb1 hb2 ⊢; omega)
            exact (Finset.mem_filter.1 c1.property).2 ((hcell_hole_iff c1.val (Finset.mem_filter.1 c1.property).1).2 ⟨a2, hcs⟩)
          have hno_rev : ¬(0 < cap (Sum.inr c1) (Sum.inl a2) ∧ 0 < cap (Sum.inl a2) (Sum.inr c1)) := by
            rintro ⟨hf, hb_r⟩
            have h2 : ∃ v ∈ holeBox a2, (v.1 + 1, v.2) = c1.val ∨ (v.1, v.2 + 1) = c1.val := by
              by_cases hc : 0 < (E_h.filter (fun v => proj v = Sum.inl a2 ∧ proj (v.1 + 1, v.2) = Sum.inr c1)).card
              · obtain ⟨v, hv⟩ := Finset.card_pos.1 hc
                simp only [Finset.mem_filter] at hv
                exact ⟨v, hproj_hole v (hEh_sub v hv.1).1 a2 hv.2.1,
                  Or.inl (hproj_solid _ (hEh_sub v hv.1).2 c1 hv.2.2)⟩
              · have hc2 : 0 < (E_v.filter (fun v => proj v = Sum.inl a2 ∧ proj (v.1, v.2 + 1) = Sum.inr c1)).card := by dsimp [cap] at hb_r; omega
                obtain ⟨v, hv⟩ := Finset.card_pos.1 hc2
                simp only [Finset.mem_filter] at hv
                exact ⟨v, hproj_hole v (hEv_sub v hv.1).1 a2 hv.2.1,
                  Or.inr (hproj_solid _ (hEv_sub v hv.1).2 c1 hv.2.2)⟩
            have h1 : ∃ v ∈ holeBox a2, (c1.val.1 + 1, c1.val.2) = v ∨ (c1.val.1, c1.val.2 + 1) = v := by
              by_cases hc : 0 < (E_h.filter (fun v => proj v = Sum.inr c1 ∧ proj (v.1 + 1, v.2) = Sum.inl a2)).card
              · obtain ⟨v, hv⟩ := Finset.card_pos.1 hc
                simp only [Finset.mem_filter] at hv
                have ev : v = c1.val := hproj_solid v (hEh_sub v hv.1).1 c1 hv.2.1
                exact ⟨(v.1 + 1, v.2), hproj_hole _ (hEh_sub v hv.1).2 a2 hv.2.2, Or.inl (by rw [ev])⟩
              · have hc2 : 0 < (E_v.filter (fun v => proj v = Sum.inr c1 ∧ proj (v.1, v.2 + 1) = Sum.inl a2)).card := by dsimp [cap] at hf; omega
                obtain ⟨v, hv⟩ := Finset.card_pos.1 hc2
                simp only [Finset.mem_filter] at hv
                have ev : v = c1.val := hproj_solid v (hEv_sub v hv.1).1 c1 hv.2.1
                exact ⟨(v.1, v.2 + 1), hproj_hole _ (hEv_sub v hv.1).2 a2 hv.2.2, Or.inr (by rw [ev])⟩
            obtain ⟨v1, hv1, hr1⟩ := h2
            obtain ⟨v2, hv2, hr2⟩ := h1
            have hb1 := hbox_bounds a2 v1 hv1
            have hb2 := hbox_bounds a2 v2 hv2
            have hcs : c1.val ∈ holeBox a2 := by
              refine Finset.mem_image.2 ⟨(c1.val.1 - (loc a2).1, c1.val.2 - (loc a2).2),
                Finset.mem_product.2 ⟨Finset.mem_range.2 ?_, Finset.mem_range.2 ?_⟩, ?_⟩
              · rcases hr1 with e1 | e1 <;> rcases hr2 with e2 | e2 <;>
                  (have h1a := congrArg Prod.fst e1; have h1b := congrArg Prod.snd e1;
                   have h2a := congrArg Prod.fst e2; have h2b := congrArg Prod.snd e2;
                   dsimp only at h1a h1b h2a h2b; omega)
              · rcases hr1 with e1 | e1 <;> rcases hr2 with e2 | e2 <;>
                  (have h1a := congrArg Prod.fst e1; have h1b := congrArg Prod.snd e1;
                   have h2a := congrArg Prod.fst e2; have h2b := congrArg Prod.snd e2;
                   dsimp only at h1a h1b h2a h2b; omega)
              · ext <;> dsimp only <;>
                  (rcases hr1 with e1 | e1 <;> rcases hr2 with e2 | e2 <;>
                   (have h1a := congrArg Prod.fst e1; have h1b := congrArg Prod.snd e1;
                    have h2a := congrArg Prod.fst e2; have h2b := congrArg Prod.snd e2;
                    dsimp only at h1a h1b h2a h2b; omega))
            exact (Finset.mem_filter.1 c1.property).2 ((hcell_hole_iff c1.val (Finset.mem_filter.1 c1.property).1).2 ⟨a2, hcs⟩)
          refine ⟨?_, hno_rev⟩
          dsimp only [cap]
          by_cases h1 : (E_h.filter (fun v => proj v = Sum.inr c1 ∧ proj (v.1 + 1, v.2) = Sum.inl a2)).Nonempty
          · have h2 : (E_v.filter (fun v => proj v = Sum.inr c1 ∧ proj (v.1, v.2 + 1) = Sum.inl a2)) = ∅ :=
              Finset.not_nonempty_iff_eq_empty.1 (fun hn => hnot_both ⟨h1, hn⟩)
            rw [h2, Finset.card_empty, add_zero]; exact hEh1
          · rw [Finset.not_nonempty_iff_eq_empty.1 h1, Finset.card_empty, zero_add]; exact hEv1
        | inr c2 =>
          have hEh1 : (E_h.filter (fun v => proj v = Sum.inr c1 ∧ proj (v.1 + 1, v.2) = Sum.inr c2)).card ≤ 1 := by
            apply hcard_le_one
            intro v1 h1 v2 h2
            simp only [Finset.mem_filter] at h1 h2
            have e1 : v1 = c1.val := hproj_solid v1 (hEh_sub v1 h1.1).1 c1 h1.2.1
            have e2 : v2 = c1.val := hproj_solid v2 (hEh_sub v2 h2.1).1 c1 h2.2.1
            exact e1.trans e2.symm
          have hEv1 : (E_v.filter (fun v => proj v = Sum.inr c1 ∧ proj (v.1, v.2 + 1) = Sum.inr c2)).card ≤ 1 := by
            apply hcard_le_one
            intro v1 h1 v2 h2
            simp only [Finset.mem_filter] at h1 h2
            have e1 : v1 = c1.val := hproj_solid v1 (hEv_sub v1 h1.1).1 c1 h1.2.1
            have e2 : v2 = c1.val := hproj_solid v2 (hEv_sub v2 h2.1).1 c1 h2.2.1
            exact e1.trans e2.symm
          have hlt_sum : ∀ u' w' : {v : ℕ × ℕ // v ∈ solidCells}, 0 < cap (Sum.inr u') (Sum.inr w') →
              u'.val.1 + u'.val.2 + 1 = w'.val.1 + w'.val.2 := by
            intro u' w' hpos
            by_cases hc : 0 < (E_h.filter (fun v => proj v = Sum.inr u' ∧ proj (v.1 + 1, v.2) = Sum.inr w')).card
            · obtain ⟨v, hv⟩ := Finset.card_pos.1 hc
              simp only [Finset.mem_filter] at hv
              have e1 : v = u'.val := hproj_solid v (hEh_sub v hv.1).1 u' hv.2.1
              have e2 : (v.1 + 1, v.2) = w'.val := hproj_solid _ (hEh_sub v hv.1).2 w' hv.2.2
              rw [← e1, ← e2]; dsimp; omega
            · have hc2 : 0 < (E_v.filter (fun v => proj v = Sum.inr u' ∧ proj (v.1, v.2 + 1) = Sum.inr w')).card := by dsimp [cap] at hpos; omega
              obtain ⟨v, hv⟩ := Finset.card_pos.1 hc2
              simp only [Finset.mem_filter] at hv
              have e1 : v = u'.val := hproj_solid v (hEv_sub v hv.1).1 u' hv.2.1
              have e2 : (v.1, v.2 + 1) = w'.val := hproj_solid _ (hEv_sub v hv.1).2 w' hv.2.2
              rw [← e1, ← e2]; dsimp; omega
          have hnot_both : ¬((E_h.filter (fun v => proj v = Sum.inr c1 ∧ proj (v.1 + 1, v.2) = Sum.inr c2)).Nonempty ∧
              (E_v.filter (fun v => proj v = Sum.inr c1 ∧ proj (v.1, v.2 + 1) = Sum.inr c2)).Nonempty) := by
            rintro ⟨⟨v1, h1⟩, ⟨v2, h2⟩⟩
            simp only [Finset.mem_filter] at h1 h2
            have e1a : v1 = c1.val := hproj_solid v1 (hEh_sub v1 h1.1).1 c1 h1.2.1
            have e1b : (v1.1 + 1, v1.2) = c2.val := hproj_solid _ (hEh_sub v1 h1.1).2 c2 h1.2.2
            have e2a : v2 = c1.val := hproj_solid v2 (hEv_sub v2 h2.1).1 c1 h2.2.1
            have e2b : (v2.1, v2.2 + 1) = c2.val := hproj_solid _ (hEv_sub v2 h2.1).2 c2 h2.2.2
            rw [e1a] at e1b; rw [e2a] at e2b
            have := congrArg Prod.fst (e1b.trans e2b.symm); dsimp at this; omega
          refine ⟨?_, fun ⟨h1, h2⟩ => by have := hlt_sum c1 c2 h1; have := hlt_sum c2 c1 h2; omega⟩
          dsimp only [cap]
          by_cases h1 : (E_h.filter (fun v => proj v = Sum.inr c1 ∧ proj (v.1 + 1, v.2) = Sum.inr c2)).Nonempty
          · have h2 : (E_v.filter (fun v => proj v = Sum.inr c1 ∧ proj (v.1, v.2 + 1) = Sum.inr c2)) = ∅ :=
              Finset.not_nonempty_iff_eq_empty.1 (fun hn => hnot_both ⟨h1, hn⟩)
            rw [h2, Finset.card_empty, add_zero]; exact hEh1
          · rw [Finset.not_nonempty_iff_eq_empty.1 h1, Finset.card_empty, zero_add]; exact hEv1
    let rimTerm : Finset (ℕ × ℕ) → ℤ := fun U => ∑ i ∈ Finset.range D,
      ((if (i, 0) ∈ U then dx rim i 0 else 0) + (if (D - 1, i) ∈ U then dy rim D i else 0) -
       (if (i, D - 1) ∈ U then dx rim i D else 0) - (if (0, i) ∈ U then dy rim 0 i else 0))
    have hrim_add : ∀ W : Finset V, rimTerm (Uof W) = ∑ u ∈ W, rimTerm (cellsOf u) := by
      intro W
      have h1 : ∀ (q : ℕ × ℕ) (val : ℤ), q ∈ cells →
          (if q ∈ Uof W then val else 0) = ∑ u ∈ W, if q ∈ cellsOf u then val else 0 := by
        intro q val hq
        by_cases hm : proj q ∈ W
        · rw [if_pos ((hUof_mem W q hq).2 hm)]
          rw [Finset.sum_eq_single (proj q)]
          · rw [if_pos (hproj_mem q hq)]
          · intro u _ hne; rw [if_neg (fun h => hne (hproj_eq q u h).symm)]
          · intro hnot; exact (hnot hm).elim
        · rw [if_neg (fun h => hm ((hUof_mem W q hq).1 h))]
          symm; apply Finset.sum_eq_zero
          intro u huW; rw [if_neg (fun h => hm (hproj_eq q u h ▸ huW))]
      dsimp only [rimTerm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have h0 : (i, 0) ∈ cells := Finset.mem_product.2 ⟨Finset.mem_range.2 hi, Finset.mem_range.2 hD_pos⟩
      have h1' : (D - 1, i) ∈ cells := Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 hi⟩
      have h2 : (i, D - 1) ∈ cells := Finset.mem_product.2 ⟨Finset.mem_range.2 hi, Finset.mem_range.2 (by omega)⟩
      have h3 : (0, i) ∈ cells := Finset.mem_product.2 ⟨Finset.mem_range.2 hD_pos, Finset.mem_range.2 hi⟩
      rw [h1 _ _ h0, h1 _ _ h1', h1 _ _ h2, h1 _ _ h3]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    let D_raw : V → ℤ := fun u =>
      (match u with | Sum.inl a => 6 * z a | Sum.inr _ => 0) - rimTerm (cellsOf u)
    have hD_raw_sum_W : ∀ W : Finset V,
        ∑ u ∈ W, D_raw u = 6 * (∑ a ∈ holes (Uof W), z a) - rimTerm (Uof W) := by
      intro W
      simp only [D_raw, Finset.sum_sub_distrib, ← hrim_add W]
      congr 1
      rw [hUof_holes W, Finset.mul_sum]
      have h1 : (∑ u ∈ W, match u with | Sum.inl a => 6 * z a | Sum.inr _ => 0) =
          ∑ u ∈ W.filter (fun u => ∃ a, u = Sum.inl a), match u with | Sum.inl a => 6 * z a | Sum.inr _ => 0 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro u _; cases u <;> simp
      rw [h1]
      apply Finset.sum_bij (fun u _ => match u with | Sum.inl a => a | Sum.inr _ => (⟨0, by omega⟩, ⟨0, by omega⟩))
      · intro u hu
        simp only [Finset.mem_filter] at hu
        obtain ⟨huW, a, rfl⟩ := hu
        exact Finset.mem_filter.2 ⟨Finset.mem_univ a, huW⟩
      · intro u1 h1 u2 h2 heq
        obtain ⟨_, a1, rfl⟩ := Finset.mem_filter.1 h1
        obtain ⟨_, a2, rfl⟩ := Finset.mem_filter.1 h2
        dsimp at heq; rw [heq]
      · intro a ha
        exact ⟨Sum.inl a, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ha).2, ⟨a, rfl⟩⟩, rfl⟩
      · intro u hu
        obtain ⟨_, a, rfl⟩ := Finset.mem_filter.1 hu; rfl
    have hUof_univ : Uof Finset.univ = cells := by
      ext v
      simp only [Uof, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨u, hu⟩ => hcellsOf_sub u hu, hcellsOf_cover v⟩
    have hD_raw_tot : ∑ u : V, D_raw u = 0 := by
      rw [hD_raw_sum_W Finset.univ, hUof_univ]
      have hh : holes cells = Finset.univ := by ext a; simp [holes, hbox_sub a (hloc_mem a)]
      rw [hh, htot]
      have hrim_all : rimTerm cells = around rim 0 0 D := by
        dsimp only [rimTerm, around]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        have h0 : (i, 0) ∈ cells := Finset.mem_product.2 ⟨Finset.mem_range.2 hi, Finset.mem_range.2 hD_pos⟩
        have h1' : (D - 1, i) ∈ cells := Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 hi⟩
        have h2 : (i, D - 1) ∈ cells := Finset.mem_product.2 ⟨Finset.mem_range.2 hi, Finset.mem_range.2 (by omega)⟩
        have h3 : (0, i) ∈ cells := Finset.mem_product.2 ⟨Finset.mem_range.2 hD_pos, Finset.mem_range.2 hi⟩
        simp [h0, h1', h2, h3]
      rw [hrim_all, sub_self]
    have hcut_eq : ∀ W : Finset V,
        (∑ u ∈ W, ∑ w ∈ Wᶜ, ((cap u w : ℤ) + (cap w u : ℤ))) = boundary (Uof W) := by
      intro W
      have hcap_sum : ∀ (P : V → V → Prop),
          (∑ u : V, ∑ w : V, if P u w then (cap u w : ℤ) else 0) =
          (∑ v ∈ E_h, if P (proj v) (proj (v.1 + 1, v.2)) then (1 : ℤ) else 0) +
          (∑ v ∈ E_v, if P (proj v) (proj (v.1, v.2 + 1)) then (1 : ℤ) else 0) := by
        intro P
        have hpart : ∀ (E0 : Finset (ℕ × ℕ)) (f1 f2 : ℕ × ℕ → V),
            (∑ u : V, ∑ w : V, if P u w then ((E0.filter (fun v => f1 v = u ∧ f2 v = w)).card : ℤ) else 0) =
            ∑ v ∈ E0, if P (f1 v) (f2 v) then (1 : ℤ) else 0 := by
          intro E0 f1 f2
          have hstep1 : ∀ u w : V,
              (if P u w then ((E0.filter (fun v => f1 v = u ∧ f2 v = w)).card : ℤ) else 0) =
              ∑ v ∈ E0, if P u w ∧ f1 v = u ∧ f2 v = w then (1 : ℤ) else 0 := by
            intro u w
            by_cases hP : P u w
            · simp only [hP, true_and, ↓reduceIte, Finset.sum_boole]
            · simp [hP]
          simp_rw [hstep1]
          trans (∑ v ∈ E0, ∑ u : V, ∑ w : V, if P u w ∧ f1 v = u ∧ f2 v = w then (1 : ℤ) else 0)
          · trans (∑ u : V, ∑ v ∈ E0, ∑ w : V, if P u w ∧ f1 v = u ∧ f2 v = w then (1 : ℤ) else 0)
            · apply Finset.sum_congr rfl; intro u _; exact Finset.sum_comm
            · exact Finset.sum_comm
          · apply Finset.sum_congr rfl
            intro v _
            rw [Finset.sum_eq_single (f1 v)]
            · rw [Finset.sum_eq_single (f2 v)]
              · simp
              · intro w _ hne; simp [Ne.symm hne]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro u _ hne
              apply Finset.sum_eq_zero; intro w _; simp [Ne.symm hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
        simp only [cap, Nat.cast_add, ite_add_zero]
        simp_rw [Finset.sum_add_distrib]
        rw [hpart E_h proj (fun v => proj (v.1 + 1, v.2)),
            hpart E_v proj (fun v => proj (v.1, v.2 + 1))]
      have hL : (∑ u ∈ W, ∑ w ∈ Wᶜ, ((cap u w : ℤ) + (cap w u : ℤ))) =
          ∑ u : V, ∑ w : V, if (u ∈ W ∧ w ∉ W) ∨ (u ∉ W ∧ w ∈ W) then (cap u w : ℤ) else 0 := by
        have h1 : (∑ u ∈ W, ∑ w ∈ Wᶜ, (cap u w : ℤ)) =
            ∑ u : V, ∑ w : V, if u ∈ W ∧ w ∉ W then (cap u w : ℤ) else 0 := by
          symm
          have hrow : ∀ u : V, (∑ w : V, if u ∈ W ∧ w ∉ W then (cap u w : ℤ) else 0) =
              if u ∈ W then ∑ w ∈ Wᶜ, (cap u w : ℤ) else 0 := by
            intro u
            by_cases hu : u ∈ W
            · simp only [hu, true_and, ↓reduceIte, ← Finset.sum_filter]
              congr 1; ext w; simp
            · simp only [hu, false_and, ↓reduceIte, Finset.sum_const_zero]
          simp_rw [hrow, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        have h2 : (∑ u ∈ W, ∑ w ∈ Wᶜ, (cap w u : ℤ)) =
            ∑ u : V, ∑ w : V, if u ∉ W ∧ w ∈ W then (cap u w : ℤ) else 0 := by
          rw [Finset.sum_comm]
          symm
          have hrow : ∀ u : V, (∑ w : V, if u ∉ W ∧ w ∈ W then (cap u w : ℤ) else 0) =
              if u ∉ W then ∑ w ∈ W, (cap u w : ℤ) else 0 := by
            intro u
            by_cases hu : u ∈ W
            · simp only [hu, not_true_eq_false, false_and, ↓reduceIte, Finset.sum_const_zero]
            · simp only [hu, not_false_eq_true, true_and, ↓reduceIte, ← Finset.sum_filter,
                Finset.filter_mem_eq_inter, Finset.univ_inter]
          simp_rw [hrow, ← Finset.sum_filter]
          congr 1; ext u; simp
        simp_rw [Finset.sum_add_distrib]
        rw [h1, h2, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro u _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro w _
        by_cases hu : u ∈ W <;> by_cases hw : w ∈ W <;> simp [hu, hw]
      rw [hL]
      have hcs : (∑ u : V, ∑ w : V, if (u ∈ W ∧ w ∉ W) ∨ (u ∉ W ∧ w ∈ W) then (cap u w : ℤ) else 0) =
          (∑ v ∈ E_h, if (proj v ∈ W ∧ proj (v.1 + 1, v.2) ∉ W) ∨ (proj v ∉ W ∧ proj (v.1 + 1, v.2) ∈ W) then (1 : ℤ) else 0) +
          (∑ v ∈ E_v, if (proj v ∈ W ∧ proj (v.1, v.2 + 1) ∉ W) ∨ (proj v ∉ W ∧ proj (v.1, v.2 + 1) ∈ W) then (1 : ℤ) else 0) := by
        convert hcap_sum (fun u w => (u ∈ W ∧ w ∉ W) ∨ (u ∉ W ∧ w ∈ W))
      rw [hcs]
      dsimp only [boundary]
      rw [Finset.sum_add_distrib]
      congr 1
      · simp only [E_h, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro v hv
        by_cases hlt : v.1 + 1 < D
        · have hv2 : (v.1 + 1, v.2) ∈ cells :=
            Finset.mem_product.2 ⟨Finset.mem_range.2 hlt, (Finset.mem_product.1 hv).2⟩
          rw [if_pos hlt]
          dsimp only [crossed]
          rw [hUof_mem W v hv, hUof_mem W _ hv2]
          by_cases heq : proj v = proj (v.1 + 1, v.2)
          · simp [heq]
          · rw [if_pos ⟨hlt, heq⟩]
            by_cases h1 : proj v ∈ W <;> by_cases h2 : proj (v.1 + 1, v.2) ∈ W <;> simp [h1, h2]
        · simp [hlt]
      · simp only [E_v, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro v hv
        by_cases hlt : v.2 + 1 < D
        · have hv2 : (v.1, v.2 + 1) ∈ cells :=
            Finset.mem_product.2 ⟨(Finset.mem_product.1 hv).1, Finset.mem_range.2 hlt⟩
          rw [if_pos hlt]
          dsimp only [crossed]
          rw [hUof_mem W v hv, hUof_mem W _ hv2]
          by_cases heq : proj v = proj (v.1, v.2 + 1)
          · simp [heq]
          · rw [if_pos ⟨hlt, heq⟩]
            by_cases h1 : proj v ∈ W <;> by_cases h2 : proj (v.1, v.2 + 1) ∈ W <;> simp [h1, h2]
        · simp [hlt]
    have hdeg_parity : ∀ u : V,
        Even ((∑ w : V, (cap u w : ℤ)) - (∑ w : V, (cap w u : ℤ)) - D_raw u) := by
      intro u
      have hsub_ev : ∀ a b : ℤ, Even (a + b) → Even (a - b) := fun a b ⟨k, hk⟩ => ⟨k - b, by omega⟩
      have htot_deg : (∑ w : V, ((cap u w : ℤ) + (cap w u : ℤ))) = boundary (Uof {u}) := by
        have h := hcut_eq {u}
        simp only [Finset.sum_singleton] at h
        have hc0 : cap u u = 0 := by
          have : ¬(0 < cap u u ∧ 0 < cap u u) := (hcap_le1 u u).2
          omega
        have hcompl : (∑ w ∈ ({u} : Finset V)ᶜ, ((cap u w : ℤ) + (cap w u : ℤ))) =
            ∑ w : V, ((cap u w : ℤ) + (cap w u : ℤ)) := by
          have := Finset.sum_add_sum_compl {u} (fun w => (cap u w : ℤ) + (cap w u : ℤ))
          simp only [Finset.sum_singleton, hc0, Nat.cast_zero, add_zero, zero_add] at this
          exact this
        rw [← hcompl, h]
      have hdiff_ev : Even ((∑ w : V, (cap u w : ℤ)) - (∑ w : V, (cap w u : ℤ)) - D_raw u) ↔
          Even (boundary (Uof {u}) + D_raw u) := by
        rw [← htot_deg]
        simp only [Finset.sum_add_distrib]
        constructor <;> rintro ⟨k, hk⟩
        · exact ⟨k + (∑ w : V, (cap w u : ℤ)) + D_raw u, by omega⟩
        · exact ⟨k - (∑ w : V, (cap w u : ℤ)) - D_raw u, by omega⟩
      rw [hdiff_ev]
      have hU_eq : Uof {u} = cellsOf u := by simp [Uof]
      rw [hU_eq]
      cases u with
      | inl a =>
        have hrim0 : rimTerm (holeBox a) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          have hnot0 : (i, 0) ∉ holeBox a := fun h => by have := (hhole_interior a _ h).2.2.1; omega
          have hnot1 : (D - 1, i) ∉ holeBox a := fun h => by have := (hhole_interior a _ h).2.1; omega
          have hnot2 : (i, D - 1) ∉ holeBox a := fun h => by have := (hhole_interior a _ h).2.2.2; omega
          have hnot3 : (0, i) ∉ holeBox a := fun h => by have := (hhole_interior a _ h).1; omega
          simp [hnot0, hnot1, hnot2, hnot3]
        have hbd_ev : Even (boundary (holeBox a)) := by
          have hones := sum_cellCirc_green D hD_pos (fun _ _ => 1) (fun _ _ => 1) (holeBox a) (hbox_sub a)
          have hzero_l : (∑ v ∈ holeBox a, cellCirc (fun _ _ => 1) (fun _ _ => 1) v.1 v.2) = 0 := by
            apply Finset.sum_eq_zero; intro v _; simp [cellCirc]
          have hzero_r : (∑ i ∈ Finset.range D,
              ((if (i, 0) ∈ holeBox a then (1 : ℤ) else 0) + (if (D - 1, i) ∈ holeBox a then 1 else 0) -
               (if (i, D - 1) ∈ holeBox a then 1 else 0) - (if (0, i) ∈ holeBox a then 1 else 0))) = 0 := by
            apply Finset.sum_eq_zero; intro i _
            have hnot0 : (i, 0) ∉ holeBox a := fun h => by have := (hhole_interior a _ h).2.2.1; omega
            have hnot1 : (D - 1, i) ∉ holeBox a := fun h => by have := (hhole_interior a _ h).2.1; omega
            have hnot2 : (i, D - 1) ∉ holeBox a := fun h => by have := (hhole_interior a _ h).2.2.2; omega
            have hnot3 : (0, i) ∉ holeBox a := fun h => by have := (hhole_interior a _ h).1; omega
            simp [hnot0, hnot1, hnot2, hnot3]
          rw [hzero_l, hzero_r, zero_add] at hones
          have hsum_ev : Even (boundary (holeBox a) +
              (∑ v ∈ cells,
                ((if v.1 + 1 < D then
                    (if v ∈ holeBox a ∧ (v.1 + 1, v.2) ∉ holeBox a then (1 : ℤ)
                     else if v ∉ holeBox a ∧ (v.1 + 1, v.2) ∈ holeBox a then -1
                     else 0)
                  else 0) +
                 (if v.2 + 1 < D then
                    (if v ∈ holeBox a ∧ (v.1, v.2 + 1) ∉ holeBox a then (-1 : ℤ)
                     else if v ∉ holeBox a ∧ (v.1, v.2 + 1) ∈ holeBox a then 1
                     else 0)
                  else 0)))) := by
            dsimp only [boundary]
            rw [← Finset.sum_add_distrib]
            apply Finset.even_sum
            intro v _
            have hA : Even ((if v.1 + 1 < D then crossed (holeBox a) v (v.1 + 1, v.2) else 0) +
                (if v.1 + 1 < D then
                    (if v ∈ holeBox a ∧ (v.1 + 1, v.2) ∉ holeBox a then (1 : ℤ)
                     else if v ∉ holeBox a ∧ (v.1 + 1, v.2) ∈ holeBox a then -1
                     else 0) else 0)) := by
              dsimp only [crossed]
              by_cases hlt : v.1 + 1 < D
              · by_cases h1 : v ∈ holeBox a <;> by_cases h2 : (v.1 + 1, v.2) ∈ holeBox a <;>
                  (simp [hlt, h1, h2]; try exact ⟨0, rfl⟩; try exact ⟨1, rfl⟩; try exact ⟨-1, rfl⟩)
              · simp only [hlt, ↓reduceIte]; exact ⟨0, by ring⟩
            have hB : Even ((if v.2 + 1 < D then crossed (holeBox a) v (v.1, v.2 + 1) else 0) +
                (if v.2 + 1 < D then
                    (if v ∈ holeBox a ∧ (v.1, v.2 + 1) ∉ holeBox a then (-1 : ℤ)
                     else if v ∉ holeBox a ∧ (v.1, v.2 + 1) ∈ holeBox a then 1
                     else 0) else 0)) := by
              dsimp only [crossed]
              by_cases hlt : v.2 + 1 < D
              · by_cases h1 : v ∈ holeBox a <;> by_cases h2 : (v.1, v.2 + 1) ∈ holeBox a <;>
                  (simp [hlt, h1, h2]; try exact ⟨0, rfl⟩; try exact ⟨1, rfl⟩; try exact ⟨-1, rfl⟩)
              · simp only [hlt, ↓reduceIte]; exact ⟨0, by ring⟩
            obtain ⟨ka, hka⟩ := hA; obtain ⟨kb, hkb⟩ := hB
            exact ⟨ka + kb, by omega⟩
          rw [← hones, add_zero] at hsum_ev
          exact hsum_ev
        obtain ⟨kb, hkb⟩ := hbd_ev
        dsimp only [D_raw, cellsOf]
        rw [hrim0, sub_zero]
        exact ⟨kb + 3 * z a, by omega⟩
      | inr c =>
        have hstep_odd : ∀ u v : Fin 3, step u v = 1 ∨ step u v = -1 := fun u v => by
          dsimp only [step]; split_ifs <;> simp
        have hones := sum_cellCirc_green D hD_pos (fun _ _ => 1) (fun _ _ => 1) {c.val}
          (Finset.singleton_subset_iff.2 (Finset.mem_filter.1 c.property).1)
        have hzero_l : (∑ v ∈ ({c.val} : Finset (ℕ × ℕ)), cellCirc (fun _ _ => 1) (fun _ _ => 1) v.1 v.2) = 0 := by
          simp [cellCirc]
        rw [hzero_l] at hones
        have hrim_par : Even (rimTerm {c.val} -
            ∑ i ∈ Finset.range D,
              ((if (i, 0) ∈ ({c.val} : Finset (ℕ × ℕ)) then (1 : ℤ) else 0) +
               (if (D - 1, i) ∈ ({c.val} : Finset (ℕ × ℕ)) then 1 else 0) -
               (if (i, D - 1) ∈ ({c.val} : Finset (ℕ × ℕ)) then 1 else 0) -
               (if (0, i) ∈ ({c.val} : Finset (ℕ × ℕ)) then 1 else 0))) := by
          dsimp only [rimTerm]
          rw [← Finset.sum_sub_distrib]
          apply Finset.even_sum
          intro i _
          have e1 : Even ((if (i, 0) ∈ ({c.val} : Finset (ℕ × ℕ)) then dx rim i 0 else 0) -
              (if (i, 0) ∈ ({c.val} : Finset (ℕ × ℕ)) then (1 : ℤ) else 0)) := by
            split_ifs
            · dsimp only [dx]; rcases hstep_odd (rim i 0) (rim (i + 1) 0) with h | h <;> rw [h]
              · exact ⟨0, by ring⟩
              · exact ⟨-1, by ring⟩
            · exact ⟨0, by ring⟩
          have e2 : Even ((if (D - 1, i) ∈ ({c.val} : Finset (ℕ × ℕ)) then dy rim D i else 0) -
              (if (D - 1, i) ∈ ({c.val} : Finset (ℕ × ℕ)) then (1 : ℤ) else 0)) := by
            split_ifs
            · dsimp only [dy]; rcases hstep_odd (rim D i) (rim D (i + 1)) with h | h <;> rw [h]
              · exact ⟨0, by ring⟩
              · exact ⟨-1, by ring⟩
            · exact ⟨0, by ring⟩
          have e3 : Even ((if (i, D - 1) ∈ ({c.val} : Finset (ℕ × ℕ)) then dx rim i D else 0) -
              (if (i, D - 1) ∈ ({c.val} : Finset (ℕ × ℕ)) then (1 : ℤ) else 0)) := by
            split_ifs
            · dsimp only [dx]; rcases hstep_odd (rim i D) (rim (i + 1) D) with h | h <;> rw [h]
              · exact ⟨0, by ring⟩
              · exact ⟨-1, by ring⟩
            · exact ⟨0, by ring⟩
          have e4 : Even ((if (0, i) ∈ ({c.val} : Finset (ℕ × ℕ)) then dy rim 0 i else 0) -
              (if (0, i) ∈ ({c.val} : Finset (ℕ × ℕ)) then (1 : ℤ) else 0)) := by
            split_ifs
            · dsimp only [dy]; rcases hstep_odd (rim 0 i) (rim 0 (i + 1)) with h | h <;> rw [h]
              · exact ⟨0, by ring⟩
              · exact ⟨-1, by ring⟩
            · exact ⟨0, by ring⟩
          obtain ⟨k1, hk1⟩ := e1; obtain ⟨k2, hk2⟩ := e2; obtain ⟨k3, hk3⟩ := e3; obtain ⟨k4, hk4⟩ := e4
          exact ⟨k1 + k2 - k3 - k4, by omega⟩
        have hbd_par : Even (boundary {c.val} +
            (∑ v ∈ cells,
              ((if v.1 + 1 < D then
                  (if v ∈ ({c.val} : Finset (ℕ × ℕ)) ∧ (v.1 + 1, v.2) ∉ ({c.val} : Finset (ℕ × ℕ)) then (1 : ℤ)
                   else if v ∉ ({c.val} : Finset (ℕ × ℕ)) ∧ (v.1 + 1, v.2) ∈ ({c.val} : Finset (ℕ × ℕ)) then -1
                   else 0)
                else 0) +
               (if v.2 + 1 < D then
                  (if v ∈ ({c.val} : Finset (ℕ × ℕ)) ∧ (v.1, v.2 + 1) ∉ ({c.val} : Finset (ℕ × ℕ)) then (-1 : ℤ)
                   else if v ∉ ({c.val} : Finset (ℕ × ℕ)) ∧ (v.1, v.2 + 1) ∈ ({c.val} : Finset (ℕ × ℕ)) then 1
                   else 0)
                else 0)))) := by
          dsimp only [boundary]
          rw [← Finset.sum_add_distrib]
          apply Finset.even_sum
          intro v _
          have hA : Even ((if v.1 + 1 < D then crossed {c.val} v (v.1 + 1, v.2) else 0) +
              (if v.1 + 1 < D then
                  (if v ∈ ({c.val} : Finset (ℕ × ℕ)) ∧ (v.1 + 1, v.2) ∉ ({c.val} : Finset (ℕ × ℕ)) then (1 : ℤ)
                   else if v ∉ ({c.val} : Finset (ℕ × ℕ)) ∧ (v.1 + 1, v.2) ∈ ({c.val} : Finset (ℕ × ℕ)) then -1
                   else 0) else 0)) := by
            dsimp only [crossed]
            by_cases hlt : v.1 + 1 < D
            · by_cases h1 : v ∈ ({c.val} : Finset (ℕ × ℕ)) <;> by_cases h2 : (v.1 + 1, v.2) ∈ ({c.val} : Finset (ℕ × ℕ)) <;>
                (simp [hlt, h1, h2]; try exact ⟨0, rfl⟩; try exact ⟨1, rfl⟩; try exact ⟨-1, rfl⟩)
            · simp only [hlt, ↓reduceIte]; exact ⟨0, by ring⟩
          have hB : Even ((if v.2 + 1 < D then crossed {c.val} v (v.1, v.2 + 1) else 0) +
              (if v.2 + 1 < D then
                  (if v ∈ ({c.val} : Finset (ℕ × ℕ)) ∧ (v.1, v.2 + 1) ∉ ({c.val} : Finset (ℕ × ℕ)) then (-1 : ℤ)
                   else if v ∉ ({c.val} : Finset (ℕ × ℕ)) ∧ (v.1, v.2 + 1) ∈ ({c.val} : Finset (ℕ × ℕ)) then 1
                   else 0) else 0)) := by
            dsimp only [crossed]
            by_cases hlt : v.2 + 1 < D
            · by_cases h1 : v ∈ ({c.val} : Finset (ℕ × ℕ)) <;> by_cases h2 : (v.1, v.2 + 1) ∈ ({c.val} : Finset (ℕ × ℕ)) <;>
                (simp [hlt, h1, h2]; try exact ⟨0, rfl⟩; try exact ⟨1, rfl⟩; try exact ⟨-1, rfl⟩)
            · simp only [hlt, ↓reduceIte]; exact ⟨0, by ring⟩
          obtain ⟨ka, hka⟩ := hA; obtain ⟨kb, hkb⟩ := hB
          exact ⟨ka + kb, by omega⟩
        obtain ⟨k1, hk1⟩ := hrim_par; obtain ⟨k2, hk2⟩ := hbd_par
        dsimp only [D_raw, cellsOf]
        dsimp only [cells] at hk2
        exact ⟨k2 - k1, by omega⟩
    let B : V → ℤ := fun u => ((∑ w : V, (cap u w : ℤ)) - (∑ w : V, (cap w u : ℤ)) - D_raw u) / 2
    have h2B : ∀ u : V, 2 * B u = (∑ w : V, (cap u w : ℤ)) - (∑ w : V, (cap w u : ℤ)) - D_raw u := by
      intro u; obtain ⟨k, hk⟩ := hdeg_parity u
      dsimp only [B]; omega
    have hsumB : ∑ u : V, B u = 0 := by
      have h2 : 2 * (∑ u : V, B u) = 0 := by
        rw [Finset.mul_sum]
        simp_rw [h2B]
        simp only [Finset.sum_sub_distrib, hD_raw_tot, sub_zero]
        rw [Finset.sum_comm (f := fun u w => (cap w u : ℤ))]
        exact sub_self _
      omega
    have hcutB : ∀ W : Finset V, ∑ u ∈ W, B u ≤ ∑ u ∈ W, ∑ w ∈ Wᶜ, (cap u w : ℤ) := by
      intro W
      have h2 : 2 * (∑ u ∈ W, B u) ≤ 2 * (∑ u ∈ W, ∑ w ∈ Wᶜ, (cap u w : ℤ)) := by
        rw [Finset.mul_sum]
        simp_rw [h2B]
        simp only [Finset.sum_sub_distrib]
        have hnet_cap : (∑ u ∈ W, ∑ w : V, (cap u w : ℤ)) - (∑ u ∈ W, ∑ w : V, (cap w u : ℤ)) =
            (∑ u ∈ W, ∑ w ∈ Wᶜ, (cap u w : ℤ)) - (∑ u ∈ W, ∑ w ∈ Wᶜ, (cap w u : ℤ)) := by
          have hs : ∀ f : V → V → ℤ,
              ∑ u ∈ W, ∑ w : V, f u w = (∑ u ∈ W, ∑ w ∈ W, f u w) + (∑ u ∈ W, ∑ w ∈ Wᶜ, f u w) := by
            intro f; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro u _
            exact (Finset.sum_add_sum_compl W (f u)).symm
          rw [hs (fun u w => (cap u w : ℤ)), hs (fun u w => (cap w u : ℤ))]
          have hdiag : (∑ u ∈ W, ∑ w ∈ W, (cap u w : ℤ)) = ∑ u ∈ W, ∑ w ∈ W, (cap w u : ℤ) := Finset.sum_comm
          rw [hdiag]; ring
        have hcomp_D : -(∑ u ∈ W, D_raw u) = ∑ u ∈ Wᶜ, D_raw u := by
          have := Finset.sum_add_sum_compl W D_raw
          rw [hD_raw_tot] at this; omega
        have hcut_Wc : ∑ u ∈ Wᶜ, D_raw u ≤ boundary (Uof Wᶜ) := by
          rw [hD_raw_sum_W Wᶜ]
          have hct := hcuts (Uof Wᶜ) (hUof_reg Wᶜ)
          have hct' : 6 * (∑ a ∈ holes (Uof Wᶜ), z a) ≤ boundary (Uof Wᶜ) + rimTerm (Uof Wᶜ) := by
            convert hct
          omega
        have hbd_symm : boundary (Uof Wᶜ) = ∑ u ∈ W, ∑ w ∈ Wᶜ, ((cap u w : ℤ) + (cap w u : ℤ)) := by
          rw [← hcut_eq Wᶜ]
          have hcc : Wᶜᶜ = W := compl_compl W
          rw [hcc, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro u _
          apply Finset.sum_congr rfl; intro w _; ring
        rw [hnet_cap]
        have hadd := Finset.sum_add_distrib (s := W) (f := fun u => ∑ w ∈ Wᶜ, (cap u w : ℤ))
          (g := fun u => ∑ w ∈ Wᶜ, (cap w u : ℤ))
        simp_rw [Finset.sum_add_distrib] at hbd_symm
        omega
      omega
    obtain ⟨φ, hφ_le, hφ_net⟩ := integral_transshipment cap B hsumB hcutB
    let sgn : V → V → ℤ := fun u w => (cap u w : ℤ) - 2 * (φ u w : ℤ)
    have hsgn_edge : ∀ u w : V, cap u w = 1 → sgn u w = 1 ∨ sgn u w = -1 := by
      intro u w hc
      have := hφ_le u w
      dsimp only [sgn]; rw [hc]; omega
    have hsgn_net : ∀ u : V, (∑ w : V, sgn u w) - (∑ w : V, sgn w u) = D_raw u := by
      intro u
      have h1 := h2B u
      have h2 := hφ_net u
      dsimp only [sgn]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      omega
    let hy : ℕ → ℕ → ℤ := fun x y =>
      if x = 0 then dy rim 0 y
      else if x = D then dy rim D y
      else if hlt : x < D ∧ y < D then
        if proj (x - 1, y) = proj (x, y) then 0
        else sgn (proj (x - 1, y)) (proj (x, y))
      else 0
    let hx : ℕ → ℕ → ℤ := fun x y =>
      if y = 0 then dx rim x 0
      else if y = D then dx rim x D
      else if hlt : x < D ∧ y < D then
        if proj (x, y - 1) = proj (x, y) then 0
        else -sgn (proj (x, y - 1)) (proj (x, y))
      else 0
    have hcirc_node : ∀ u : V, ∑ v ∈ cellsOf u, cellCirc hx hy v.1 v.2 =
        match u with | Sum.inl a => 6 * z a | Sum.inr _ => 0 := by
      intro u
      rw [sum_cellCirc_green D hD_pos hx hy (cellsOf u) (hcellsOf_sub u)]
      have hrim_u : (∑ i ∈ Finset.range D,
          ((if (i, 0) ∈ cellsOf u then hx i 0 else 0) + (if (D - 1, i) ∈ cellsOf u then hy D i else 0) -
           (if (i, D - 1) ∈ cellsOf u then hx i D else 0) - (if (0, i) ∈ cellsOf u then hy 0 i else 0))) =
          rimTerm (cellsOf u) := by
        dsimp only [rimTerm]
        apply Finset.sum_congr rfl; intro i _
        have h1 : hx i 0 = dx rim i 0 := by simp [hx]
        have h2 : hx i D = dx rim i D := by simp [hx, Nat.ne_of_gt hD_pos]
        have h3 : hy 0 i = dy rim 0 i := by simp [hy]
        have h4 : hy D i = dy rim D i := by simp [hy, Nat.ne_of_gt hD_pos]
        rw [h1, h2, h3, h4]
      have hbd_u : (∑ v ∈ cells,
          ((if v.1 + 1 < D then
              (if v ∈ cellsOf u ∧ (v.1 + 1, v.2) ∉ cellsOf u then hy (v.1 + 1) v.2
               else if v ∉ cellsOf u ∧ (v.1 + 1, v.2) ∈ cellsOf u then -hy (v.1 + 1) v.2
               else 0)
            else 0) +
           (if v.2 + 1 < D then
              (if v ∈ cellsOf u ∧ (v.1, v.2 + 1) ∉ cellsOf u then -hx v.1 (v.2 + 1)
               else if v ∉ cellsOf u ∧ (v.1, v.2 + 1) ∈ cellsOf u then hx v.1 (v.2 + 1)
               else 0)
            else 0))) = (∑ w : V, sgn u w) - (∑ w : V, sgn w u) := by
        have hsgn_zero : ∀ u1 u2 : V, cap u1 u2 = 0 → sgn u1 u2 = 0 := by
          intro u1 u2 hc0
          have h0 : φ u1 u2 = 0 := by have := hφ_le u1 u2; omega
          simp [sgn, hc0, h0]
        have hsum_dir : ∀ (P : V → V → Prop),
            (∑ u1 : V, ∑ u2 : V, if P u1 u2 then sgn u1 u2 else 0) =
            (∑ v ∈ E_h, if P (proj v) (proj (v.1 + 1, v.2)) then sgn (proj v) (proj (v.1 + 1, v.2)) else 0) +
            (∑ v ∈ E_v, if P (proj v) (proj (v.1, v.2 + 1)) then sgn (proj v) (proj (v.1, v.2 + 1)) else 0) := by
          intro P
          have hcell_pair : ∀ u1 u2 : V,
              (if P u1 u2 then sgn u1 u2 else 0) =
              ((E_h.filter (fun v => proj v = u1 ∧ proj (v.1 + 1, v.2) = u2)).card : ℤ) * (if P u1 u2 then sgn u1 u2 else 0) +
              ((E_v.filter (fun v => proj v = u1 ∧ proj (v.1, v.2 + 1) = u2)).card : ℤ) * (if P u1 u2 then sgn u1 u2 else 0) := by
            intro u1 u2
            by_cases hc : cap u1 u2 = 0
            · have hs0 := hsgn_zero u1 u2 hc
              have hc1 : (E_h.filter (fun v => proj v = u1 ∧ proj (v.1 + 1, v.2) = u2)).card = 0 := by dsimp [cap] at hc; omega
              have hc2 : (E_v.filter (fun v => proj v = u1 ∧ proj (v.1, v.2 + 1) = u2)).card = 0 := by dsimp [cap] at hc; omega
              simp [hs0, hc1, hc2]
            · have hc1 : cap u1 u2 = 1 := by have := (hcap_le1 u1 u2).1; omega
              rw [← add_mul]
              have : ((E_h.filter (fun v => proj v = u1 ∧ proj (v.1 + 1, v.2) = u2)).card : ℤ) +
                  ((E_v.filter (fun v => proj v = u1 ∧ proj (v.1, v.2 + 1) = u2)).card : ℤ) = 1 := by
                have : (E_h.filter (fun v => proj v = u1 ∧ proj (v.1 + 1, v.2) = u2)).card +
                    (E_v.filter (fun v => proj v = u1 ∧ proj (v.1, v.2 + 1) = u2)).card = 1 := hc1
                omega
              rw [this, one_mul]
          have hpart : ∀ (E0 : Finset (ℕ × ℕ)) (f1 f2 : ℕ × ℕ → V),
              (∑ u1 : V, ∑ u2 : V, ((E0.filter (fun v => f1 v = u1 ∧ f2 v = u2)).card : ℤ) * (if P u1 u2 then sgn u1 u2 else 0)) =
              ∑ v ∈ E0, if P (f1 v) (f2 v) then sgn (f1 v) (f2 v) else 0 := by
            intro E0 f1 f2
            have hs1 : ∀ u1 u2 : V,
                ((E0.filter (fun v => f1 v = u1 ∧ f2 v = u2)).card : ℤ) * (if P u1 u2 then sgn u1 u2 else 0) =
                ∑ v ∈ E0, if f1 v = u1 ∧ f2 v = u2 then (if P u1 u2 then sgn u1 u2 else 0) else 0 := by
              intro u1 u2
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            simp_rw [hs1]
            trans (∑ v ∈ E0, ∑ u1 : V, ∑ u2 : V, if f1 v = u1 ∧ f2 v = u2 then (if P u1 u2 then sgn u1 u2 else 0) else 0)
            · trans (∑ u1 : V, ∑ v ∈ E0, ∑ u2 : V, if f1 v = u1 ∧ f2 v = u2 then (if P u1 u2 then sgn u1 u2 else 0) else 0)
              · apply Finset.sum_congr rfl; intro u1 _; exact Finset.sum_comm
              · exact Finset.sum_comm
            · apply Finset.sum_congr rfl; intro v _
              rw [Finset.sum_eq_single (f1 v)]
              · rw [Finset.sum_eq_single (f2 v)]
                · simp
                · intro u2 _ hne; simp [Ne.symm hne]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · intro u1 _ hne; apply Finset.sum_eq_zero; intro u2 _; simp [Ne.symm hne]
              · intro h; exact (h (Finset.mem_univ _)).elim
          have hrew_pair : (∑ u1 : V, ∑ u2 : V, if P u1 u2 then sgn u1 u2 else 0) =
              ∑ u1 : V, ∑ u2 : V,
                (((E_h.filter (fun v => proj v = u1 ∧ proj (v.1 + 1, v.2) = u2)).card : ℤ) * (if P u1 u2 then sgn u1 u2 else 0) +
                 ((E_v.filter (fun v => proj v = u1 ∧ proj (v.1, v.2 + 1) = u2)).card : ℤ) * (if P u1 u2 then sgn u1 u2 else 0)) :=
            Finset.sum_congr rfl (fun u1 _ => Finset.sum_congr rfl (fun u2 _ => hcell_pair u1 u2))
          rw [hrew_pair]
          simp_rw [Finset.sum_add_distrib]
          rw [hpart E_h proj (fun v => proj (v.1 + 1, v.2)),
              hpart E_v proj (fun v => proj (v.1, v.2 + 1))]
        have hout : (∑ w : V, sgn u w) = ∑ u1 : V, ∑ u2 : V, if u1 = u then sgn u1 u2 else 0 := by
          symm
          rw [Finset.sum_eq_single u]
          · simp
          · intro u1 _ hne; apply Finset.sum_eq_zero; intro u2 _; simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hin : (∑ w : V, sgn w u) = ∑ u1 : V, ∑ u2 : V, if u2 = u then sgn u1 u2 else 0 := by
          apply Finset.sum_congr rfl; intro u1 _
          symm
          rw [Finset.sum_eq_single u]
          · simp
          · intro u2 _ hne; simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hd1 : (∑ u1 : V, ∑ u2 : V, if u1 = u then sgn u1 u2 else 0) =
            (∑ v ∈ E_h, if proj v = u then sgn (proj v) (proj (v.1 + 1, v.2)) else 0) +
            (∑ v ∈ E_v, if proj v = u then sgn (proj v) (proj (v.1, v.2 + 1)) else 0) := by
          convert hsum_dir (fun u1 _ => u1 = u)
        have hd2 : (∑ u1 : V, ∑ u2 : V, if u2 = u then sgn u1 u2 else 0) =
            (∑ v ∈ E_h, if proj (v.1 + 1, v.2) = u then sgn (proj v) (proj (v.1 + 1, v.2)) else 0) +
            (∑ v ∈ E_v, if proj (v.1, v.2 + 1) = u then sgn (proj v) (proj (v.1, v.2 + 1)) else 0) := by
          convert hsum_dir (fun _ u2 => u2 = u)
        rw [hout, hin, hd1, hd2]
        rw [Finset.sum_add_distrib]
        have hpart_h : (∑ v ∈ cells, if v.1 + 1 < D then
              (if v ∈ cellsOf u ∧ (v.1 + 1, v.2) ∉ cellsOf u then hy (v.1 + 1) v.2
               else if v ∉ cellsOf u ∧ (v.1 + 1, v.2) ∈ cellsOf u then -hy (v.1 + 1) v.2
               else 0) else 0) =
            (∑ v ∈ E_h, if proj v = u then sgn (proj v) (proj (v.1 + 1, v.2)) else 0) -
            (∑ v ∈ E_h, if proj (v.1 + 1, v.2) = u then sgn (proj v) (proj (v.1 + 1, v.2)) else 0) := by
          rw [← Finset.sum_sub_distrib]
          simp only [E_h, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro v hv
          by_cases hlt : v.1 + 1 < D
          · have hv2 : (v.1 + 1, v.2) ∈ cells :=
              Finset.mem_product.2 ⟨Finset.mem_range.2 hlt, (Finset.mem_product.1 hv).2⟩
            have hy_val : hy (v.1 + 1) v.2 =
                if proj v = proj (v.1 + 1, v.2) then 0 else sgn (proj v) (proj (v.1 + 1, v.2)) := by
              dsimp only [hy]
              have hne0 : v.1 + 1 ≠ 0 := by omega
              have hneD : v.1 + 1 ≠ D := by omega
              have hyD : v.2 < D := Finset.mem_range.1 (Finset.mem_product.1 hv).2
              rw [if_neg hne0, if_neg hneD, dif_pos ⟨hlt, hyD⟩]
              simp only [Nat.add_sub_cancel]
            have hm1 : v ∈ cellsOf u ↔ proj v = u :=
              ⟨fun h => hproj_eq v u h, fun h => h ▸ hproj_mem v hv⟩
            have hm2 : (v.1 + 1, v.2) ∈ cellsOf u ↔ proj (v.1 + 1, v.2) = u :=
              ⟨fun h => hproj_eq _ u h, fun h => h ▸ hproj_mem _ hv2⟩
            by_cases h1 : proj v = u <;> by_cases h2 : proj (v.1 + 1, v.2) = u <;>
              by_cases heq : proj v = proj (v.1 + 1, v.2) <;>
              simp [hlt, hy_val, hm1, hm2, h1, h2, heq]
          · simp [hlt]
        have hpart_v : (∑ v ∈ cells, if v.2 + 1 < D then
              (if v ∈ cellsOf u ∧ (v.1, v.2 + 1) ∉ cellsOf u then -hx v.1 (v.2 + 1)
               else if v ∉ cellsOf u ∧ (v.1, v.2 + 1) ∈ cellsOf u then hx v.1 (v.2 + 1)
               else 0) else 0) =
            (∑ v ∈ E_v, if proj v = u then sgn (proj v) (proj (v.1, v.2 + 1)) else 0) -
            (∑ v ∈ E_v, if proj (v.1, v.2 + 1) = u then sgn (proj v) (proj (v.1, v.2 + 1)) else 0) := by
          rw [← Finset.sum_sub_distrib]
          simp only [E_v, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro v hv
          by_cases hlt : v.2 + 1 < D
          · have hv2 : (v.1, v.2 + 1) ∈ cells :=
              Finset.mem_product.2 ⟨(Finset.mem_product.1 hv).1, Finset.mem_range.2 hlt⟩
            have hx_val : hx v.1 (v.2 + 1) =
                if proj v = proj (v.1, v.2 + 1) then 0 else -sgn (proj v) (proj (v.1, v.2 + 1)) := by
              dsimp only [hx]
              have hne0 : v.2 + 1 ≠ 0 := by omega
              have hneD : v.2 + 1 ≠ D := by omega
              have hxD : v.1 < D := Finset.mem_range.1 (Finset.mem_product.1 hv).1
              rw [if_neg hne0, if_neg hneD, dif_pos ⟨hxD, hlt⟩]
              simp only [Nat.add_sub_cancel]
            have hm1 : v ∈ cellsOf u ↔ proj v = u :=
              ⟨fun h => hproj_eq v u h, fun h => h ▸ hproj_mem v hv⟩
            have hm2 : (v.1, v.2 + 1) ∈ cellsOf u ↔ proj (v.1, v.2 + 1) = u :=
              ⟨fun h => hproj_eq _ u h, fun h => h ▸ hproj_mem _ hv2⟩
            by_cases h1 : proj v = u <;> by_cases h2 : proj (v.1, v.2 + 1) = u <;>
              by_cases heq : proj v = proj (v.1, v.2 + 1) <;>
              simp [hlt, hx_val, hm1, hm2, h1, h2, heq] <;> split_ifs <;> ring
          · simp [hlt]
        rw [hpart_h, hpart_v]; ring
      dsimp only [cells] at hbd_u
      rw [hrim_u, hbd_u, hsgn_net u]
      dsimp only [D_raw]; ring
    have hcirc_solid : ∀ x < D, ∀ y < D, ¬isHoleCell (x, y) → cellCirc hx hy x y = 0 := by
      intro x hxD y hyD hsol
      have hc : (x, y) ∈ solidCells := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 hxD, Finset.mem_range.2 hyD⟩, hsol⟩
      have h := hcirc_node (Sum.inr ⟨(x, y), hc⟩)
      simpa [cellsOf] using h
    have hcirc_hole : ∀ a : F,
        ∑ i ∈ Finset.range l,
          (hx ((loc a).1 + i) (loc a).2 + hy ((loc a).1 + l) ((loc a).2 + i) -
           hx ((loc a).1 + i) ((loc a).2 + l) - hy (loc a).1 ((loc a).2 + i)) = 6 * z a := by
      intro a
      rw [← hbox_sum hx hy a]
      exact hcirc_node (Sum.inl a)
    have hx_pm1 : ∀ x < D, ∀ y ≤ D, mesh x y → mesh (x + 1) y → hx x y = 1 ∨ hx x y = -1 := by
      intro x hxD y hyD hm1 hm2
      dsimp only [hx]
      by_cases hy0 : y = 0
      · rw [if_pos hy0]; dsimp only [dx, step]; split_ifs <;> simp
      · rw [if_neg hy0]
        by_cases hyD' : y = D
        · rw [if_pos hyD']; dsimp only [dx, step]; split_ifs <;> simp
        · rw [if_neg hyD', dif_pos ⟨hxD, by omega⟩]
          have hne : proj (x, y - 1) ≠ proj (x, y) := by
            intro heq
            have hc1 : (x, y - 1) ∈ cells := Finset.mem_product.2 ⟨Finset.mem_range.2 hxD, Finset.mem_range.2 (by omega)⟩
            have hc2 : (x, y) ∈ cells := Finset.mem_product.2 ⟨Finset.mem_range.2 hxD, Finset.mem_range.2 (by omega)⟩
            have h1 := hproj_mem (x, y - 1) hc1
            have h2 := hproj_mem (x, y) hc2
            rw [heq] at h1
            cases hpv : proj (x, y) with
            | inr c =>
              rw [hpv] at h1 h2
              have e1 := Finset.mem_singleton.1 h1
              have e2 := Finset.mem_singleton.1 h2
              have := congrArg Prod.snd (e1.trans e2.symm); dsimp at this; omega
            | inl a =>
              rw [hpv] at h1 h2
              rw [hbox_mem_iff] at h1 h2
              have hxm : b ≤ x % p := h2.2.1
              have hx1_gt : ¬((x + 1) % p ≤ b) ∨ ¬(x % p ≤ b) := by
                have hltp : x % p < p := Nat.mod_lt x hp_pos
                by_cases hxb : x % p = b
                · left
                  have : (x + 1) % p = b + 1 := by
                    have := Nat.div_add_mod x p
                    have heq' : x + 1 = p * (x / p) + (b + 1) := by omega
                    rw [heq', Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp [p]; omega)]
                  omega
                · right; omega
              have hym1 : (y - 1) % p ≥ b := h1.2.2.2
              have hym2 : y % p ≥ b := h2.2.2.2
              have hyd1 : (y - 1) / p = a.2.val := h1.2.2.1
              have hyd2 : y / p = a.2.val := h2.2.2.1
              have hy_gt : b < y % p := by
                have d1 := Nat.div_add_mod (y - 1) p
                have d2 := Nat.div_add_mod y p
                rw [hyd1] at d1; rw [hyd2] at d2; omega
              dsimp only [mesh] at hm1 hm2
              omega
          rw [if_neg hne]
          have hmem_Ev : (x, y - 1) ∈ E_v := by
            simp only [E_v, Finset.mem_filter]
            have hsub : y - 1 + 1 = y := by omega
            refine ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 hxD, Finset.mem_range.2 (by omega)⟩, by omega, by rwa [hsub]⟩
          have hcap_pos : 0 < cap (proj (x, y - 1)) (proj (x, y)) := by
            have hsub : y - 1 + 1 = y := by omega
            have hmem : (x, y - 1) ∈ E_v.filter (fun v => proj v = proj (x, y - 1) ∧ proj (v.1, v.2 + 1) = proj (x, y)) :=
              Finset.mem_filter.2 ⟨hmem_Ev, rfl, by simp [hsub]⟩
            have hpos := Finset.card_pos.2 ⟨(x, y - 1), hmem⟩
            dsimp only [cap]; omega
          have hcap1 : cap (proj (x, y - 1)) (proj (x, y)) = 1 := by
            have := (hcap_le1 (proj (x, y - 1)) (proj (x, y))).1; omega
          rcases hsgn_edge _ _ hcap1 with h | h <;> simp [h]
    have hy_pm1 : ∀ x ≤ D, ∀ y < D, mesh x y → mesh x (y + 1) → hy x y = 1 ∨ hy x y = -1 := by
      intro x hxD y hyD hm1 hm2
      dsimp only [hy]
      by_cases hx0 : x = 0
      · rw [if_pos hx0]; dsimp only [dy, step]; split_ifs <;> simp
      · rw [if_neg hx0]
        by_cases hxD' : x = D
        · rw [if_pos hxD']; dsimp only [dy, step]; split_ifs <;> simp
        · rw [if_neg hxD', dif_pos ⟨by omega, hyD⟩]
          have hne : proj (x - 1, y) ≠ proj (x, y) := by
            intro heq
            have hc1 : (x - 1, y) ∈ cells := Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 hyD⟩
            have hc2 : (x, y) ∈ cells := Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 hyD⟩
            have h1 := hproj_mem (x - 1, y) hc1
            have h2 := hproj_mem (x, y) hc2
            rw [heq] at h1
            cases hpv : proj (x, y) with
            | inr c =>
              rw [hpv] at h1 h2
              have e1 := Finset.mem_singleton.1 h1
              have e2 := Finset.mem_singleton.1 h2
              have := congrArg Prod.fst (e1.trans e2.symm); dsimp at this; omega
            | inl a =>
              rw [hpv] at h1 h2
              rw [hbox_mem_iff] at h1 h2
              have hym : b ≤ y % p := h2.2.2.2
              have hy1_gt : ¬((y + 1) % p ≤ b) ∨ ¬(y % p ≤ b) := by
                have hltp : y % p < p := Nat.mod_lt y hp_pos
                by_cases hyb : y % p = b
                · left
                  have : (y + 1) % p = b + 1 := by
                    have := Nat.div_add_mod y p
                    have heq' : y + 1 = p * (y / p) + (b + 1) := by omega
                    rw [heq', Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp [p]; omega)]
                  omega
                · right; omega
              have hxm1 : (x - 1) % p ≥ b := h1.2.1
              have hxm2 : x % p ≥ b := h2.2.1
              have hxd1 : (x - 1) / p = a.1.val := h1.1
              have hxd2 : x / p = a.1.val := h2.1
              have hx_gt : b < x % p := by
                have d1 := Nat.div_add_mod (x - 1) p
                have d2 := Nat.div_add_mod x p
                rw [hxd1] at d1; rw [hxd2] at d2; omega
              dsimp only [mesh] at hm1 hm2
              omega
          rw [if_neg hne]
          have hmem_Eh : (x - 1, y) ∈ E_h := by
            simp only [E_h, Finset.mem_filter]
            have hsub : x - 1 + 1 = x := by omega
            refine ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 hyD⟩, by omega, by rwa [hsub]⟩
          have hcap_pos : 0 < cap (proj (x - 1, y)) (proj (x, y)) := by
            have hsub : x - 1 + 1 = x := by omega
            have hmem : (x - 1, y) ∈ E_h.filter (fun v => proj v = proj (x - 1, y) ∧ proj (v.1 + 1, v.2) = proj (x, y)) :=
              Finset.mem_filter.2 ⟨hmem_Eh, rfl, by simp [hsub]⟩
            have hpos := Finset.card_pos.2 ⟨(x - 1, y), hmem⟩
            dsimp only [cap]; omega
          have hcap1 : cap (proj (x - 1, y)) (proj (x, y)) = 1 := by
            have := (hcap_le1 (proj (x - 1, y)) (proj (x, y))).1; omega
          exact hsgn_edge _ _ hcap1
    let Hvert : ℕ → ℕ → ℤ := fun x y =>
      ((rim 0 0).val : ℤ) + (∑ i ∈ Finset.range x, hx i 0) + (∑ j ∈ Finset.range y, hy x j)
    let H : ℕ → ℕ → ℤ := fun x y =>
      if x % p ≤ b then Hvert x y
      else
        let x0 := (x / p) * p + b
        Hvert x0 y + ∑ i ∈ Finset.range (x - x0), hx (x0 + i) y
    have hHvert_col : ∀ x y, x < D → y ≤ D → x % p < b →
        Hvert (x + 1) y - Hvert x y = hx x y := by
      intro x y hxD hyD hxm
      have hrect := sum_cellCirc_rect hx hy x 0 1 y
      simp only [Finset.sum_range_one, Nat.add_zero, Nat.zero_add] at hrect
      have hzero : (∑ j ∈ Finset.range y, cellCirc hx hy x j) = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        rw [Finset.mem_range] at hj
        exact hcirc_solid x hxD j (by omega) (fun h => by dsimp only [isHoleCell] at h; omega)
      rw [hzero] at hrect
      dsimp only [Hvert]
      rw [Finset.sum_range_succ]
      simp only [Finset.sum_sub_distrib] at hrect
      omega
    have hH_dx : ∀ x < D, ∀ y ≤ D, mesh x y → mesh (x + 1) y →
        (H (x + 1) y - H x y) % 3 = (hx x y) % 3 := by
      intro x hxD y hyD hm1 hm2
      by_cases hx_lt : x % p < b
      · have hx1_le : (x + 1) % p ≤ b := by
          have d := Nat.div_add_mod x p
          have heq : x + 1 = p * (x / p) + (x % p + 1) := by omega
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
        have hx_le : x % p ≤ b := by omega
        dsimp only [H]; rw [if_pos hx1_le, if_pos hx_le, hHvert_col x y hxD hyD hx_lt]
      · have hxm_ge : b ≤ x % p := by omega
        have hxd_lt : x / p < s := by
          by_contra hge
          have hle : s * p ≤ (x / p) * p := Nat.mul_le_mul_right p (by omega)
          have hd := Nat.div_add_mod x p
          rw [Nat.mul_comm p] at hd
          dsimp only [D] at hxD; omega
        have hx1_gt : ¬((x + 1) % p ≤ b) ∨ (x + 1) % p = 0 := by
          have hltp : x % p < p := Nat.mod_lt x hp_pos
          by_cases hlast : x % p + 1 = p
          · right
            have d := Nat.div_add_mod x p
            have heq : x + 1 = p * (x / p + 1) := by nlinarith only [d, hlast]
            rw [heq, Nat.mul_mod_right]
          · left
            have d := Nat.div_add_mod x p
            have heq : x + 1 = p * (x / p) + (x % p + 1) := by omega
            rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
        by_cases hxb : x % p = b
        · have hx1_not : ¬((x + 1) % p ≤ b) := by
            have d := Nat.div_add_mod x p
            have heq : x + 1 = p * (x / p) + (b + 1) := by omega
            rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
          have hx1_div : (x + 1) / p = x / p := by
            have d := Nat.div_add_mod x p
            have heq : x + 1 = p * (x / p) + (b + 1) := by omega
            rw [heq, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (by omega : b + 1 < p), add_zero]
          have hx0 : (x / p) * p + b = x := by
            have d := Nat.div_add_mod x p; rw [Nat.mul_comm p] at d; omega
          dsimp only [H]
          rw [if_neg hx1_not, if_pos (by omega), hx1_div, hx0]
          have h1 : x + 1 - x = 1 := by omega
          rw [h1, Finset.sum_range_one, Nat.add_zero]
          ring_nf
        · have hx_not : ¬(x % p ≤ b) := by omega
          rcases hx1_gt with hx1_not | hx1_zero
          · have hx1_div : (x + 1) / p = x / p := by
              have hltp : x % p < p := Nat.mod_lt x hp_pos
              have hne : x % p + 1 < p := by
                by_contra hge
                have hlast : x % p + 1 = p := by omega
                have d := Nat.div_add_mod x p
                have heq : x + 1 = p * (x / p + 1) := by nlinarith only [d, hlast]
                rw [heq, Nat.mul_mod_right] at hx1_not
                exact hx1_not (Nat.zero_le b)
              have d := Nat.div_add_mod x p
              have heq : x + 1 = p * (x / p) + (x % p + 1) := by omega
              rw [heq, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hne, add_zero]
            have hx_ge : (x / p) * p + b ≤ x := by
              have d := Nat.div_add_mod x p; rw [Nat.mul_comm p] at d; omega
            dsimp only [H]
            rw [if_neg hx1_not, if_neg hx_not, hx1_div]
            have hsub : x + 1 - ((x / p) * p + b) = (x - ((x / p) * p + b)) + 1 := by omega
            rw [hsub, Finset.sum_range_succ]
            have hadd : (x / p) * p + b + (x - ((x / p) * p + b)) = x := by omega
            rw [hadd]
            ring_nf
          · have hx_last : x % p = p - 1 := by
              have hltp : x % p < p := Nat.mod_lt x hp_pos
              by_contra hne
              have hlt' : x % p + 1 < p := by omega
              have d := Nat.div_add_mod x p
              have heq : x + 1 = p * (x / p) + (x % p + 1) := by omega
              rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt'] at hx1_zero
              omega
            have hym_le : y % p ≤ b := by
              dsimp only [mesh] at hm1
              rcases hm1 with h | h
              · exact (hx_not h).elim
              · exact h
            let a1 : Fin s := ⟨x / p, hxd_lt⟩
            let x0 := a1.val * p + b
            have hx_eq : x + 1 = x0 + l := by
              have d := Nat.div_add_mod x p
              rw [Nat.mul_comm p] at d
              dsimp only [x0, a1]; omega
            have hsub_l : x - x0 = l - 1 := by omega
            have hrect := sum_cellCirc_rect hx hy x0 0 l y
            simp only [Nat.zero_add] at hrect
            have hsum_rect_mod : (∑ i ∈ Finset.range l, ∑ j ∈ Finset.range y, cellCirc hx hy (x0 + i) j) =
                6 * ∑ a2 ∈ Finset.univ.filter (fun a2 : Fin s => (a2.val + 1) * p ≤ y), z (a1, a2) := by
              let Rset : Finset (ℕ × ℕ) := (Finset.range l ×ˢ Finset.range y).image (fun q => (x0 + q.1, q.2))
              have hR_sum : (∑ i ∈ Finset.range l, ∑ j ∈ Finset.range y, cellCirc hx hy (x0 + i) j) =
                  ∑ v ∈ Rset, cellCirc hx hy v.1 v.2 := by
                have hinj : Set.InjOn (fun q : ℕ × ℕ => (x0 + q.1, q.2))
                    (((Finset.range l) ×ˢ (Finset.range y) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
                  rintro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) h.2
                rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h), Finset.sum_product]
              rw [hR_sum]
              have hR_reg : region Rset := by
                refine ⟨fun v hv => ?_, fun a qx hqx qy hqy => ?_⟩
                · simp only [Rset, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hv
                  obtain ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩ := hv
                  exact Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩
                · simp only [Rset, Finset.mem_image, Finset.mem_product, Finset.mem_range]
                  constructor
                  · rintro ⟨⟨i, j⟩, ⟨hi, hj⟩, he⟩
                    have he1 : x0 + i = (loc a).1 + qx := (Prod.mk.inj he).1
                    have he2 : j = (loc a).2 + qy := (Prod.mk.inj he).2
                    have ha1 : a.1 = a1 := by
                      have hmem := (hbox_mem_iff a ((loc a).1 + qx, (loc a).2 + qy)).1
                        (Finset.mem_image.2 ⟨(qx, qy), Finset.mem_product.2 ⟨Finset.mem_range.2 hqx, Finset.mem_range.2 hqy⟩, rfl⟩)
                      have hmem2 := (hbox_mem_iff (a1, a.2) (x0 + i, (loc a).2 + qy)).1
                        (Finset.mem_image.2 ⟨(i, qy), Finset.mem_product.2 ⟨Finset.mem_range.2 hi, Finset.mem_range.2 hqy⟩, rfl⟩)
                      rw [he1] at hmem2
                      exact Fin.ext (hmem.1.symm.trans hmem2.1)
                    refine ⟨(0, (loc a).2), ⟨by omega, by omega⟩, Prod.ext ?_ rfl⟩
                    dsimp only [loc, x0]; rw [ha1]; omega
                  · rintro ⟨⟨i, j⟩, ⟨hi, hj⟩, he⟩
                    have he1 : x0 + i = (loc a).1 := (Prod.mk.inj he).1
                    have he2 : j = (loc a).2 := (Prod.mk.inj he).2
                    have ha1 : a.1 = a1 := by
                      have h1 : (loc a).1 / p = a.1.val := ((hbox_mem_iff a (loc a)).1 (hloc_mem a)).1
                      have h2 : (x0 + i) / p = a1.val := by
                        have : (x0 + i) = p * a1.val + (b + i) := by dsimp [x0]; ring
                        rw [this, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (by omega), add_zero]
                      exact Fin.ext (h1.symm.trans (by rw [← he1, h2]))
                    have hy_ok : (loc a).2 + qy < y := by
                      have hlt1 : a.2.val * p + b < y := by dsimp [loc] at he2; omega
                      have yd := Nat.div_add_mod y p
                      rw [Nat.mul_comm p] at yd
                      have hdiv_gt : a.2.val < y / p := by
                        by_contra hle
                        have : (y / p) * p ≤ a.2.val * p := Nat.mul_le_mul_right p (by omega)
                        nlinarith only [this, yd, hym_le, hlt1]
                      have hmul : (a.2.val + 1) * p ≤ (y / p) * p := Nat.mul_le_mul_right p hdiv_gt
                      have hmul' : (a.2.val + 1) * p = a.2.val * p + p := by ring
                      dsimp only [loc]; omega
                    refine ⟨(qx, (loc a).2 + qy), ⟨hqx, hy_ok⟩, Prod.ext ?_ rfl⟩
                    dsimp only [loc, x0]; rw [ha1]
              have hR_hol : holes Rset = (Finset.univ.filter (fun a2 : Fin s => (a2.val + 1) * p ≤ y)).image (fun a2 => (a1, a2)) := by
                ext ⟨b1, b2⟩
                simp only [holes, Rset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                  Finset.mem_product, Finset.mem_range]
                constructor
                · rintro ⟨⟨i, j⟩, ⟨hi, hj⟩, he⟩
                  have he1 : x0 + i = (loc (b1, b2)).1 := (Prod.mk.inj he).1
                  have he2 : j = (loc (b1, b2)).2 := (Prod.mk.inj he).2
                  have hb1 : b1 = a1 := by
                    have h1 : (loc (b1, b2)).1 / p = b1.val := ((hbox_mem_iff (b1, b2) (loc (b1, b2))).1 (hloc_mem (b1, b2))).1
                    have h2 : (x0 + i) / p = a1.val := by
                      have : (x0 + i) = p * a1.val + (b + i) := by dsimp [x0]; ring
                      rw [this, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (by omega), add_zero]
                    exact Fin.ext (h1.symm.trans (by rw [← he1, h2]))
                  refine ⟨b2, ?_, Prod.ext hb1.symm rfl⟩
                  have hlt1 : b2.val * p + b < y := by dsimp [loc] at he2; omega
                  have yd := Nat.div_add_mod y p
                  rw [Nat.mul_comm p] at yd
                  have hdiv_gt : b2.val < y / p := by
                    by_contra hle
                    have : (y / p) * p ≤ b2.val * p := Nat.mul_le_mul_right p (by omega)
                    nlinarith only [this, yd, hym_le, hlt1]
                  have hmul : (b2.val + 1) * p ≤ (y / p) * p := Nat.mul_le_mul_right p hdiv_gt
                  omega
                · rintro ⟨a2, hle, he⟩
                  have hb1 : a1 = b1 := (Prod.mk.inj he).1
                  have hb2 : a2 = b2 := (Prod.mk.inj he).2
                  subst hb1; subst hb2
                  refine ⟨(0, a2.val * p + b), ⟨by omega, ?_⟩, Prod.ext (by simp [loc, x0]) (by simp [loc])⟩
                  nlinarith only [hle, hl, hp_eq]
              rw [hregion_part Rset hR_reg (fun v => cellCirc hx hy v.1 v.2)
                (fun v hv hsol => hcirc_solid v.1 (Finset.mem_range.1 (Finset.mem_product.1 hv).1)
                  v.2 (Finset.mem_range.1 (Finset.mem_product.1 hv).2) hsol)]
              rw [hR_hol, Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).2), Finset.mul_sum]
              apply Finset.sum_congr rfl; intro a2 _
              rw [hbox_sum hx hy (a1, a2), hcirc_hole (a1, a2)]
            have hdiff_H : H (x + 1) y - H x y = hx x y +
                (∑ i ∈ Finset.range l, ∑ j ∈ Finset.range y, cellCirc hx hy (x0 + i) j) := by
              dsimp only [H]
              rw [if_pos (by rw [hx1_zero]; exact Nat.zero_le b), if_neg hx_not]
              change Hvert (x + 1) y - (Hvert x0 y + ∑ i ∈ Finset.range (x - x0), hx (x0 + i) y) = _
              rw [hrect, hsub_l, hx_eq]
              dsimp only [Hvert]
              have hsum_split : (∑ i ∈ Finset.range (x0 + l), hx i 0) =
                  (∑ i ∈ Finset.range x0, hx i 0) + (∑ i ∈ Finset.range l, hx (x0 + i) 0) :=
                Finset.sum_range_add (fun i => hx i 0) x0 l
              have hsum_l : (∑ i ∈ Finset.range l, hx (x0 + i) y) =
                  (∑ i ∈ Finset.range (l - 1), hx (x0 + i) y) + hx x y := by
                have hl1 : l = (l - 1) + 1 := by omega
                conv_lhs => rw [hl1, Finset.sum_range_succ]
                have hx_last' : x0 + (l - 1) = x := by omega
                rw [hx_last']
              rw [hsum_split]
              simp only [Finset.sum_sub_distrib]
              rw [hsum_l]
              ring
            rw [hdiff_H, hsum_rect_mod]
            omega
    have hH_dy : ∀ x ≤ D, ∀ y < D, mesh x y → mesh x (y + 1) →
        H x (y + 1) - H x y = hy x y := by
      intro x hxD y hyD hm1 hm2
      by_cases hxm : x % p ≤ b
      · dsimp only [H]; rw [if_pos hxm, if_pos hxm]
        dsimp only [Hvert]; rw [Finset.sum_range_succ]; ring
      · have hym1 : y % p ≤ b := by
          dsimp only [mesh] at hm1; rcases hm1 with h | h; exact (hxm h).elim; exact h
        have hym2 : (y + 1) % p ≤ b := by
          dsimp only [mesh] at hm2; rcases hm2 with h | h; exact (hxm h).elim; exact h
        have hym_lt : y % p < b := by
          by_contra hge
          have hyb : y % p = b := by omega
          have d := Nat.div_add_mod y p
          have heq : y + 1 = p * (y / p) + (b + 1) := by omega
          rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp [p]; omega)] at hym2
          omega
        let x0 := (x / p) * p + b
        have hx_gt : x0 < x := by have d := Nat.div_add_mod x p; rw [Nat.mul_comm p] at d; dsimp only [x0]; omega
        have hrect := sum_cellCirc_rect hx hy x0 y (x - x0) 1
        simp only [Finset.sum_range_one, Nat.add_zero] at hrect
        have hzero : (∑ i ∈ Finset.range (x - x0), cellCirc hx hy (x0 + i) y) = 0 := by
          apply Finset.sum_eq_zero; intro i hi
          rw [Finset.mem_range] at hi
          exact hcirc_solid (x0 + i) (by omega) y hyD (fun h => by dsimp only [isHoleCell] at h; omega)
        rw [hzero] at hrect
        have hx0_add : x0 + (x - x0) = x := by omega
        rw [hx0_add] at hrect
        dsimp only [H]
        rw [if_neg hxm, if_neg hxm]
        dsimp only [Hvert]
        rw [Finset.sum_range_succ]
        simp only [Finset.sum_sub_distrib] at hrect
        dsimp only [x0] at hrect
        omega
    let f : C := fun x y => ⟨((H x y % 3).toNat), by
      have : 0 ≤ H x y % 3 := Int.emod_nonneg _ (by omega)
      have : H x y % 3 < 3 := Int.emod_lt_of_pos _ (by omega)
      omega⟩
    have hf_val : ∀ x y, ((f x y).val : ℤ) = H x y % 3 := fun x y => by
      dsimp only [f]
      have : 0 ≤ H x y % 3 := Int.emod_nonneg _ (by omega)
      omega
    have hf_dx : ∀ x < D, ∀ y ≤ D, mesh x y → mesh (x + 1) y →
        f x y ≠ f (x + 1) y ∧ dx f x y = hx x y := by
      intro x hxD y hyD hm1 hm2
      have hpm := hx_pm1 x hxD y hyD hm1 hm2
      have hd := hH_dx x hxD y hyD hm1 hm2
      have hmod : (((f x y).val : ℤ) + hx x y) % 3 = ((f (x + 1) y).val : ℤ) := by
        rw [hf_val, hf_val]
        have h1 : (H x y % 3 + hx x y) % 3 = (H x y + hx x y) % 3 := by omega
        have h2 : (H x y + hx x y) % 3 = H (x + 1) y % 3 := by omega
        omega
      dsimp only [dx]; rw [hstep_eq]
      exact step3_of_mod hpm hmod
    have hf_dy : ∀ x ≤ D, ∀ y < D, mesh x y → mesh x (y + 1) →
        f x y ≠ f x (y + 1) ∧ dy f x y = hy x y := by
      intro x hxD y hyD hm1 hm2
      have hpm := hy_pm1 x hxD y hyD hm1 hm2
      have hd := hH_dy x hxD y hyD hm1 hm2
      have hmod : (((f x y).val : ℤ) + hy x y) % 3 = ((f x (y + 1)).val : ℤ) := by
        rw [hf_val, hf_val]; omega
      dsimp only [dy]; rw [hstep_eq]
      exact step3_of_mod hpm hmod
    have hD_mod : D % p = b := by
      dsimp only [D]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have h0_mod : 0 % p = 0 := Nat.zero_mod p
    have hmesh_rim : ∀ i ≤ D, mesh i 0 ∧ mesh i D ∧ mesh 0 i ∧ mesh D i := fun i _ =>
      ⟨Or.inr (by omega), Or.inr (by omega), Or.inl (by omega), Or.inl (by omega)⟩
    have hf00 : f 0 0 = rim 0 0 := by
      ext
      have h0 : H 0 0 = ((rim 0 0).val : ℤ) := by
        dsimp only [H]; rw [if_pos (by omega)]; simp [Hvert]
      have h1 := hf_val 0 0
      rw [h0] at h1
      have hlt := (rim 0 0).isLt
      omega
    have hbot : ∀ i ≤ D, f i 0 = rim i 0 := by
      intro i hi
      induction i with
      | zero => exact hf00
      | succ k ih =>
        have hk := ih (by omega)
        have hstep := hf_dx k (by omega) 0 (Nat.zero_le D) (hmesh_rim k (by omega)).1 (hmesh_rim (k + 1) hi).1
        have hxe : hx k 0 = dx rim k 0 := by simp [hx]
        rw [hxe] at hstep
        have hne_f : rim k 0 ≠ f (k + 1) 0 := by rw [← hk]; exact hstep.1
        have hne_r : rim k 0 ≠ rim (k + 1) 0 := (hrim k (by omega)).1
        have hseq : step3 (rim k 0) (f (k + 1) 0) = step3 (rim k 0) (rim (k + 1) 0) := by
          dsimp only [dx] at hstep; rw [hstep_eq, hk] at hstep; exact hstep.2
        exact fin3_eq_of_step hne_f hne_r hseq
    have hleft : ∀ i ≤ D, f 0 i = rim 0 i := by
      intro i hi
      induction i with
      | zero => exact hf00
      | succ k ih =>
        have hk := ih (by omega)
        have hstep := hf_dy 0 (Nat.zero_le D) k (by omega) (hmesh_rim k (by omega)).2.2.1 (hmesh_rim (k + 1) hi).2.2.1
        have hye : hy 0 k = dy rim 0 k := by simp [hy]
        rw [hye] at hstep
        have hne_f : rim 0 k ≠ f 0 (k + 1) := by rw [← hk]; exact hstep.1
        have hne_r : rim 0 k ≠ rim 0 (k + 1) := (hrim k (by omega)).2.2.1
        have hseq : step3 (rim 0 k) (f 0 (k + 1)) = step3 (rim 0 k) (rim 0 (k + 1)) := by
          dsimp only [dy] at hstep; rw [hstep_eq, hk] at hstep; exact hstep.2
        exact fin3_eq_of_step hne_f hne_r hseq
    have htop : ∀ i ≤ D, f i D = rim i D := by
      intro i hi
      induction i with
      | zero => exact hleft D (le_refl D)
      | succ k ih =>
        have hk := ih (by omega)
        have hstep := hf_dx k (by omega) D (le_refl D) (hmesh_rim k (by omega)).2.1 (hmesh_rim (k + 1) hi).2.1
        have hxe : hx k D = dx rim k D := by simp [hx, Nat.ne_of_gt hD_pos]
        rw [hxe] at hstep
        have hne_f : rim k D ≠ f (k + 1) D := by rw [← hk]; exact hstep.1
        have hne_r : rim k D ≠ rim (k + 1) D := (hrim k (by omega)).2.1
        have hseq : step3 (rim k D) (f (k + 1) D) = step3 (rim k D) (rim (k + 1) D) := by
          dsimp only [dx] at hstep; rw [hstep_eq, hk] at hstep; exact hstep.2
        exact fin3_eq_of_step hne_f hne_r hseq
    have hright : ∀ i ≤ D, f D i = rim D i := by
      intro i hi
      induction i with
      | zero => exact hbot D (le_refl D)
      | succ k ih =>
        have hk := ih (by omega)
        have hstep := hf_dy D (le_refl D) k (by omega) (hmesh_rim k (by omega)).2.2.2 (hmesh_rim (k + 1) hi).2.2.2
        have hye : hy D k = dy rim D k := by simp [hy, Nat.ne_of_gt hD_pos]
        rw [hye] at hstep
        have hne_f : rim D k ≠ f D (k + 1) := by rw [← hk]; exact hstep.1
        have hne_r : rim D k ≠ rim D (k + 1) := (hrim k (by omega)).2.2.2
        have hseq : step3 (rim D k) (f D (k + 1)) = step3 (rim D k) (rim D (k + 1)) := by
          dsimp only [dy] at hstep; rw [hstep_eq, hk] at hstep; exact hstep.2
        exact fin3_eq_of_step hne_f hne_r hseq
    refine ⟨f, fun x hxD y hyD hm => ⟨fun hlt hm2 => (hf_dx x hlt y hyD hm hm2).1,
      fun hlt hm2 => (hf_dy x hxD y hlt hm hm2).1⟩,
      fun i hi => ⟨hbot i hi, htop i hi, hleft i hi, hright i hi⟩, ?_⟩
    intro a
    rw [← hcirc_hole a]
    dsimp only [around]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have h1 : (a.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.1.isLt
    have h2 : (a.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.2.isLt
    have hloc1_mod : (loc a).1 % p = b := by
      dsimp only [loc]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp [p]; omega)]
    have hloc2_mod : (loc a).2 % p = b := by
      dsimp only [loc]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp [p]; omega)]
    have hloc1_l_mod : ((loc a).1 + l) % p = 0 := by
      have : (loc a).1 + l = (a.1.val + 1) * p := by dsimp [loc, p]; ring
      rw [this, Nat.mul_mod_left]
    have hloc2_l_mod : ((loc a).2 + l) % p = 0 := by
      have : (loc a).2 + l = (a.2.val + 1) * p := by dsimp [loc, p]; ring
      rw [this, Nat.mul_mod_left]
    have hbd_x : (loc a).1 + i < D := by dsimp [loc, D, p] at h1 ⊢; nlinarith only [h1, hi, hb]
    have hbd_y : (loc a).2 + i < D := by dsimp [loc, D, p] at h2 ⊢; nlinarith only [h2, hi, hb]
    have hbd_xl : (loc a).1 + l ≤ D := by dsimp [loc, D, p] at h1 ⊢; nlinarith only [h1, hb]
    have hbd_yl : (loc a).2 + l ≤ D := by dsimp [loc, D, p] at h2 ⊢; nlinarith only [h2, hb]
    have e1 := (hf_dx ((loc a).1 + i) hbd_x (loc a).2 (by omega)
      (Or.inr (by omega)) (Or.inr (by omega))).2
    have e2 := (hf_dy ((loc a).1 + l) hbd_xl ((loc a).2 + i) hbd_y
      (Or.inl (by omega)) (Or.inl (by omega))).2
    have e3 := (hf_dx ((loc a).1 + i) hbd_x ((loc a).2 + l) hbd_yl
      (Or.inr (by omega)) (Or.inr (by omega))).2
    have e4 := (hf_dy (loc a).1 (by omega) ((loc a).2 + i) hbd_y
      (Or.inl (by omega)) (Or.inl (by omega))).2
    rw [e1, e2, e3, e4]

end S2130

namespace S2184

def extBit (σ : ℤ) : Bool := decide (σ = -1)

lemma rim_add_const (b : Bool) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    (if b = true then σ else 0) + (if σ = -1 then (1 : ℤ) else 0) =
      if b = extBit σ then 0 else 1 := by
  rcases hσ with rfl | rfl <;> cases b <;> simp [extBit]

lemma bool_diff_triangle (a b c : Bool) :
    (if a = c then (0 : ℤ) else 1) ≤
      (if a = b then (0 : ℤ) else 1) + (if b = c then (0 : ℤ) else 1) := by
  cases a <;> cases b <;> cases c <;> norm_num

lemma trans_le_sum_Ico (f : ℕ → Bool) {a b : ℕ} (hab : a ≤ b) :
    (if f a = f b then (0 : ℤ) else 1) ≤
      ∑ i ∈ Finset.Ico a b, if f i = f (i + 1) then (0 : ℤ) else 1 := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hle ih =>
    rw [Finset.sum_Ico_succ_top hle]
    exact (bool_diff_triangle (f a) (f m) (f (m + 1))).trans (Int.add_le_add_right ih _)

def lineCost (M : ℕ) (eL eR : Bool) (f : ℕ → Bool) : ℤ :=
  (if eL = f 0 then (0 : ℤ) else 1) +
  (∑ i ∈ Finset.range (M - 1), if f i = f (i + 1) then (0 : ℤ) else 1) +
  (if f (M - 1) = eR then (0 : ℤ) else 1)

lemma sum_Ico_partition (g : ℕ → ℤ) (N k d : ℕ) (hN : 0 < N) (hk : 0 < k) (hd : d < k) :
    (∑ i ∈ Finset.Ico 0 d, g i) +
    (∑ q ∈ Finset.range (N - 1), ∑ i ∈ Finset.Ico (k * q + d) (k * (q + 1) + d), g i) +
    (∑ i ∈ Finset.Ico (k * (N - 1) + d) (k * N - 1), g i) =
      ∑ i ∈ Finset.range (k * N - 1), g i := by
  have hmid : ∀ m : ℕ,
      (∑ i ∈ Finset.Ico 0 d, g i) +
      (∑ q ∈ Finset.range m, ∑ i ∈ Finset.Ico (k * q + d) (k * (q + 1) + d), g i) =
        ∑ i ∈ Finset.Ico 0 (k * m + d), g i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      exact Finset.sum_Ico_consecutive g (Nat.zero_le _) (by nlinarith)
  rw [hmid (N - 1)]
  have hle : k * (N - 1) + d ≤ k * N - 1 := by
    have h1 : k * N = k * (N - 1) + k := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, mul_add, mul_one]
    omega
  rw [Finset.sum_Ico_consecutive g (Nat.zero_le _) hle, Nat.Ico_zero_eq_range]

lemma lineCost_subsample (N k d : ℕ) (hN : 0 < N) (hk : 0 < k) (hd : d < k)
    (eL eR : Bool) (f : ℕ → Bool) :
    lineCost N eL eR (fun q => f (k * q + d)) ≤ lineCost (k * N) eL eR f := by
  unfold lineCost
  have hL : (if eL = f (k * 0 + d) then (0 : ℤ) else 1) ≤
      (if eL = f 0 then (0 : ℤ) else 1) +
        ∑ i ∈ Finset.Ico 0 d, if f i = f (i + 1) then (0 : ℤ) else 1 := by
    have ht := bool_diff_triangle eL (f 0) (f d)
    have hs := trans_le_sum_Ico f (Nat.zero_le d)
    simpa using ht.trans (Int.add_le_add_left hs _)
  have hM : (∑ q ∈ Finset.range (N - 1),
        if f (k * q + d) = f (k * (q + 1) + d) then (0 : ℤ) else 1) ≤
      ∑ q ∈ Finset.range (N - 1),
        ∑ i ∈ Finset.Ico (k * q + d) (k * (q + 1) + d), if f i = f (i + 1) then (0 : ℤ) else 1 := by
    refine Finset.sum_le_sum fun q _ => ?_
    exact trans_le_sum_Ico f (by nlinarith)
  have hR : (if f (k * (N - 1) + d) = eR then (0 : ℤ) else 1) ≤
      (∑ i ∈ Finset.Ico (k * (N - 1) + d) (k * N - 1), if f i = f (i + 1) then (0 : ℤ) else 1) +
        (if f (k * N - 1) = eR then (0 : ℤ) else 1) := by
    have hle : k * (N - 1) + d ≤ k * N - 1 := by
      have h1 : k * N = k * (N - 1) + k := by
        conv_lhs => rw [show N = (N - 1) + 1 by omega, mul_add, mul_one]
      omega
    have ht := bool_diff_triangle (f (k * (N - 1) + d)) (f (k * N - 1)) eR
    have hs := trans_le_sum_Ico f hle
    exact ht.trans (Int.add_le_add_right hs _)
  have hpart := sum_Ico_partition (fun i => if f i = f (i + 1) then (0 : ℤ) else 1) N k d hN hk hd
  linarith

lemma sum_range_mul (k N : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range (k * N), f i = ∑ q ∈ Finset.range N, ∑ r ∈ Finset.range k, f (k * q + r) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [mul_add, mul_one, Finset.sum_range_add, Finset.sum_range_succ, ih]

lemma sum_range_mul_div (k N : ℕ) (hk : 0 < k) (g : ℕ → ℤ) :
    ∑ i ∈ Finset.range (k * N), g (i / k) = (k : ℤ) * ∑ q ∈ Finset.range N, g q := by
  rw [sum_range_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hterm : ∀ r ∈ Finset.range k, g ((k * q + r) / k) = g q := by
    intro r hr
    have hrk : r < k := Finset.mem_range.mp hr
    congr 1
    rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hrk, add_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma sum_range_if_succ_lt (M : ℕ) (f : ℕ → ℤ) :
    ∑ x ∈ Finset.range M, (if x + 1 < M then f x else 0) = ∑ x ∈ Finset.range (M - 1), f x := by
  cases M with
  | zero => simp
  | succ M =>
    rw [Nat.add_sub_cancel, Finset.sum_range_succ]
    simp only [lt_self_iff_false, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hlt : x + 1 < M + 1 := Nat.add_lt_add_right (Finset.mem_range.mp hx) 1
    simp [hlt]

def crossedStd (U : Finset (ℕ × ℕ)) (v w : ℕ × ℕ) : ℤ :=
  if decide (v ∈ U) = decide (w ∈ U) then 0 else 1

lemma crossedStd_eq (U : Finset (ℕ × ℕ)) (v w : ℕ × ℕ) :
    (if (v ∈ U ↔ w ∈ U) then (0 : ℤ) else 1) = crossedStd U v w := by
  unfold crossedStd
  by_cases hv : v ∈ U <;> by_cases hw : w ∈ U <;> simp [hv, hw]

def chargeStd (N k : ℕ) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) : ℤ :=
  let D := k * N
  let cells := (Finset.range D) ×ˢ (Finset.range D)
  (∑ v ∈ cells,
    ((if v.1 + 1 < D then crossedStd U v (v.1 + 1, v.2) else 0) +
     (if v.2 + 1 < D then crossedStd U v (v.1, v.2 + 1) else 0))) +
  ∑ i ∈ Finset.range D,
    ((if (i, 0) ∈ U then sign 0 (i / k) else 0) +
     (if (D - 1, i) ∈ U then sign 1 (i / k) else 0) +
     (if (i, D - 1) ∈ U then sign 2 (i / k) else 0) +
     (if (0, i) ∈ U then sign 3 (i / k) else 0))

lemma chargeStd_add_const (N k : ℕ) (hN : 0 < N) (hk : 0 < k) (sign : Fin 4 → ℕ → ℤ)
    (hsign : ∀ dir i, i < N → sign dir i = 1 ∨ sign dir i = -1) (U : Finset (ℕ × ℕ)) :
    let D := k * N
    let C0 : ℤ := ∑ dir : Fin 4, ∑ q ∈ Finset.range N, if sign dir q = -1 then (1 : ℤ) else 0
    chargeStd N k sign U + (k : ℤ) * C0 =
      (∑ y ∈ Finset.range D, lineCost D (extBit (sign 3 (y / k))) (extBit (sign 1 (y / k)))
        (fun x => decide ((x, y) ∈ U))) +
      (∑ x ∈ Finset.range D, lineCost D (extBit (sign 0 (x / k))) (extBit (sign 2 (x / k)))
        (fun y => decide ((x, y) ∈ U))) := by
  intro D C0
  have hC0 : (k : ℤ) * C0 =
      (∑ y ∈ Finset.range D, if sign 3 (y / k) = -1 then (1 : ℤ) else 0) +
      (∑ y ∈ Finset.range D, if sign 1 (y / k) = -1 then (1 : ℤ) else 0) +
      (∑ x ∈ Finset.range D, if sign 0 (x / k) = -1 then (1 : ℤ) else 0) +
      (∑ x ∈ Finset.range D, if sign 2 (x / k) = -1 then (1 : ℤ) else 0) := by
    have h4 : C0 =
        (∑ q ∈ Finset.range N, if sign 3 q = -1 then (1 : ℤ) else 0) +
        (∑ q ∈ Finset.range N, if sign 1 q = -1 then (1 : ℤ) else 0) +
        (∑ q ∈ Finset.range N, if sign 0 q = -1 then (1 : ℤ) else 0) +
        (∑ q ∈ Finset.range N, if sign 2 q = -1 then (1 : ℤ) else 0) := by
      simp only [C0, Fin.sum_univ_four]
      ring
    dsimp only [D]
    rw [h4, mul_add, mul_add, mul_add]
    simp_rw [← sum_range_mul_div k N hk]
  have hcells :
      (∑ v ∈ (Finset.range D) ×ˢ (Finset.range D),
        ((if v.1 + 1 < D then crossedStd U v (v.1 + 1, v.2) else 0) +
         (if v.2 + 1 < D then crossedStd U v (v.1, v.2 + 1) else 0))) =
      (∑ y ∈ Finset.range D, ∑ x ∈ Finset.range (D - 1),
        if decide ((x, y) ∈ U) = decide ((x + 1, y) ∈ U) then (0 : ℤ) else 1) +
      (∑ x ∈ Finset.range D, ∑ y ∈ Finset.range (D - 1),
        if decide ((x, y) ∈ U) = decide ((x, y + 1) ∈ U) then (0 : ℤ) else 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_product, Finset.sum_product]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [sum_range_if_succ_lt]
      rfl
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [sum_range_if_succ_lt]
      rfl
  have hrim :
      (∑ i ∈ Finset.range D,
        ((if (i, 0) ∈ U then sign 0 (i / k) else 0) +
         (if (D - 1, i) ∈ U then sign 1 (i / k) else 0) +
         (if (i, D - 1) ∈ U then sign 2 (i / k) else 0) +
         (if (0, i) ∈ U then sign 3 (i / k) else 0))) =
      (∑ x ∈ Finset.range D, if (x, 0) ∈ U then sign 0 (x / k) else 0) +
      (∑ y ∈ Finset.range D, if (D - 1, y) ∈ U then sign 1 (y / k) else 0) +
      (∑ x ∈ Finset.range D, if (x, D - 1) ∈ U then sign 2 (x / k) else 0) +
      (∑ y ∈ Finset.range D, if (0, y) ∈ U then sign 3 (y / k) else 0) := by
    simp only [Finset.sum_add_distrib]
  have hdivlt : ∀ i ∈ Finset.range D, i / k < N := by
    intro i hi
    exact Nat.div_lt_of_lt_mul (by simpa [D] using Finset.mem_range.mp hi)
  have hpair : ∀ (dir : Fin 4) (P : ℕ → Prop) [DecidablePred P],
      (∑ i ∈ Finset.range D, if P i then sign dir (i / k) else 0) +
      (∑ i ∈ Finset.range D, if sign dir (i / k) = -1 then (1 : ℤ) else 0) =
      ∑ i ∈ Finset.range D, if decide (P i) = extBit (sign dir (i / k)) then (0 : ℤ) else 1 := by
    intro dir P _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h := rim_add_const (decide (P i)) (sign dir (i / k)) (hsign dir (i / k) (hdivlt i hi))
    simpa [decide_eq_true_eq] using h
  have hpair_symm : ∀ (dir : Fin 4) (P : ℕ → Prop) [DecidablePred P],
      (∑ i ∈ Finset.range D, if P i then sign dir (i / k) else 0) +
      (∑ i ∈ Finset.range D, if sign dir (i / k) = -1 then (1 : ℤ) else 0) =
      ∑ i ∈ Finset.range D, if extBit (sign dir (i / k)) = decide (P i) then (0 : ℤ) else 1 := by
    intro dir P _
    rw [hpair dir P]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : decide (P i) = extBit (sign dir (i / k))
    · simp [h]
    · have h' : extBit (sign dir (i / k)) ≠ decide (P i) := Ne.symm h
      simp [h, h']
  have h0 := hpair_symm 0 (fun x => (x, 0) ∈ U)
  have h1 := hpair 1 (fun y => (D - 1, y) ∈ U)
  have h2 := hpair 2 (fun x => (x, D - 1) ∈ U)
  have h3 := hpair_symm 3 (fun y => (0, y) ∈ U)
  have hrhs1 :
      (∑ y ∈ Finset.range D, lineCost D (extBit (sign 3 (y / k))) (extBit (sign 1 (y / k)))
        (fun x => decide ((x, y) ∈ U))) =
      (∑ y ∈ Finset.range D, if extBit (sign 3 (y / k)) = decide ((0, y) ∈ U) then (0 : ℤ) else 1) +
      (∑ y ∈ Finset.range D, ∑ x ∈ Finset.range (D - 1),
        if decide ((x, y) ∈ U) = decide ((x + 1, y) ∈ U) then (0 : ℤ) else 1) +
      (∑ y ∈ Finset.range D, if decide ((D - 1, y) ∈ U) = extBit (sign 1 (y / k)) then (0 : ℤ) else 1) := by
    simp only [lineCost, Finset.sum_add_distrib]
  have hrhs2 :
      (∑ x ∈ Finset.range D, lineCost D (extBit (sign 0 (x / k))) (extBit (sign 2 (x / k)))
        (fun y => decide ((x, y) ∈ U))) =
      (∑ x ∈ Finset.range D, if extBit (sign 0 (x / k)) = decide ((x, 0) ∈ U) then (0 : ℤ) else 1) +
      (∑ x ∈ Finset.range D, ∑ y ∈ Finset.range (D - 1),
        if decide ((x, y) ∈ U) = decide ((x, y + 1) ∈ U) then (0 : ℤ) else 1) +
      (∑ x ∈ Finset.range D, if decide ((x, D - 1) ∈ U) = extBit (sign 2 (x / k)) then (0 : ℤ) else 1) := by
    simp only [lineCost, Finset.sum_add_distrib]
  have hch : chargeStd N k sign U =
      (∑ v ∈ (Finset.range D) ×ˢ (Finset.range D),
        ((if v.1 + 1 < D then crossedStd U v (v.1 + 1, v.2) else 0) +
         (if v.2 + 1 < D then crossedStd U v (v.1, v.2 + 1) else 0))) +
      (∑ i ∈ Finset.range D,
        ((if (i, 0) ∈ U then sign 0 (i / k) else 0) +
         (if (D - 1, i) ∈ U then sign 1 (i / k) else 0) +
         (if (i, D - 1) ∈ U then sign 2 (i / k) else 0) +
         (if (0, i) ∈ U then sign 3 (i / k) else 0))) := rfl
  linarith

lemma chargeStd_lift (N k : ℕ) (hN : 0 < N) (hk : 0 < k) (sign : Fin 4 → ℕ → ℤ)
    (U0 : Finset (ℕ × ℕ)) (hU0 : U0 ⊆ (Finset.range N) ×ˢ (Finset.range N)) :
    let U := ((Finset.range (k * N)) ×ˢ (Finset.range (k * N))).filter (fun v => (v.1 / k, v.2 / k) ∈ U0)
    chargeStd N k sign U = (k : ℤ) * chargeStd N 1 sign U0 := by
  intro U
  have hmemU : ∀ x y, x < k * N → y < k * N → ((x, y) ∈ U ↔ (x / k, y / k) ∈ U0) := by
    intro x y hx hy
    simp [U, hx, hy]
  have hD1 : (k * N - 1) / k = N - 1 := by
    have h1 : k * N - 1 = k * (N - 1) + (k - 1) := by
      have h2 : k * N = k * (N - 1) + k := by
        conv_lhs => rw [show N = (N - 1) + 1 by omega, mul_add, mul_one]
      omega
    rw [h1, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega), add_zero]
  have hhoriz :
      (∑ v ∈ (Finset.range (k * N)) ×ˢ (Finset.range (k * N)),
        if v.1 + 1 < k * N then crossedStd U v (v.1 + 1, v.2) else 0) =
      (k : ℤ) * (∑ v ∈ (Finset.range N) ×ˢ (Finset.range N),
        if v.1 + 1 < N then crossedStd U0 v (v.1 + 1, v.2) else 0) := by
    rw [Finset.sum_product, Finset.sum_product, Finset.mul_sum]
    rw [sum_range_mul k N]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqN : q < N := Finset.mem_range.mp hq
    rw [Finset.mul_sum]
    have hinner : ∀ dx ∈ Finset.range k,
        (∑ y ∈ Finset.range (k * N),
          if k * q + dx + 1 < k * N then crossedStd U (k * q + dx, y) (k * q + dx + 1, y) else 0) =
        if dx = k - 1 then
          (k : ℤ) * ∑ r ∈ Finset.range N, if q + 1 < N then crossedStd U0 (q, r) (q + 1, r) else 0
        else 0 := by
      intro dx hdx
      have hdxk : dx < k := Finset.mem_range.mp hdx
      by_cases hlast : dx = k - 1
      · rw [if_pos hlast]
        rw [sum_range_mul k N, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrN : r < N := Finset.mem_range.mp hr
        have hstep : ∀ dy ∈ Finset.range k,
            (if k * q + dx + 1 < k * N then
              crossedStd U (k * q + dx, k * r + dy) (k * q + dx + 1, k * r + dy) else 0) =
            (if q + 1 < N then crossedStd U0 (q, r) (q + 1, r) else 0) := by
          intro dy hdy
          have hdyk : dy < k := Finset.mem_range.mp hdy
          have hadd : k * q + dx + 1 = k * (q + 1) := by
            have hk1 : k - 1 + 1 = k := by omega
            rw [hlast, add_assoc, hk1, mul_add, mul_one]
          have hlt_iff : k * q + dx + 1 < k * N ↔ q + 1 < N := by
            rw [hadd]
            exact mul_lt_mul_iff_right₀ hk
          by_cases hq1 : q + 1 < N
          · have hlt1 : k * q + dx + 1 < k * N := hlt_iff.mpr hq1
            rw [if_pos hlt1, if_pos hq1]
            unfold crossedStd
            have hm1 : (k * q + dx, k * r + dy) ∈ U ↔ (q, r) ∈ U0 := by
              rw [hmemU _ _ (by nlinarith) (by nlinarith),
                  Nat.mul_add_div hk, Nat.div_eq_of_lt hdxk, add_zero,
                  Nat.mul_add_div hk, Nat.div_eq_of_lt hdyk, add_zero]
            have hm2 : (k * q + dx + 1, k * r + dy) ∈ U ↔ (q + 1, r) ∈ U0 := by
              rw [hmemU _ _ hlt1 (by nlinarith), hadd, Nat.mul_div_right _ hk,
                  Nat.mul_add_div hk, Nat.div_eq_of_lt hdyk, add_zero]
            by_cases h1 : (q, r) ∈ U0 <;> by_cases h2 : (q + 1, r) ∈ U0 <;>
              simp [hm1, hm2, h1, h2]
          · rw [if_neg (mt hlt_iff.mp hq1), if_neg hq1]
        rw [Finset.sum_congr rfl hstep, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      · rw [if_neg hlast]
        refine Finset.sum_eq_zero fun y hy => ?_
        have hyD : y < k * N := Finset.mem_range.mp hy
        have hlt1 : k * q + dx + 1 < k * N := by
          have h1 : k * (q + 1) ≤ k * N := Nat.mul_le_mul_left k hqN
          have h2 : k * (q + 1) = k * q + k := by rw [mul_add, mul_one]
          omega
        rw [if_pos hlt1]
        unfold crossedStd
        have hm1 : (k * q + dx, y) ∈ U ↔ (q, y / k) ∈ U0 := by
          rw [hmemU _ _ (by nlinarith) hyD, Nat.mul_add_div hk, Nat.div_eq_of_lt hdxk, add_zero]
        have hm2 : (k * q + dx + 1, y) ∈ U ↔ (q, y / k) ∈ U0 := by
          have hdx1 : dx + 1 < k := by omega
          rw [hmemU _ _ hlt1 hyD, show k * q + dx + 1 = k * q + (dx + 1) by omega,
              Nat.mul_add_div hk, Nat.div_eq_of_lt hdx1, add_zero]
        by_cases h1 : (q, y / k) ∈ U0 <;> simp [hm1, hm2, h1]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega)),
        Finset.mul_sum]
  have hvert :
      (∑ v ∈ (Finset.range (k * N)) ×ˢ (Finset.range (k * N)),
        if v.2 + 1 < k * N then crossedStd U v (v.1, v.2 + 1) else 0) =
      (k : ℤ) * (∑ v ∈ (Finset.range N) ×ˢ (Finset.range N),
        if v.2 + 1 < N then crossedStd U0 v (v.1, v.2 + 1) else 0) := by
    rw [Finset.sum_product, Finset.sum_product, Finset.sum_comm,
        show (∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N,
            if y + 1 < N then crossedStd U0 (x, y) (x, y + 1) else 0) =
          (∑ y ∈ Finset.range N, ∑ x ∈ Finset.range N,
            if y + 1 < N then crossedStd U0 (x, y) (x, y + 1) else 0) from Finset.sum_comm,
        Finset.mul_sum, sum_range_mul k N]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrN : r < N := Finset.mem_range.mp hr
    rw [Finset.mul_sum]
    have hinner : ∀ dy ∈ Finset.range k,
        (∑ x ∈ Finset.range (k * N),
          if k * r + dy + 1 < k * N then crossedStd U (x, k * r + dy) (x, k * r + dy + 1) else 0) =
        if dy = k - 1 then
          (k : ℤ) * ∑ q ∈ Finset.range N, if r + 1 < N then crossedStd U0 (q, r) (q, r + 1) else 0
        else 0 := by
      intro dy hdy
      have hdyk : dy < k := Finset.mem_range.mp hdy
      by_cases hlast : dy = k - 1
      · rw [if_pos hlast]
        rw [sum_range_mul k N, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqN : q < N := Finset.mem_range.mp hq
        have hstep : ∀ dx ∈ Finset.range k,
            (if k * r + dy + 1 < k * N then
              crossedStd U (k * q + dx, k * r + dy) (k * q + dx, k * r + dy + 1) else 0) =
            (if r + 1 < N then crossedStd U0 (q, r) (q, r + 1) else 0) := by
          intro dx hdx
          have hdxk : dx < k := Finset.mem_range.mp hdx
          have hadd : k * r + dy + 1 = k * (r + 1) := by
            have hk1 : k - 1 + 1 = k := by omega
            rw [hlast, add_assoc, hk1, mul_add, mul_one]
          have hlt_iff : k * r + dy + 1 < k * N ↔ r + 1 < N := by
            rw [hadd]
            exact mul_lt_mul_iff_right₀ hk
          by_cases hr1 : r + 1 < N
          · have hlt1 : k * r + dy + 1 < k * N := hlt_iff.mpr hr1
            rw [if_pos hlt1, if_pos hr1]
            unfold crossedStd
            have hm1 : (k * q + dx, k * r + dy) ∈ U ↔ (q, r) ∈ U0 := by
              rw [hmemU _ _ (by nlinarith) (by nlinarith),
                  Nat.mul_add_div hk, Nat.div_eq_of_lt hdxk, add_zero,
                  Nat.mul_add_div hk, Nat.div_eq_of_lt hdyk, add_zero]
            have hm2 : (k * q + dx, k * r + dy + 1) ∈ U ↔ (q, r + 1) ∈ U0 := by
              rw [hmemU _ _ (by nlinarith) hlt1, hadd, Nat.mul_div_right _ hk,
                  Nat.mul_add_div hk, Nat.div_eq_of_lt hdxk, add_zero]
            by_cases h1 : (q, r) ∈ U0 <;> by_cases h2 : (q, r + 1) ∈ U0 <;>
              simp [hm1, hm2, h1, h2]
          · rw [if_neg (mt hlt_iff.mp hr1), if_neg hr1]
        rw [Finset.sum_congr rfl hstep, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      · rw [if_neg hlast]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxD : x < k * N := Finset.mem_range.mp hx
        have hlt1 : k * r + dy + 1 < k * N := by
          have h1 : k * (r + 1) ≤ k * N := Nat.mul_le_mul_left k hrN
          have h2 : k * (r + 1) = k * r + k := by rw [mul_add, mul_one]
          omega
        rw [if_pos hlt1]
        unfold crossedStd
        have hm1 : (x, k * r + dy) ∈ U ↔ (x / k, r) ∈ U0 := by
          rw [hmemU _ _ hxD (by nlinarith), Nat.mul_add_div hk, Nat.div_eq_of_lt hdyk, add_zero]
        have hm2 : (x, k * r + dy + 1) ∈ U ↔ (x / k, r) ∈ U0 := by
          have hdy1 : dy + 1 < k := by omega
          rw [hmemU _ _ hxD hlt1, show k * r + dy + 1 = k * r + (dy + 1) by omega,
              Nat.mul_add_div hk, Nat.div_eq_of_lt hdy1, add_zero]
        by_cases h1 : (x / k, r) ∈ U0 <;> simp [hm1, hm2, h1]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega)),
        Finset.mul_sum]
  have hrim :
      (∑ i ∈ Finset.range (k * N),
        ((if (i, 0) ∈ U then sign 0 (i / k) else 0) +
         (if (k * N - 1, i) ∈ U then sign 1 (i / k) else 0) +
         (if (i, k * N - 1) ∈ U then sign 2 (i / k) else 0) +
         (if (0, i) ∈ U then sign 3 (i / k) else 0))) =
      (k : ℤ) * (∑ i ∈ Finset.range N,
        ((if (i, 0) ∈ U0 then sign 0 (i / 1) else 0) +
         (if (N - 1, i) ∈ U0 then sign 1 (i / 1) else 0) +
         (if (i, N - 1) ∈ U0 then sign 2 (i / 1) else 0) +
         (if (0, i) ∈ U0 then sign 3 (i / 1) else 0))) := by
    have heq : ∀ i ∈ Finset.range (k * N),
        ((if (i, 0) ∈ U then sign 0 (i / k) else 0) +
         (if (k * N - 1, i) ∈ U then sign 1 (i / k) else 0) +
         (if (i, k * N - 1) ∈ U then sign 2 (i / k) else 0) +
         (if (0, i) ∈ U then sign 3 (i / k) else 0)) =
        ((if (i / k, 0) ∈ U0 then sign 0 (i / k) else 0) +
         (if (N - 1, i / k) ∈ U0 then sign 1 (i / k) else 0) +
         (if (i / k, N - 1) ∈ U0 then sign 2 (i / k) else 0) +
         (if (0, i / k) ∈ U0 then sign 3 (i / k) else 0)) := by
      intro i hi
      have hiD : i < k * N := Finset.mem_range.mp hi
      have h0D : 0 < k * N := by nlinarith
      have hDm1 : k * N - 1 < k * N := by omega
      have m0 : (i, 0) ∈ U ↔ (i / k, 0) ∈ U0 := by
        rw [hmemU i 0 hiD h0D, Nat.zero_div]
      have m1 : (k * N - 1, i) ∈ U ↔ (N - 1, i / k) ∈ U0 := by
        rw [hmemU (k * N - 1) i hDm1 hiD, hD1]
      have m2 : (i, k * N - 1) ∈ U ↔ (i / k, N - 1) ∈ U0 := by
        rw [hmemU i (k * N - 1) hiD hDm1, hD1]
      have m3 : (0, i) ∈ U ↔ (0, i / k) ∈ U0 := by
        rw [hmemU 0 i h0D hiD, Nat.zero_div]
      simp only [m0, m1, m2, m3]
    rw [Finset.sum_congr rfl heq]
    have hmul := sum_range_mul_div k N hk (fun q =>
      (if (q, 0) ∈ U0 then sign 0 q else 0) +
      (if (N - 1, q) ∈ U0 then sign 1 q else 0) +
      (if (q, N - 1) ∈ U0 then sign 2 q else 0) +
      (if (0, q) ∈ U0 then sign 3 q else 0))
    simpa [Nat.div_one] using hmul
  unfold chargeStd
  dsimp only
  rw [one_mul, Finset.sum_add_distrib, hhoriz, hvert, hrim]
  conv_rhs => rw [Finset.sum_add_distrib]
  ring

lemma block_coord_unique {s b l : ℕ} (hb : 0 < b) (_hl : 2 ≤ l)
    {a1 a2 : Fin s} {x1 x2 : ℕ} (hx1 : x1 < l) (hx2 : x2 < l)
    (heq : a1.val * (b + l) + b + x1 = a2.val * (b + l) + b + x2) :
    a1 = a2 := by
  apply Fin.ext
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : (a1.val + 1) * (b + l) ≤ a2.val * (b + l) := Nat.mul_le_mul_right _ hlt
    nlinarith
  · have h1 : (a2.val + 1) * (b + l) ≤ a1.val * (b + l) := Nat.mul_le_mul_right _ hgt
    nlinarith

lemma main_proof (s b l : ℕ) (hs : 2 ≤ s) (hb : 0 < b) (hl : 2 ≤ l)
    (sign : Fin 4 → ℕ → ℤ)
    (hsign : ∀ dir i, i < s * (b + l) + b → sign dir i = 1 ∨ sign dir i = -1) :
    let p := b + l
    let F := Fin s × Fin s
    let N := s * p + b
    ∃ A : Finset F → ℤ, ∀ k : ℕ, 0 < k →
      let D := k * N
      let side := k * l
      let loc := fun a : F => (k * (a.1.val * p + b), k * (a.2.val * p + b))
      let cells := (Finset.range D) ×ˢ (Finset.range D)
      let region := fun (U : Finset (ℕ × ℕ)) => U ⊆ cells ∧ ∀ a : F,
        ∀ x < side, ∀ y < side, ((loc a).1 + x, (loc a).2 + y) ∈ U ↔ loc a ∈ U
      let holes := fun U : Finset (ℕ × ℕ) => Finset.univ.filter (fun a : F => loc a ∈ U)
      ∀ S : Finset F, ∃ U, region U ∧ holes U = S ∧ chargeStd N k sign U = (k : ℤ) * A S ∧
        ∀ V, region V → holes V = S → (k : ℤ) * A S ≤ chargeStd N k sign V := by
  intro p F N
  have hN : 0 < N := by dsimp only [N]; omega
  let cells1 := (Finset.range N) ×ˢ (Finset.range N)
  let loc1 : F → ℕ × ℕ := fun a => (a.1.val * p + b, a.2.val * p + b)
  let reg1 : Finset (ℕ × ℕ) → Prop := fun U => U ⊆ cells1 ∧ ∀ a : F,
    ∀ x < l, ∀ y < l, ((loc1 a).1 + x, (loc1 a).2 + y) ∈ U ↔ loc1 a ∈ U
  let holes1 : Finset (ℕ × ℕ) → Finset F := fun U => Finset.univ.filter (fun a : F => loc1 a ∈ U)
  have hloc1_lt : ∀ (a : F) (x y : ℕ), x < l → y < l →
      (loc1 a).1 + x < N ∧ (loc1 a).2 + y < N := by
    intro a x y hx hy
    have h1 : (a.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.1.isLt
    have h2 : (a.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.2.isLt
    dsimp only [loc1, N, p] at *
    constructor <;> nlinarith
  have hex_coarse : ∀ S : Finset F, ∃ U0 : Finset (ℕ × ℕ),
      reg1 U0 ∧ holes1 U0 = S ∧
        ∀ V0 : Finset (ℕ × ℕ), reg1 V0 → holes1 V0 = S →
          chargeStd N 1 sign U0 ≤ chargeStd N 1 sign V0 := by
    intro S
    let cand : Finset (Finset (ℕ × ℕ)) :=
      cells1.powerset.filter (fun U => reg1 U ∧ holes1 U = S)
    have hne : cand.Nonempty := by
      let U_S : Finset (ℕ × ℕ) :=
        cells1.filter (fun v => ∃ a ∈ S,
          (loc1 a).1 ≤ v.1 ∧ v.1 < (loc1 a).1 + l ∧
          (loc1 a).2 ≤ v.2 ∧ v.2 < (loc1 a).2 + l)
      have hmem_sq : ∀ (a : F) (x y : ℕ), x < l → y < l →
          (((loc1 a).1 + x, (loc1 a).2 + y) ∈ U_S ↔ a ∈ S) := by
        intro a x y hx hy
        have hlt := hloc1_lt a x y hx hy
        simp only [U_S, Finset.mem_filter, cells1, Finset.mem_product, Finset.mem_range,
                   hlt.1, hlt.2, and_self, true_and]
        constructor
        · rintro ⟨a', ha', h1, h2, h3, h4⟩
          have hx' : (loc1 a).1 + x - (loc1 a').1 < l := by omega
          have hy' : (loc1 a).2 + y - (loc1 a').2 < l := by omega
          have heq1 : a.1.val * (b + l) + b + x =
              a'.1.val * (b + l) + b + ((loc1 a).1 + x - (loc1 a').1) := by
            dsimp only [loc1, p] at h1 h2 ⊢; omega
          have heq2 : a.2.val * (b + l) + b + y =
              a'.2.val * (b + l) + b + ((loc1 a).2 + y - (loc1 a').2) := by
            dsimp only [loc1, p] at h3 h4 ⊢; omega
          have h1' := block_coord_unique hb hl hx hx' heq1
          have h2' := block_coord_unique hb hl hy hy' heq2
          have haeq : a = a' := Prod.ext h1' h2'
          rwa [haeq]
        · intro ha
          exact ⟨a, ha, by omega, by omega, by omega, by omega⟩
      refine ⟨U_S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_, ?_⟩⟩
      · refine ⟨Finset.filter_subset _ _, fun a x hx y hy => ?_⟩
        have h0 := hmem_sq a 0 0 (by omega) (by omega)
        have hxy := hmem_sq a x y hx hy
        simp only [add_zero] at h0
        exact hxy.trans h0.symm
      · ext a
        simp only [holes1, Finset.mem_filter, Finset.mem_univ, true_and]
        have h0 := hmem_sq a 0 0 (by omega) (by omega)
        simpa only [add_zero] using h0
    obtain ⟨U0, hU0mem, hU0min⟩ := Finset.exists_min_image cand (chargeStd N 1 sign) hne
    have hU0 := (Finset.mem_filter.mp hU0mem).2
    refine ⟨U0, hU0.1, hU0.2, fun V0 hregV0 hholV0 => ?_⟩
    exact hU0min V0 (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hregV0.1, hregV0, hholV0⟩)
  let A : Finset F → ℤ := fun S => chargeStd N 1 sign (Classical.choose (hex_coarse S))
  refine ⟨A, fun k hk => ?_⟩
  intro D side loc cells region holes S
  let U0 := Classical.choose (hex_coarse S)
  have hU0 := Classical.choose_spec (hex_coarse S)
  have hAS : A S = chargeStd N 1 sign U0 := rfl
  let U := cells.filter (fun v => (v.1 / k, v.2 / k) ∈ U0)
  have hU_reg : region U := by
    refine ⟨Finset.filter_subset _ _, fun a x hx y hy => ?_⟩
    have hlt_xy : (loc a).1 + x < D ∧ (loc a).2 + y < D := by
      have h1 : (a.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.1.isLt
      have h2 : (a.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.2.isLt
      dsimp only [loc, D, N, p, side] at *
      constructor <;> nlinarith
    have hlt_0 : (loc a).1 < D ∧ (loc a).2 < D := by
      have h1 : (a.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.1.isLt
      have h2 : (a.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.2.isLt
      dsimp only [loc, D, N, p] at *
      constructor <;> nlinarith
    simp only [U, Finset.mem_filter, cells, Finset.mem_product, Finset.mem_range,
               hlt_xy.1, hlt_xy.2, hlt_0.1, hlt_0.2, and_self, true_and]
    have hdx : ((loc a).1 + x) / k = (loc1 a).1 + x / k := by
      dsimp only [loc, loc1]
      exact Nat.mul_add_div hk _ _
    have hdy : ((loc a).2 + y) / k = (loc1 a).2 + y / k := by
      dsimp only [loc, loc1]
      exact Nat.mul_add_div hk _ _
    have hx' : x / k < l := Nat.div_lt_of_lt_mul (by simpa [side] using hx)
    have hy' : y / k < l := Nat.div_lt_of_lt_mul (by simpa [side] using hy)
    have h0x : (loc a).1 / k = (loc1 a).1 := Nat.mul_div_right _ hk
    have h0y : (loc a).2 / k = (loc1 a).2 := Nat.mul_div_right _ hk
    rw [hdx, hdy, h0x, h0y]
    exact hU0.1.2 a (x / k) hx' (y / k) hy'
  have hU_hol : holes U = S := by
    rw [← hU0.2.1]
    ext a
    have hlt_0 : (loc a).1 < D ∧ (loc a).2 < D := by
      have h1 : (a.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.1.isLt
      have h2 : (a.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.2.isLt
      dsimp only [loc, D, N, p] at *
      constructor <;> nlinarith
    simp only [holes, holes1, U, Finset.mem_filter, Finset.mem_univ, true_and,
               cells, Finset.mem_product, Finset.mem_range, hlt_0.1, hlt_0.2, and_self]
    have h0x : (loc a).1 / k = (loc1 a).1 := Nat.mul_div_right _ hk
    have h0y : (loc a).2 / k = (loc1 a).2 := Nat.mul_div_right _ hk
    rw [h0x, h0y]
  have hU_ch : chargeStd N k sign U = (k : ℤ) * A S := by
    rw [hAS]
    exact chargeStd_lift N k hN hk sign U0 hU0.1.1
  refine ⟨U, hU_reg, hU_hol, hU_ch, fun V hVreg hVhol => ?_⟩
  let C0 : ℤ := ∑ dir : Fin 4, ∑ q ∈ Finset.range N, if sign dir q = -1 then (1 : ℤ) else 0
  let slice : ℕ → ℕ → Finset (ℕ × ℕ) := fun dx dy =>
    cells1.filter (fun v => (k * v.1 + dx, k * v.2 + dy) ∈ V)
  have hslice_bound : ∀ dx ∈ Finset.range k, ∀ dy ∈ Finset.range k,
      A S ≤ chargeStd N 1 sign (slice dx dy) := by
    intro dx hdx dy hdy
    have hdxk : dx < k := Finset.mem_range.mp hdx
    have hdyk : dy < k := Finset.mem_range.mp hdy
    have hreg_sl : reg1 (slice dx dy) := by
      refine ⟨Finset.filter_subset _ _, fun a x hx y hy => ?_⟩
      have hlt := hloc1_lt a x y hx hy
      have hlt0 := hloc1_lt a 0 0 (by omega) (by omega)
      simp only [add_zero] at hlt0
      simp only [slice, Finset.mem_filter, cells1, Finset.mem_product, Finset.mem_range,
                 hlt.1, hlt.2, hlt0.1, hlt0.2, and_self, true_and]
      have hx1 : k * ((loc1 a).1 + x) + dx = (loc a).1 + (k * x + dx) := by
        dsimp only [loc, loc1]; ring
      have hy1 : k * ((loc1 a).2 + y) + dy = (loc a).2 + (k * y + dy) := by
        dsimp only [loc, loc1]; ring
      have hxb : k * x + dx < side := by dsimp only [side]; nlinarith
      have hyb : k * y + dy < side := by dsimp only [side]; nlinarith
      have hdx_s : dx < side := by dsimp only [side]; nlinarith
      have hdy_s : dy < side := by dsimp only [side]; nlinarith
      rw [hx1, hy1]
      exact (hVreg.2 a (k * x + dx) hxb (k * y + dy) hyb).trans (hVreg.2 a dx hdx_s dy hdy_s).symm
    have hhol_sl : holes1 (slice dx dy) = S := by
      rw [← hVhol]
      ext a
      have hlt0 := hloc1_lt a 0 0 (by omega) (by omega)
      simp only [add_zero] at hlt0
      simp only [holes1, holes, slice, Finset.mem_filter, Finset.mem_univ, true_and,
                 cells1, Finset.mem_product, Finset.mem_range, hlt0.1, hlt0.2, and_self]
      have hdx_s : dx < side := by dsimp only [side]; nlinarith
      have hdy_s : dy < side := by dsimp only [side]; nlinarith
      exact hVreg.2 a dx hdx_s dy hdy_s
    exact hU0.2.2 (slice dx dy) hreg_sl hhol_sl
  have hsum_le :
      (∑ dx ∈ Finset.range k, ∑ dy ∈ Finset.range k, (A S + C0)) ≤
      ∑ dx ∈ Finset.range k, ∑ dy ∈ Finset.range k, (chargeStd N 1 sign (slice dx dy) + C0) := by
    refine Finset.sum_le_sum fun dx hdx => Finset.sum_le_sum fun dy hdy => ?_
    linarith [hslice_bound dx hdx dy hdy]
  have hlhs :
      (∑ dx ∈ Finset.range k, ∑ dy ∈ Finset.range k, (A S + C0)) =
        (k : ℤ) * ((k : ℤ) * (A S + C0)) := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hslice_expand : ∀ dx ∈ Finset.range k, ∀ dy ∈ Finset.range k,
      chargeStd N 1 sign (slice dx dy) + C0 ≤
        (∑ r ∈ Finset.range N,
          lineCost D (extBit (sign 3 ((k * r + dy) / k))) (extBit (sign 1 ((k * r + dy) / k)))
            (fun x => decide ((x, k * r + dy) ∈ V))) +
        (∑ q ∈ Finset.range N,
          lineCost D (extBit (sign 0 ((k * q + dx) / k))) (extBit (sign 2 ((k * q + dx) / k)))
            (fun y => decide ((k * q + dx, y) ∈ V))) := by
    intro dx hdx dy hdy
    have hdxk : dx < k := Finset.mem_range.mp hdx
    have hdyk : dy < k := Finset.mem_range.mp hdy
    have hexp := chargeStd_add_const N 1 hN Nat.zero_lt_one sign hsign (slice dx dy)
    simp only [one_mul, Nat.cast_one, Nat.div_one] at hexp
    rw [hexp]
    refine Int.add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun r hr => ?_
      have hrN : r < N := Finset.mem_range.mp hr
      have hdiv : (k * r + dy) / k = r := by
        rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hdyk, add_zero]
      rw [hdiv]
      have hfun : (fun q => decide ((q, r) ∈ slice dx dy)) =
          (fun q => decide ((k * q + dx, k * r + dy) ∈ V)) := by
        funext q
        by_cases hqN : q < N
        · simp [slice, cells1, hqN, hrN]
        · have hnotV : (k * q + dx, k * r + dy) ∉ V := by
            intro hm
            have hcell := hVreg.1 hm
            simp only [cells, Finset.mem_product, Finset.mem_range, D] at hcell
            have hge : k * N ≤ k * q := Nat.mul_le_mul_left k (Nat.le_of_not_lt hqN)
            omega
          simp [slice, cells1, hqN, hnotV]
      have hle := lineCost_subsample N k dx hN hk hdxk (extBit (sign 3 r)) (extBit (sign 1 r))
        (fun x => decide ((x, k * r + dy) ∈ V))
      simpa only [hfun] using hle
    · refine Finset.sum_le_sum fun q hq => ?_
      have hqN : q < N := Finset.mem_range.mp hq
      have hdiv : (k * q + dx) / k = q := by
        rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hdxk, add_zero]
      rw [hdiv]
      have hfun : (fun r => decide ((q, r) ∈ slice dx dy)) =
          (fun r => decide ((k * q + dx, k * r + dy) ∈ V)) := by
        funext r
        by_cases hrN : r < N
        · simp [slice, cells1, hqN, hrN]
        · have hnotV : (k * q + dx, k * r + dy) ∉ V := by
            intro hm
            have hcell := hVreg.1 hm
            simp only [cells, Finset.mem_product, Finset.mem_range, D] at hcell
            have hge : k * N ≤ k * r := Nat.mul_le_mul_left k (Nat.le_of_not_lt hrN)
            omega
          simp [slice, cells1, hrN, hnotV]
      have hle := lineCost_subsample N k dy hN hk hdyk (extBit (sign 0 q)) (extBit (sign 2 q))
        (fun y => decide ((k * q + dx, y) ∈ V))
      simpa only [hfun] using hle
  have hrhs_le :
      (∑ dx ∈ Finset.range k, ∑ dy ∈ Finset.range k, (chargeStd N 1 sign (slice dx dy) + C0)) ≤
        (k : ℤ) * (chargeStd N k sign V + (k : ℤ) * C0) := by
    have h1 :
        (∑ dx ∈ Finset.range k, ∑ dy ∈ Finset.range k, (chargeStd N 1 sign (slice dx dy) + C0)) ≤
        (∑ dx ∈ Finset.range k, ∑ dy ∈ Finset.range k,
          ∑ r ∈ Finset.range N,
            lineCost D (extBit (sign 3 ((k * r + dy) / k))) (extBit (sign 1 ((k * r + dy) / k)))
              (fun x => decide ((x, k * r + dy) ∈ V))) +
        (∑ dx ∈ Finset.range k, ∑ dy ∈ Finset.range k,
          ∑ q ∈ Finset.range N,
            lineCost D (extBit (sign 0 ((k * q + dx) / k))) (extBit (sign 2 ((k * q + dx) / k)))
              (fun y => decide ((k * q + dx, y) ∈ V))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun dx hdx => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun dy hdy => hslice_expand dx hdx dy hdy
    have hH :
        (∑ dx ∈ Finset.range k, ∑ dy ∈ Finset.range k,
          ∑ r ∈ Finset.range N,
            lineCost D (extBit (sign 3 ((k * r + dy) / k))) (extBit (sign 1 ((k * r + dy) / k)))
              (fun x => decide ((x, k * r + dy) ∈ V))) =
        (k : ℤ) * ∑ y ∈ Finset.range D,
          lineCost D (extBit (sign 3 (y / k))) (extBit (sign 1 (y / k)))
            (fun x => decide ((x, y) ∈ V)) := by
      have hswap :
          (∑ dy ∈ Finset.range k, ∑ r ∈ Finset.range N,
            lineCost D (extBit (sign 3 ((k * r + dy) / k))) (extBit (sign 1 ((k * r + dy) / k)))
              (fun x => decide ((x, k * r + dy) ∈ V))) =
          ∑ y ∈ Finset.range D,
            lineCost D (extBit (sign 3 (y / k))) (extBit (sign 1 (y / k)))
              (fun x => decide ((x, y) ∈ V)) := by
        rw [Finset.sum_comm]
        symm
        exact sum_range_mul k N (fun y =>
          lineCost D (extBit (sign 3 (y / k))) (extBit (sign 1 (y / k)))
            (fun x => decide ((x, y) ∈ V)))
      rw [Finset.sum_congr rfl (fun _ _ => hswap), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hV :
        (∑ dx ∈ Finset.range k, ∑ dy ∈ Finset.range k,
          ∑ q ∈ Finset.range N,
            lineCost D (extBit (sign 0 ((k * q + dx) / k))) (extBit (sign 2 ((k * q + dx) / k)))
              (fun y => decide ((k * q + dx, y) ∈ V))) =
        (k : ℤ) * ∑ x ∈ Finset.range D,
          lineCost D (extBit (sign 0 (x / k))) (extBit (sign 2 (x / k)))
            (fun y => decide ((x, y) ∈ V)) := by
      rw [Finset.sum_comm]
      have hswap :
          (∑ dx ∈ Finset.range k, ∑ q ∈ Finset.range N,
            lineCost D (extBit (sign 0 ((k * q + dx) / k))) (extBit (sign 2 ((k * q + dx) / k)))
              (fun y => decide ((k * q + dx, y) ∈ V))) =
          ∑ x ∈ Finset.range D,
            lineCost D (extBit (sign 0 (x / k))) (extBit (sign 2 (x / k)))
              (fun y => decide ((x, y) ∈ V)) := by
        rw [Finset.sum_comm]
        symm
        exact sum_range_mul k N (fun x =>
          lineCost D (extBit (sign 0 (x / k))) (extBit (sign 2 (x / k)))
            (fun y => decide ((x, y) ∈ V)))
      rw [Finset.sum_congr rfl (fun _ _ => hswap), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hH, hV, ← mul_add, ← chargeStd_add_const N k hN hk sign hsign V] at h1
    exact h1
  have hfinal : (k : ℤ) * ((k : ℤ) * (A S + C0)) ≤ (k : ℤ) * (chargeStd N k sign V + (k : ℤ) * C0) :=
    hlhs ▸ hsum_le.trans hrhs_le
  have hkpos : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  nlinarith

lemma ite_congr_inst {α : Type*} {P : Prop} (h1 h2 : Decidable P) (a b : α) :
    @ite α P h1 a b = @ite α P h2 a b := by
  by_cases h : P <;> simp [h]

lemma filter_univ_eq {α : Type*}
    (instF1 instF2 : Fintype α) (p q : α → Prop) (hp : DecidablePred p) (hq : DecidablePred q)
    (h : ∀ x : α, p x ↔ q x) :
    @Finset.filter α p hp (@Finset.univ α instF1) =
      @Finset.filter α q hq (@Finset.univ α instF2) := by
  ext x
  simp only [Finset.mem_filter, @Finset.mem_univ _ instF1, @Finset.mem_univ _ instF2, true_and]
  exact h x

end S2184

def step3 (u v : Fin 3) : ℤ :=
  if (u.val + 1) % 3 = v.val then 1 else -1

def dx3 (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ := step3 (f x y) (f (x + 1) y)
def dy3 (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ := step3 (f x y) (f x (y + 1))

def around3 (f : ℕ → ℕ → Fin 3) (x y len : ℕ) : ℤ :=
  ∑ i ∈ Finset.range len,
    (dx3 f (x + i) y + dy3 f (x + len) (y + i) - dx3 f (x + i) (y + len) - dy3 f x (y + i))

def rimSteps3 (f : ℕ → ℕ → Fin 3) (d : ℕ) (e : Fin 4) (i : ℕ) : ℤ :=
  if e = 0 then dx3 f i 0
  else if e = 1 then dy3 f d i
  else if e = 2 then -(dx3 f i d)
  else -(dy3 f 0 i)

lemma rimSteps3_0 (f : ℕ → ℕ → Fin 3) (d i : ℕ) : rimSteps3 f d 0 i = dx3 f i 0 := by
  simp [rimSteps3]

lemma rimSteps3_1 (f : ℕ → ℕ → Fin 3) (d i : ℕ) : rimSteps3 f d 1 i = dy3 f d i := by
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  simp [rimSteps3, h10]

lemma rimSteps3_2 (f : ℕ → ℕ → Fin 3) (d i : ℕ) : rimSteps3 f d 2 i = -(dx3 f i d) := by
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h21 : (2 : Fin 4) ≠ 1 := by decide
  simp [rimSteps3, h20, h21]

lemma rimSteps3_3 (f : ℕ → ℕ → Fin 3) (d i : ℕ) : rimSteps3 f d 3 i = -(dy3 f 0 i) := by
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  have h31 : (3 : Fin 4) ≠ 1 := by decide
  have h32 : (3 : Fin 4) ≠ 2 := by decide
  simp [rimSteps3, h30, h31, h32]

def crossed3 (U : Finset (ℕ × ℕ)) (v w : ℕ × ℕ) : ℤ :=
  if (v ∈ U ↔ w ∈ U) then 0 else 1

def charge3 (D : ℕ) (sign : Fin 4 → ℕ → ℤ) (U : Finset (ℕ × ℕ)) : ℤ :=
  (∑ v ∈ (Finset.range D) ×ˢ (Finset.range D),
    ((if v.1 + 1 < D then crossed3 U v (v.1 + 1, v.2) else 0) +
     (if v.2 + 1 < D then crossed3 U v (v.1, v.2 + 1) else 0))) +
  ∑ i ∈ Finset.range D,
    ((if (i, 0) ∈ U then sign 0 i else 0) +
     (if (D - 1, i) ∈ U then sign 1 i else 0) +
     (if (i, D - 1) ∈ U then sign 2 i else 0) +
     (if (0, i) ∈ U then sign 3 i else 0))

def gap3 (n : ℕ) (i j : Fin n) : ℕ := (j.val + n - i.val) % n

def arc3 (n : ℕ) (i j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun h : Fin n => gap3 n i h < gap3 n i j)

def obs3 (n : ℕ) (z : Fin n → ℤ) (i j : Fin n) : ℤ :=
  ∑ h ∈ arc3 n i j, z h

def toFin3 (x : ℤ) : Fin 3 := ⟨(x % 3).toNat, by omega⟩

lemma toFin3_eq_of_mod (x y : ℤ) (h : x % 3 = y % 3) : toFin3 x = toFin3 y := by
  ext
  simp [toFin3, h]

lemma toFin3_ne (x δ : ℤ) (hδ : δ = 1 ∨ δ = -1) : toFin3 x ≠ toFin3 (x + δ) := by
  intro h
  have hv : (x % 3).toNat = ((x + δ) % 3).toNat := congrArg Fin.val h
  rcases hδ with rfl | rfl <;> omega

lemma step3_toFin3 (x δ : ℤ) (hδ : δ = 1 ∨ δ = -1) :
    step3 (toFin3 x) (toFin3 (x + δ)) = δ := by
  unfold step3 toFin3
  dsimp only
  rcases hδ with rfl | rfl
  · split_ifs <;> omega
  · split_ifs <;> omega

lemma step3_mod3 (u v : Fin 3) (hne : u ≠ v) :
    ((u.val : ℤ) + step3 u v) % 3 = (v.val : ℤ) % 3 := by
  fin_cases u <;> fin_cases v <;> simp [step3] at hne ⊢

lemma fin3_eq_of_step3 (u v₁ v₂ : Fin 3) (h1 : u ≠ v₁) (h2 : u ≠ v₂)
    (hs : step3 u v₁ = step3 u v₂) : v₁ = v₂ := by
  fin_cases u <;> fin_cases v₁ <;> fin_cases v₂ <;> simp [step3] at h1 h2 hs ⊢

lemma step3_pm1 (u v : Fin 3) : step3 u v = 1 ∨ step3 u v = -1 := by
  unfold step3
  split_ifs <;> [left; right] <;> rfl

lemma rimSteps3_pm1 (f : ℕ → ℕ → Fin 3) (d : ℕ) (e : Fin 4) (i : ℕ) :
    rimSteps3 f d e i = 1 ∨ rimSteps3 f d e i = -1 := by
  unfold rimSteps3 dx3 dy3
  split_ifs
  · exact step3_pm1 _ _
  · exact step3_pm1 _ _
  · rcases step3_pm1 (f i d) (f (i + 1) d) with h | h <;> omega
  · rcases step3_pm1 (f 0 i) (f 0 (i + 1)) with h | h <;> omega

lemma sum_mod3_telescope (g : ℕ → Fin 3) (m : ℕ) (h : ∀ i < m, g i ≠ g (i + 1)) :
    (∑ i ∈ Finset.range m, step3 (g i) (g (i + 1))) % 3 = ((g m).val - (g 0).val : ℤ) % 3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hm := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hstep := step3_mod3 (g m) (g (m + 1)) (h m (Nat.lt_succ_self m))
    omega

lemma three_dvd_around3 (rim : ℕ → ℕ → Fin 3) (D : ℕ)
    (hrim : ∀ i < D, rim i 0 ≠ rim (i + 1) 0 ∧ rim i D ≠ rim (i + 1) D ∧
      rim 0 i ≠ rim 0 (i + 1) ∧ rim D i ≠ rim D (i + 1)) :
    (3 : ℤ) ∣ around3 rim 0 0 D := by
  have h1 := sum_mod3_telescope (fun i => rim i 0) D (fun i hi => (hrim i hi).1)
  have h2 := sum_mod3_telescope (fun i => rim D i) D (fun i hi => (hrim i hi).2.2.2)
  have h3 := sum_mod3_telescope (fun i => rim i D) D (fun i hi => (hrim i hi).2.1)
  have h4 := sum_mod3_telescope (fun i => rim 0 i) D (fun i hi => (hrim i hi).2.2.1)
  have har : around3 rim 0 0 D =
      (∑ i ∈ Finset.range D, step3 (rim i 0) (rim (i + 1) 0)) +
      (∑ i ∈ Finset.range D, step3 (rim D i) (rim D (i + 1))) -
      (∑ i ∈ Finset.range D, step3 (rim i D) (rim (i + 1) D)) -
      (∑ i ∈ Finset.range D, step3 (rim 0 i) (rim 0 (i + 1))) := by
    unfold around3 dx3 dy3
    simp only [Nat.zero_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [har]
  omega

lemma sum_div_k (D k : ℕ) (hk : 0 < k) (g : ℕ → ℤ) :
    ∑ i ∈ Finset.range (k * D), g (i / k) = (k : ℤ) * ∑ j ∈ Finset.range D, g j := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    have hconst : ∀ r ∈ Finset.range k, g ((k * D + r) / k) = g D := by
      intro r hr
      rw [Finset.mem_range] at hr
      have hdiv : (k * D + r) / k = D := by
        rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hr, Nat.add_zero]
      rw [hdiv]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

def botSum (k : ℕ) (sign : Fin 4 → ℕ → ℤ) (x : ℕ) : ℤ :=
  ∑ i ∈ Finset.range x, sign 0 (i / k)

def rgtSum (D k : ℕ) (sign : Fin 4 → ℕ → ℤ) (y : ℕ) : ℤ :=
  botSum k sign (k * D) + ∑ i ∈ Finset.range y, sign 1 (i / k)

def lftSum (k : ℕ) (sign : Fin 4 → ℕ → ℤ) (y : ℕ) : ℤ :=
  ∑ i ∈ Finset.range y, -(sign 3 (i / k))

def topSum (D k : ℕ) (sign : Fin 4 → ℕ → ℤ) (x : ℕ) : ℤ :=
  lftSum k sign (k * D) + ∑ i ∈ Finset.range x, -(sign 2 (i / k))

def rimK (D k : ℕ) (r00 : Fin 3) (sign : Fin 4 → ℕ → ℤ) (x y : ℕ) : Fin 3 :=
  if y = 0 then toFin3 ((r00.val : ℤ) + botSum k sign x)
  else if x = k * D then toFin3 ((r00.val : ℤ) + rgtSum D k sign y)
  else if x = 0 then toFin3 ((r00.val : ℤ) + lftSum k sign y)
  else toFin3 ((r00.val : ℤ) + topSum D k sign x)

lemma rimK_props (D k : ℕ) (hD : 0 < D) (hk : 0 < k) (rim : ℕ → ℕ → Fin 3)
    (hrim : ∀ i < D, rim i 0 ≠ rim (i + 1) 0 ∧ rim i D ≠ rim (i + 1) D ∧
      rim 0 i ≠ rim 0 (i + 1) ∧ rim D i ≠ rim D (i + 1)) :
    let sign := rimSteps3 rim D
    let rk := rimK D k (rim 0 0) sign
    let d := k * D
    (∀ i < d, rk i 0 ≠ rk (i + 1) 0 ∧ rk i d ≠ rk (i + 1) d ∧
      rk 0 i ≠ rk 0 (i + 1) ∧ rk d i ≠ rk d (i + 1)) ∧
    rk 0 0 = rim 0 0 ∧
    (∀ e i, i < d → rimSteps3 rk d e i = sign e (i / k)) ∧
    around3 rk 0 0 d = (k : ℤ) * around3 rim 0 0 D := by
  intro sign rk d
  have hd : 0 < d := Nat.mul_pos hk hD
  have hsign_pm : ∀ e i, sign e i = 1 ∨ sign e i = -1 := fun e i => rimSteps3_pm1 rim D e i
  have htot_eq : around3 rim 0 0 D =
      ∑ i ∈ Finset.range D, (sign 0 i + sign 1 i + sign 2 i + sign 3 i) := by
    unfold around3
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [sign, rimSteps3_0, rimSteps3_1, rimSteps3_2, rimSteps3_3, Nat.zero_add]
    ring
  have h3tot : (3 : ℤ) ∣ around3 rim 0 0 D := three_dvd_around3 rim D hrim
  have hcorner : rgtSum D k sign d - topSum D k sign d = (k : ℤ) * around3 rim 0 0 D := by
    unfold rgtSum botSum topSum lftSum
    simp only [Finset.sum_neg_distrib, d]
    rw [sum_div_k D k hk (sign 0), sum_div_k D k hk (sign 1),
        sum_div_k D k hk (sign 2), sum_div_k D k hk (sign 3), htot_eq]
    simp only [Finset.sum_add_distrib]
    ring
  have hcorner_mod : ((rim 0 0).val + rgtSum D k sign d) % 3 =
      ((rim 0 0).val + topSum D k sign d) % 3 := by
    rcases h3tot with ⟨q, hq⟩
    have hdiff : ((rim 0 0).val + rgtSum D k sign d) =
        ((rim 0 0).val + topSum D k sign d) + 3 * ((k : ℤ) * q) := by
      rw [hq] at hcorner; linarith
    rw [hdiff]
    omega
  have hbot : ∀ i, rk i 0 = toFin3 ((rim 0 0).val + botSum k sign i) := fun i => by
    simp [rk, rimK]
  have hrgt : ∀ i, rk d i = toFin3 ((rim 0 0).val + rgtSum D k sign i) := fun i => by
    by_cases hi : i = 0
    · subst hi; simp [rk, rimK, rgtSum, d]
    · simp [rk, rimK, hi, d]
  have hlft : ∀ i, rk 0 i = toFin3 ((rim 0 0).val + lftSum k sign i) := fun i => by
    by_cases hi : i = 0
    · subst hi; simp [rk, rimK, botSum, lftSum]
    · have h0d : (0 : ℕ) ≠ k * D := Nat.ne_of_lt hd
      simp [rk, rimK, hi, h0d]
  have htop : ∀ i, rk i d = toFin3 ((rim 0 0).val + topSum D k sign i) := fun i => by
    have hd0 : k * D ≠ 0 := Nat.ne_of_gt hd
    by_cases hi : i = k * D
    · subst hi
      simp only [rk, rimK, d, hd0, ↓reduceIte]
      exact toFin3_eq_of_mod _ _ hcorner_mod
    · by_cases hi0 : i = 0
      · subst hi0
        have h0d : (0 : ℕ) ≠ k * D := Nat.ne_of_lt hd
        simp [rk, rimK, d, hd0, h0d, topSum]
      · simp [rk, rimK, d, hd0, hi, hi0]
  have hdx0 : ∀ i < d, rk i 0 ≠ rk (i + 1) 0 ∧ dx3 rk i 0 = sign 0 (i / k) := by
    intro i _
    rw [hbot i, hbot (i + 1)]
    have heq : ((rim 0 0).val : ℤ) + botSum k sign (i + 1) =
        ((rim 0 0).val + botSum k sign i) + sign 0 (i / k) := by
      unfold botSum; rw [Finset.sum_range_succ]; ring
    rw [heq]
    refine ⟨toFin3_ne _ _ (hsign_pm 0 (i / k)), ?_⟩
    unfold dx3; rw [hbot i, hbot (i + 1), heq]
    exact step3_toFin3 _ _ (hsign_pm 0 (i / k))
  have hdyd : ∀ i < d, rk d i ≠ rk d (i + 1) ∧ dy3 rk d i = sign 1 (i / k) := by
    intro i _
    rw [hrgt i, hrgt (i + 1)]
    have heq : ((rim 0 0).val : ℤ) + rgtSum D k sign (i + 1) =
        ((rim 0 0).val + rgtSum D k sign i) + sign 1 (i / k) := by
      unfold rgtSum; rw [Finset.sum_range_succ]; ring
    rw [heq]
    refine ⟨toFin3_ne _ _ (hsign_pm 1 (i / k)), ?_⟩
    unfold dy3; rw [hrgt i, hrgt (i + 1), heq]
    exact step3_toFin3 _ _ (hsign_pm 1 (i / k))
  have hdxd : ∀ i < d, rk i d ≠ rk (i + 1) d ∧ dx3 rk i d = -(sign 2 (i / k)) := by
    intro i _
    have hpm : -(sign 2 (i / k)) = 1 ∨ -(sign 2 (i / k)) = -1 := by
      rcases hsign_pm 2 (i / k) with h | h <;> omega
    rw [htop i, htop (i + 1)]
    have heq : ((rim 0 0).val : ℤ) + topSum D k sign (i + 1) =
        ((rim 0 0).val + topSum D k sign i) + -(sign 2 (i / k)) := by
      unfold topSum; rw [Finset.sum_range_succ]; ring
    rw [heq]
    refine ⟨toFin3_ne _ _ hpm, ?_⟩
    unfold dx3; rw [htop i, htop (i + 1), heq]
    exact step3_toFin3 _ _ hpm
  have hdy0 : ∀ i < d, rk 0 i ≠ rk 0 (i + 1) ∧ dy3 rk 0 i = -(sign 3 (i / k)) := by
    intro i _
    have hpm : -(sign 3 (i / k)) = 1 ∨ -(sign 3 (i / k)) = -1 := by
      rcases hsign_pm 3 (i / k) with h | h <;> omega
    rw [hlft i, hlft (i + 1)]
    have heq : ((rim 0 0).val : ℤ) + lftSum k sign (i + 1) =
        ((rim 0 0).val + lftSum k sign i) + -(sign 3 (i / k)) := by
      unfold lftSum; rw [Finset.sum_range_succ]; ring
    rw [heq]
    refine ⟨toFin3_ne _ _ hpm, ?_⟩
    unfold dy3; rw [hlft i, hlft (i + 1), heq]
    exact step3_toFin3 _ _ hpm
  refine ⟨fun i hi => ⟨(hdx0 i hi).1, (hdxd i hi).1, (hdy0 i hi).1, (hdyd i hi).1⟩, ?_, ?_, ?_⟩
  · rw [hbot 0]; ext; simp [toFin3, botSum]; omega
  · intro e i hi
    fin_cases e
    · change rimSteps3 rk d 0 i = sign 0 (i / k); rw [rimSteps3_0]; exact (hdx0 i hi).2
    · change rimSteps3 rk d 1 i = sign 1 (i / k); rw [rimSteps3_1]; exact (hdyd i hi).2
    · change rimSteps3 rk d 2 i = sign 2 (i / k); rw [rimSteps3_2, (hdxd i hi).2]; ring
    · change rimSteps3 rk d 3 i = sign 3 (i / k); rw [rimSteps3_3, (hdy0 i hi).2]; ring
  · have har : around3 rk 0 0 d =
        ∑ i ∈ Finset.range d, (sign 0 (i / k) + sign 1 (i / k) + sign 2 (i / k) + sign 3 (i / k)) := by
      unfold around3
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      simp only [Nat.zero_add]
      rw [(hdx0 i hi).2, (hdyd i hi).2, (hdxd i hi).2, (hdy0 i hi).2]
      ring
    rw [har, htot_eq]
    simp only [Finset.sum_add_distrib, d]
    rw [sum_div_k D k hk (sign 0), sum_div_k D k hk (sign 1),
        sum_div_k D k hk (sign 2), sum_div_k D k hk (sign 3)]
    ring

lemma rim_eq_iff_steps (d : ℕ) (f rk : ℕ → ℕ → Fin 3)
    (hf : ∀ i < d, f i 0 ≠ f (i + 1) 0 ∧ f i d ≠ f (i + 1) d ∧
      f 0 i ≠ f 0 (i + 1) ∧ f d i ≠ f d (i + 1))
    (hrk : ∀ i < d, rk i 0 ≠ rk (i + 1) 0 ∧ rk i d ≠ rk (i + 1) d ∧
      rk 0 i ≠ rk 0 (i + 1) ∧ rk d i ≠ rk d (i + 1)) :
    (f 0 0 = rk 0 0 ∧ ∀ e i, i < d → rimSteps3 f d e i = rimSteps3 rk d e i) ↔
    (∀ i ≤ d, f i 0 = rk i 0 ∧ f i d = rk i d ∧ f 0 i = rk 0 i ∧ f d i = rk d i) := by
  constructor
  · rintro ⟨h00, hst⟩
    have hbot : ∀ i ≤ d, f i 0 = rk i 0 := by
      intro i hi
      induction i with
      | zero => exact h00
      | succ i ih =>
        have hi' : i < d := Nat.lt_of_succ_le hi
        have heq := ih (Nat.le_of_lt hi')
        have hs0 := hst 0 i hi'
        rw [rimSteps3_0, rimSteps3_0] at hs0
        unfold dx3 at hs0
        rw [heq] at hs0
        exact fin3_eq_of_step3 (rk i 0) (f (i + 1) 0) (rk (i + 1) 0)
          (heq ▸ (hf i hi').1) (hrk i hi').1 hs0
    have hlft : ∀ i ≤ d, f 0 i = rk 0 i := by
      intro i hi
      induction i with
      | zero => exact h00
      | succ i ih =>
        have hi' : i < d := Nat.lt_of_succ_le hi
        have heq := ih (Nat.le_of_lt hi')
        have hs3 := hst 3 i hi'
        rw [rimSteps3_3, rimSteps3_3] at hs3
        unfold dy3 at hs3
        have hs3' : step3 (rk 0 i) (f 0 (i + 1)) = step3 (rk 0 i) (rk 0 (i + 1)) := by
          rw [heq] at hs3; linarith
        exact fin3_eq_of_step3 (rk 0 i) (f 0 (i + 1)) (rk 0 (i + 1))
          (heq ▸ (hf i hi').2.2.1) (hrk i hi').2.2.1 hs3'
    have hrgt : ∀ i ≤ d, f d i = rk d i := by
      intro i hi
      induction i with
      | zero => exact hbot d le_rfl
      | succ i ih =>
        have hi' : i < d := Nat.lt_of_succ_le hi
        have heq := ih (Nat.le_of_lt hi')
        have hs1 := hst 1 i hi'
        rw [rimSteps3_1, rimSteps3_1] at hs1
        unfold dy3 at hs1
        rw [heq] at hs1
        exact fin3_eq_of_step3 (rk d i) (f d (i + 1)) (rk d (i + 1))
          (heq ▸ (hf i hi').2.2.2) (hrk i hi').2.2.2 hs1
    have htop : ∀ i ≤ d, f i d = rk i d := by
      intro i hi
      induction i with
      | zero => exact hlft d le_rfl
      | succ i ih =>
        have hi' : i < d := Nat.lt_of_succ_le hi
        have heq := ih (Nat.le_of_lt hi')
        have hs2 := hst 2 i hi'
        rw [rimSteps3_2, rimSteps3_2] at hs2
        unfold dx3 at hs2
        have hs2' : step3 (rk i d) (f (i + 1) d) = step3 (rk i d) (rk (i + 1) d) := by
          rw [heq] at hs2; linarith
        exact fin3_eq_of_step3 (rk i d) (f (i + 1) d) (rk (i + 1) d)
          (heq ▸ (hf i hi').2.1) (hrk i hi').2.1 hs2'
    intro i hi
    exact ⟨hbot i hi, htop i hi, hlft i hi, hrgt i hi⟩
  · intro hall
    refine ⟨(hall 0 (Nat.zero_le d)).1, fun e i hi => ?_⟩
    have hi0 := hall i (Nat.le_of_lt hi)
    have hi1 := hall (i + 1) hi
    fin_cases e
    · change rimSteps3 f d 0 i = rimSteps3 rk d 0 i; rw [rimSteps3_0, rimSteps3_0]; unfold dx3; rw [hi0.1, hi1.1]
    · change rimSteps3 f d 1 i = rimSteps3 rk d 1 i; rw [rimSteps3_1, rimSteps3_1]; unfold dy3; rw [hi0.2.2.2, hi1.2.2.2]
    · change rimSteps3 f d 2 i = rimSteps3 rk d 2 i; rw [rimSteps3_2, rimSteps3_2]; unfold dx3; rw [hi0.2.1, hi1.2.1]
    · change rimSteps3 f d 3 i = rimSteps3 rk d 3 i; rw [rimSteps3_3, rimSteps3_3]; unfold dy3; rw [hi0.2.2.1, hi1.2.2.1]

lemma sum_mod2 {α : Type*} (s : Finset α) (f : α → ℤ) :
    (∑ x ∈ s, f x) % 2 = (∑ x ∈ s, (f x % 2)) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    omega

lemma charge3_empty (D : ℕ) (sign : Fin 4 → ℕ → ℤ) : charge3 D sign ∅ = 0 := by
  unfold charge3 crossed3
  simp

lemma charge3_cells (D : ℕ) (hD : 0 < D) (sign : Fin 4 → ℕ → ℤ) :
    charge3 D sign ((Finset.range D) ×ˢ (Finset.range D)) =
      ∑ i ∈ Finset.range D, (sign 0 i + sign 1 i + sign 2 i + sign 3 i) := by
  unfold charge3 crossed3
  have h1 : (∑ v ∈ Finset.range D ×ˢ Finset.range D,
      ((if v.1 + 1 < D then if (v ∈ Finset.range D ×ˢ Finset.range D ↔
          (v.1 + 1, v.2) ∈ Finset.range D ×ˢ Finset.range D) then (0 : ℤ) else 1 else 0) +
       (if v.2 + 1 < D then if (v ∈ Finset.range D ×ˢ Finset.range D ↔
          (v.1, v.2 + 1) ∈ Finset.range D ×ˢ Finset.range D) then (0 : ℤ) else 1 else 0))) = 0 := by
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hv
    have ha : (if v.1 + 1 < D then if (v ∈ Finset.range D ×ˢ Finset.range D ↔
        (v.1 + 1, v.2) ∈ Finset.range D ×ˢ Finset.range D) then (0 : ℤ) else 1 else 0) = 0 := by
      split_ifs with h1 h2
      · rfl
      · exfalso; apply h2; simp [Finset.mem_product, Finset.mem_range, hv.1, hv.2, h1]
      · rfl
    have hb : (if v.2 + 1 < D then if (v ∈ Finset.range D ×ˢ Finset.range D ↔
        (v.1, v.2 + 1) ∈ Finset.range D ×ˢ Finset.range D) then (0 : ℤ) else 1 else 0) = 0 := by
      split_ifs with h1 h2
      · rfl
      · exfalso; apply h2; simp [Finset.mem_product, Finset.mem_range, hv.1, hv.2, h1]
      · rfl
    omega
  rw [h1, zero_add]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have h0 : 0 < D := hD
  have hD1 : D - 1 < D := Nat.sub_lt hD (by omega)
  simp [Finset.mem_product, Finset.mem_range, hi, h0, hD1]

lemma crossed3_submod (U V : Finset (ℕ × ℕ)) (v w : ℕ × ℕ) :
    crossed3 (U ∪ V) v w + crossed3 (U ∩ V) v w ≤ crossed3 U v w + crossed3 V v w := by
  unfold crossed3
  by_cases h1 : v ∈ U <;> by_cases h2 : w ∈ U <;> by_cases h3 : v ∈ V <;> by_cases h4 : w ∈ V <;>
    simp [h1, h2, h3, h4]

lemma charge3_submod (D : ℕ) (sign : Fin 4 → ℕ → ℤ) (U V : Finset (ℕ × ℕ)) :
    charge3 D sign (U ∪ V) + charge3 D sign (U ∩ V) ≤
      charge3 D sign U + charge3 D sign V := by
  unfold charge3
  have h1 : (∑ v ∈ Finset.range D ×ˢ Finset.range D,
        ((if v.1 + 1 < D then crossed3 (U ∪ V) v (v.1 + 1, v.2) else 0) +
         (if v.2 + 1 < D then crossed3 (U ∪ V) v (v.1, v.2 + 1) else 0))) +
      (∑ v ∈ Finset.range D ×ˢ Finset.range D,
        ((if v.1 + 1 < D then crossed3 (U ∩ V) v (v.1 + 1, v.2) else 0) +
         (if v.2 + 1 < D then crossed3 (U ∩ V) v (v.1, v.2 + 1) else 0))) ≤
      (∑ v ∈ Finset.range D ×ˢ Finset.range D,
        ((if v.1 + 1 < D then crossed3 U v (v.1 + 1, v.2) else 0) +
         (if v.2 + 1 < D then crossed3 U v (v.1, v.2 + 1) else 0))) +
      (∑ v ∈ Finset.range D ×ˢ Finset.range D,
        ((if v.1 + 1 < D then crossed3 V v (v.1 + 1, v.2) else 0) +
         (if v.2 + 1 < D then crossed3 V v (v.1, v.2 + 1) else 0))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have ha := crossed3_submod U V v (v.1 + 1, v.2)
    have hb := crossed3_submod U V v (v.1, v.2 + 1)
    split_ifs <;> linarith
  have h2 : ∀ (p : ℕ × ℕ) (s : ℤ),
      (if p ∈ U ∪ V then s else 0) + (if p ∈ U ∩ V then s else 0) =
      (if p ∈ U then s else 0) + (if p ∈ V then s else 0) := by
    intro p s
    by_cases hU : p ∈ U <;> by_cases hV : p ∈ V <;> simp [hU, hV]
  have h3 : (∑ i ∈ Finset.range D,
        ((if (i, 0) ∈ U ∪ V then sign 0 i else 0) + (if (D - 1, i) ∈ U ∪ V then sign 1 i else 0) +
         (if (i, D - 1) ∈ U ∪ V then sign 2 i else 0) + (if (0, i) ∈ U ∪ V then sign 3 i else 0))) +
      (∑ i ∈ Finset.range D,
        ((if (i, 0) ∈ U ∩ V then sign 0 i else 0) + (if (D - 1, i) ∈ U ∩ V then sign 1 i else 0) +
         (if (i, D - 1) ∈ U ∩ V then sign 2 i else 0) + (if (0, i) ∈ U ∩ V then sign 3 i else 0))) =
      (∑ i ∈ Finset.range D,
        ((if (i, 0) ∈ U then sign 0 i else 0) + (if (D - 1, i) ∈ U then sign 1 i else 0) +
         (if (i, D - 1) ∈ U then sign 2 i else 0) + (if (0, i) ∈ U then sign 3 i else 0))) +
      (∑ i ∈ Finset.range D,
        ((if (i, 0) ∈ V then sign 0 i else 0) + (if (D - 1, i) ∈ V then sign 1 i else 0) +
         (if (i, D - 1) ∈ V then sign 2 i else 0) + (if (0, i) ∈ V then sign 3 i else 0))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ha := h2 (i, 0) (sign 0 i)
    have hb := h2 (D - 1, i) (sign 1 i)
    have hc := h2 (i, D - 1) (sign 2 i)
    have hd := h2 (0, i) (sign 3 i)
    linarith
  linarith

lemma even_charge3 (D : ℕ) (hD : 0 < D) (sign : Fin 4 → ℕ → ℤ)
    (hsign : ∀ e i, i < D → sign e i = 1 ∨ sign e i = -1)
    (U : Finset (ℕ × ℕ)) (hU : U ⊆ (Finset.range D) ×ˢ (Finset.range D)) :
    (2 : ℤ) ∣ charge3 D sign U := by
  classical
  induction U using Finset.induction_on with
  | empty => rw [charge3_empty]; exact dvd_zero 2
  | @insert c U hcU ih =>
    have hc : c ∈ Finset.range D ×ˢ Finset.range D := hU (Finset.mem_insert_self c U)
    have hU' : U ⊆ Finset.range D ×ˢ Finset.range D :=
      Finset.Subset.trans (Finset.subset_insert c U) hU
    have hev := ih hU'
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hc
    suffices hdiff : (charge3 D sign (insert c U) - charge3 D sign U) % 2 = 0 by
      rcases hev with ⟨q, hq⟩
      omega
    have hflip : ∀ (v w : ℕ × ℕ), v ≠ w →
        (crossed3 (insert c U) v w - crossed3 U v w) % 2 =
          if v = c ∨ w = c then 1 else 0 := by
      intro v w hne
      unfold crossed3
      by_cases hvc : v = c
      · subst hvc
        have hwc : w ≠ v := Ne.symm hne
        by_cases hwU : w ∈ U <;> simp [hcU, hwc, hwU]
      · by_cases hwc : w = c
        · subst hwc
          by_cases hvU : v ∈ U <;> simp [hcU, hvc, hvU]
        · simp [hvc, hwc]
    have hH : (∑ v ∈ Finset.range D ×ˢ Finset.range D,
        ((if v.1 + 1 < D then crossed3 (insert c U) v (v.1 + 1, v.2) else 0) -
         (if v.1 + 1 < D then crossed3 U v (v.1 + 1, v.2) else 0))) % 2 =
        ((if c.1 + 1 < D then (1 : ℤ) else 0) + (if 0 < c.1 then 1 else 0)) % 2 := by
      rw [sum_mod2]
      have hpt : ∀ v ∈ Finset.range D ×ˢ Finset.range D,
          ((if v.1 + 1 < D then crossed3 (insert c U) v (v.1 + 1, v.2) else 0) -
           (if v.1 + 1 < D then crossed3 U v (v.1 + 1, v.2) else 0)) % 2 =
          (if v = c ∧ c.1 + 1 < D then (1 : ℤ) else 0) +
          (if v = (c.1 - 1, c.2) ∧ 0 < c.1 then (1 : ℤ) else 0) := by
        intro v _
        by_cases hlt : v.1 + 1 < D
        · simp only [hlt, ↓reduceIte]
          have hne : v ≠ (v.1 + 1, v.2) := by intro h; have := congrArg Prod.fst h; omega
          rw [hflip v (v.1 + 1, v.2) hne]
          by_cases h1 : v = c
          · subst h1
            have h2 : ¬(v = (v.1 - 1, v.2) ∧ 0 < v.1) := by
              rintro ⟨he, hpos⟩; have := congrArg Prod.fst he; omega
            simp [hlt, h2]
          · have h3 : ((v.1 + 1, v.2) = c) ↔ (v = (c.1 - 1, c.2) ∧ 0 < c.1) := by
              constructor
              · intro he; cases v; cases c; simp at he; refine ⟨?_, by omega⟩; ext <;> simp <;> omega
              · rintro ⟨he, hpos⟩; rw [he]; ext <;> simp <;> omega
            by_cases h4 : (v.1 + 1, v.2) = c
            · have h4' := h3.mp h4
              rw [if_pos (Or.inr h4), if_neg (fun hx => h1 hx.1), if_pos h4', zero_add]
            · have h4' : ¬(v = (c.1 - 1, c.2) ∧ 0 < c.1) := fun hx => h4 (h3.mpr hx)
              rw [if_neg (by tauto), if_neg (fun hx => h1 hx.1), if_neg h4', add_zero]
        · simp only [hlt, ↓reduceIte, sub_self, Int.zero_emod]
          have h1 : ¬(v = c ∧ c.1 + 1 < D) := by rintro ⟨rfl, hc1⟩; exact hlt hc1
          have h2 : ¬(v = (c.1 - 1, c.2) ∧ 0 < c.1) := by
            rintro ⟨rfl, hpos⟩; apply hlt; simp; omega
          simp [h1, h2]
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
      have hs1 : (∑ v ∈ Finset.range D ×ˢ Finset.range D,
          if v = c ∧ c.1 + 1 < D then (1 : ℤ) else 0) = if c.1 + 1 < D then 1 else 0 := by
        by_cases h : c.1 + 1 < D
        · simp [h, Finset.mem_product, Finset.mem_range, hc.1, hc.2]
        · simp [h]
      have hs2 : (∑ v ∈ Finset.range D ×ˢ Finset.range D,
          if v = (c.1 - 1, c.2) ∧ 0 < c.1 then (1 : ℤ) else 0) = if 0 < c.1 then 1 else 0 := by
        by_cases h : 0 < c.1
        · have hmem : (c.1 - 1, c.2) ∈ Finset.range D ×ˢ Finset.range D := by
            simp [Finset.mem_product, Finset.mem_range]; omega
          simp [h, hmem]
        · simp [h]
      rw [hs1, hs2]
    have hV : (∑ v ∈ Finset.range D ×ˢ Finset.range D,
        ((if v.2 + 1 < D then crossed3 (insert c U) v (v.1, v.2 + 1) else 0) -
         (if v.2 + 1 < D then crossed3 U v (v.1, v.2 + 1) else 0))) % 2 =
        ((if c.2 + 1 < D then (1 : ℤ) else 0) + (if 0 < c.2 then 1 else 0)) % 2 := by
      rw [sum_mod2]
      have hpt : ∀ v ∈ Finset.range D ×ˢ Finset.range D,
          ((if v.2 + 1 < D then crossed3 (insert c U) v (v.1, v.2 + 1) else 0) -
           (if v.2 + 1 < D then crossed3 U v (v.1, v.2 + 1) else 0)) % 2 =
          (if v = c ∧ c.2 + 1 < D then (1 : ℤ) else 0) +
          (if v = (c.1, c.2 - 1) ∧ 0 < c.2 then (1 : ℤ) else 0) := by
        intro v _
        by_cases hlt : v.2 + 1 < D
        · simp only [hlt, ↓reduceIte]
          have hne : v ≠ (v.1, v.2 + 1) := by intro h; have := congrArg Prod.snd h; omega
          rw [hflip v (v.1, v.2 + 1) hne]
          by_cases h1 : v = c
          · subst h1
            have h2 : ¬(v = (v.1, v.2 - 1) ∧ 0 < v.2) := by
              rintro ⟨he, hpos⟩; have := congrArg Prod.snd he; omega
            simp [hlt, h2]
          · have h3 : ((v.1, v.2 + 1) = c) ↔ (v = (c.1, c.2 - 1) ∧ 0 < c.2) := by
              constructor
              · intro he; cases v; cases c; simp at he; refine ⟨?_, by omega⟩; ext <;> simp <;> omega
              · rintro ⟨he, hpos⟩; rw [he]; ext <;> simp <;> omega
            by_cases h4 : (v.1, v.2 + 1) = c
            · have h4' := h3.mp h4
              rw [if_pos (Or.inr h4), if_neg (fun hx => h1 hx.1), if_pos h4', zero_add]
            · have h4' : ¬(v = (c.1, c.2 - 1) ∧ 0 < c.2) := fun hx => h4 (h3.mpr hx)
              rw [if_neg (by tauto), if_neg (fun hx => h1 hx.1), if_neg h4', add_zero]
        · simp only [hlt, ↓reduceIte, sub_self, Int.zero_emod]
          have h1 : ¬(v = c ∧ c.2 + 1 < D) := by rintro ⟨rfl, hc2⟩; exact hlt hc2
          have h2 : ¬(v = (c.1, c.2 - 1) ∧ 0 < c.2) := by
            rintro ⟨rfl, hpos⟩; apply hlt; simp; omega
          simp [h1, h2]
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
      have hs1 : (∑ v ∈ Finset.range D ×ˢ Finset.range D,
          if v = c ∧ c.2 + 1 < D then (1 : ℤ) else 0) = if c.2 + 1 < D then 1 else 0 := by
        by_cases h : c.2 + 1 < D
        · simp [h, Finset.mem_product, Finset.mem_range, hc.1, hc.2]
        · simp [h]
      have hs2 : (∑ v ∈ Finset.range D ×ˢ Finset.range D,
          if v = (c.1, c.2 - 1) ∧ 0 < c.2 then (1 : ℤ) else 0) = if 0 < c.2 then 1 else 0 := by
        by_cases h : 0 < c.2
        · have hmem : (c.1, c.2 - 1) ∈ Finset.range D ×ˢ Finset.range D := by
            simp [Finset.mem_product, Finset.mem_range]; omega
          simp [h, hmem]
        · simp [h]
      rw [hs1, hs2]
    have hrim_one : ∀ (e : Fin 4) (f : ℕ → ℕ × ℕ) (P : Prop) [Decidable P] (idx : ℕ),
        (∀ i < D, f i = c ↔ (i = idx ∧ P)) → (P → idx < D) →
        (∑ i ∈ Finset.range D,
          ((if f i ∈ insert c U then sign e i else 0) -
           (if f i ∈ U then sign e i else 0))) % 2 = (if P then (1 : ℤ) else 0) % 2 := by
      intro e f P _ idx hiff hidx
      rw [sum_mod2]
      have hpt : ∀ i ∈ Finset.range D,
          ((if f i ∈ insert c U then sign e i else 0) -
           (if f i ∈ U then sign e i else 0)) % 2 =
          if i = idx ∧ P then 1 else 0 := by
        intro i hi
        rw [Finset.mem_range] at hi
        by_cases hfi : f i = c
        · have h1 := (hiff i hi).mp hfi
          have hs := hsign e i hi
          rw [hfi, if_pos (Finset.mem_insert_self c U), if_neg hcU, sub_zero, if_pos h1]
          rcases hs with h | h <;> rw [h] <;> decide
        · have h1 : ¬(i = idx ∧ P) := fun hx => hfi ((hiff i hi).mpr hx)
          simp [Finset.mem_insert, hfi, h1]
      rw [Finset.sum_congr rfl hpt]
      by_cases hP : P
      · simp [hP, Finset.mem_range, hidx hP]
      · simp [hP]
    have hr0 := hrim_one 0 (fun i => (i, 0)) (c.2 = 0) c.1
      (fun i _ => by cases c; simp; tauto) (fun _ => hc.1)
    have hr1 := hrim_one 1 (fun i => (D - 1, i)) (c.1 = D - 1) c.2
      (fun i _ => by cases c; simp; tauto) (fun _ => hc.2)
    have hr2 := hrim_one 2 (fun i => (i, D - 1)) (c.2 = D - 1) c.1
      (fun i _ => by cases c; simp; tauto) (fun _ => hc.1)
    have hr3 := hrim_one 3 (fun i => (0, i)) (c.1 = 0) c.2
      (fun i _ => by cases c; simp; tauto) (fun _ => hc.2)
    have hsplit : charge3 D sign (insert c U) - charge3 D sign U =
        (∑ v ∈ Finset.range D ×ˢ Finset.range D,
          ((if v.1 + 1 < D then crossed3 (insert c U) v (v.1 + 1, v.2) else 0) -
           (if v.1 + 1 < D then crossed3 U v (v.1 + 1, v.2) else 0))) +
        (∑ v ∈ Finset.range D ×ˢ Finset.range D,
          ((if v.2 + 1 < D then crossed3 (insert c U) v (v.1, v.2 + 1) else 0) -
           (if v.2 + 1 < D then crossed3 U v (v.1, v.2 + 1) else 0))) +
        (∑ i ∈ Finset.range D,
          ((if (i, 0) ∈ insert c U then sign 0 i else 0) - (if (i, 0) ∈ U then sign 0 i else 0))) +
        (∑ i ∈ Finset.range D,
          ((if (D - 1, i) ∈ insert c U then sign 1 i else 0) - (if (D - 1, i) ∈ U then sign 1 i else 0))) +
        (∑ i ∈ Finset.range D,
          ((if (i, D - 1) ∈ insert c U then sign 2 i else 0) - (if (i, D - 1) ∈ U then sign 2 i else 0))) +
        (∑ i ∈ Finset.range D,
          ((if (0, i) ∈ insert c U then sign 3 i else 0) - (if (0, i) ∈ U then sign 3 i else 0))) := by
      unfold charge3
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    rw [hsplit]
    have hx1 : (if c.1 + 1 < D then (1 : ℤ) else 0) + (if c.1 = D - 1 then 1 else 0) = 1 := by
      split_ifs <;> omega
    have hx2 : (if 0 < c.1 then (1 : ℤ) else 0) + (if c.1 = 0 then 1 else 0) = 1 := by
      split_ifs <;> omega
    have hy1 : (if c.2 + 1 < D then (1 : ℤ) else 0) + (if c.2 = D - 1 then 1 else 0) = 1 := by
      split_ifs <;> omega
    have hy2 : (if 0 < c.2 then (1 : ℤ) else 0) + (if c.2 = 0 then 1 else 0) = 1 := by
      split_ifs <;> omega
    omega

lemma rimK_props' (D k : ℕ) (hD : 0 < D) (hk : 0 < k) (sign : Fin 4 → ℕ → ℤ)
    (hsign_pm : ∀ e i, sign e i = 1 ∨ sign e i = -1)
    (h3tot : (3 : ℤ) ∣ (k : ℤ) * ∑ i ∈ Finset.range D, (sign 0 i + sign 1 i + sign 2 i + sign 3 i)) :
    let rk := rimK D k 0 sign
    let d := k * D
    (∀ i < d, rk i 0 ≠ rk (i + 1) 0 ∧ rk i d ≠ rk (i + 1) d ∧
      rk 0 i ≠ rk 0 (i + 1) ∧ rk d i ≠ rk d (i + 1)) ∧
    rk 0 0 = 0 ∧
    (∀ e i, i < d → rimSteps3 rk d e i = sign e (i / k)) ∧
    around3 rk 0 0 d = (k : ℤ) * ∑ i ∈ Finset.range D, (sign 0 i + sign 1 i + sign 2 i + sign 3 i) := by
  intro rk d
  have hd : 0 < d := Nat.mul_pos hk hD
  have hcorner : rgtSum D k sign d - topSum D k sign d =
      (k : ℤ) * ∑ i ∈ Finset.range D, (sign 0 i + sign 1 i + sign 2 i + sign 3 i) := by
    unfold rgtSum botSum topSum lftSum
    simp only [Finset.sum_neg_distrib, d]
    rw [sum_div_k D k hk (sign 0), sum_div_k D k hk (sign 1),
        sum_div_k D k hk (sign 2), sum_div_k D k hk (sign 3)]
    simp only [Finset.sum_add_distrib]
    ring
  have hcorner_mod : (((0 : Fin 3).val : ℤ) + rgtSum D k sign d) % 3 =
      (((0 : Fin 3).val : ℤ) + topSum D k sign d) % 3 := by
    rcases h3tot with ⟨q, hq⟩
    have hdiff : (((0 : Fin 3).val : ℤ) + rgtSum D k sign d) =
        (((0 : Fin 3).val : ℤ) + topSum D k sign d) + 3 * q := by
      rw [hq] at hcorner; linarith
    rw [hdiff]
    omega
  have hbot : ∀ i, rk i 0 = toFin3 (((0 : Fin 3).val : ℤ) + botSum k sign i) := fun i => by
    simp [rk, rimK]
  have hrgt : ∀ i, rk d i = toFin3 (((0 : Fin 3).val : ℤ) + rgtSum D k sign i) := fun i => by
    by_cases hi : i = 0
    · subst hi; simp [rk, rimK, rgtSum, d]
    · simp [rk, rimK, hi, d]
  have hlft : ∀ i, rk 0 i = toFin3 (((0 : Fin 3).val : ℤ) + lftSum k sign i) := fun i => by
    by_cases hi : i = 0
    · subst hi; simp [rk, rimK, botSum, lftSum]
    · have h0d : (0 : ℕ) ≠ k * D := Nat.ne_of_lt hd
      simp [rk, rimK, hi, h0d]
  have htop : ∀ i, rk i d = toFin3 (((0 : Fin 3).val : ℤ) + topSum D k sign i) := fun i => by
    have hd0 : k * D ≠ 0 := Nat.ne_of_gt hd
    by_cases hi : i = k * D
    · subst hi
      simp only [rk, rimK, d, hd0, ↓reduceIte]
      exact toFin3_eq_of_mod _ _ hcorner_mod
    · by_cases hi0 : i = 0
      · subst hi0
        have h0d : (0 : ℕ) ≠ k * D := Nat.ne_of_lt hd
        simp [rk, rimK, d, hd0, h0d, topSum]
      · simp [rk, rimK, d, hd0, hi, hi0]
  have hdx0 : ∀ i < d, rk i 0 ≠ rk (i + 1) 0 ∧ dx3 rk i 0 = sign 0 (i / k) := by
    intro i _
    rw [hbot i, hbot (i + 1)]
    have heq : (((0 : Fin 3).val : ℤ)) + botSum k sign (i + 1) =
        (((0 : Fin 3).val : ℤ) + botSum k sign i) + sign 0 (i / k) := by
      unfold botSum; rw [Finset.sum_range_succ]; ring
    rw [heq]
    refine ⟨toFin3_ne _ _ (hsign_pm 0 (i / k)), ?_⟩
    unfold dx3; rw [hbot i, hbot (i + 1), heq]
    exact step3_toFin3 _ _ (hsign_pm 0 (i / k))
  have hdyd : ∀ i < d, rk d i ≠ rk d (i + 1) ∧ dy3 rk d i = sign 1 (i / k) := by
    intro i _
    rw [hrgt i, hrgt (i + 1)]
    have heq : (((0 : Fin 3).val : ℤ)) + rgtSum D k sign (i + 1) =
        (((0 : Fin 3).val : ℤ) + rgtSum D k sign i) + sign 1 (i / k) := by
      unfold rgtSum; rw [Finset.sum_range_succ]; ring
    rw [heq]
    refine ⟨toFin3_ne _ _ (hsign_pm 1 (i / k)), ?_⟩
    unfold dy3; rw [hrgt i, hrgt (i + 1), heq]
    exact step3_toFin3 _ _ (hsign_pm 1 (i / k))
  have hdxd : ∀ i < d, rk i d ≠ rk (i + 1) d ∧ dx3 rk i d = -(sign 2 (i / k)) := by
    intro i _
    have hpm : -(sign 2 (i / k)) = 1 ∨ -(sign 2 (i / k)) = -1 := by
      rcases hsign_pm 2 (i / k) with h | h <;> omega
    rw [htop i, htop (i + 1)]
    have heq : (((0 : Fin 3).val : ℤ)) + topSum D k sign (i + 1) =
        (((0 : Fin 3).val : ℤ) + topSum D k sign i) + -(sign 2 (i / k)) := by
      unfold topSum; rw [Finset.sum_range_succ]; ring
    rw [heq]
    refine ⟨toFin3_ne _ _ hpm, ?_⟩
    unfold dx3; rw [htop i, htop (i + 1), heq]
    exact step3_toFin3 _ _ hpm
  have hdy0 : ∀ i < d, rk 0 i ≠ rk 0 (i + 1) ∧ dy3 rk 0 i = -(sign 3 (i / k)) := by
    intro i _
    have hpm : -(sign 3 (i / k)) = 1 ∨ -(sign 3 (i / k)) = -1 := by
      rcases hsign_pm 3 (i / k) with h | h <;> omega
    rw [hlft i, hlft (i + 1)]
    have heq : (((0 : Fin 3).val : ℤ)) + lftSum k sign (i + 1) =
        (((0 : Fin 3).val : ℤ) + lftSum k sign i) + -(sign 3 (i / k)) := by
      unfold lftSum; rw [Finset.sum_range_succ]; ring
    rw [heq]
    refine ⟨toFin3_ne _ _ hpm, ?_⟩
    unfold dy3; rw [hlft i, hlft (i + 1), heq]
    exact step3_toFin3 _ _ hpm
  refine ⟨fun i hi => ⟨(hdx0 i hi).1, (hdxd i hi).1, (hdy0 i hi).1, (hdyd i hi).1⟩, ?_, ?_, ?_⟩
  · rw [hbot 0]; ext; simp [toFin3, botSum]
  · intro e i hi
    fin_cases e
    · change rimSteps3 rk d 0 i = sign 0 (i / k); rw [rimSteps3_0]; exact (hdx0 i hi).2
    · change rimSteps3 rk d 1 i = sign 1 (i / k); rw [rimSteps3_1]; exact (hdyd i hi).2
    · change rimSteps3 rk d 2 i = sign 2 (i / k); rw [rimSteps3_2, (hdxd i hi).2]; ring
    · change rimSteps3 rk d 3 i = sign 3 (i / k); rw [rimSteps3_3, (hdy0 i hi).2]; ring
  · have har : around3 rk 0 0 d =
        ∑ i ∈ Finset.range d, (sign 0 (i / k) + sign 1 (i / k) + sign 2 (i / k) + sign 3 (i / k)) := by
      unfold around3
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      simp only [Nat.zero_add]
      rw [(hdx0 i hi).2, (hdyd i hi).2, (hdxd i hi).2, (hdy0 i hi).2]
      ring
    rw [har]
    simp only [Finset.sum_add_distrib, d]
    rw [sum_div_k D k hk (sign 0), sum_div_k D k hk (sign 1),
        sum_div_k D k hk (sign 2), sum_div_k D k hk (sign 3)]
    ring

end PEqualNP.Outside.L_lib_2233

namespace PEqualNP.Outside.L_lib_2233
open Finset

section Poly
variable {α : Type*} [DecidableEq α]

def SubmodOn (G : Finset α) (h : Finset α → ℤ) : Prop :=
  ∀ X ⊆ G, ∀ Y ⊆ G, h (X ∪ Y) + h (X ∩ Y) ≤ h X + h Y

lemma slice_submod (G : Finset α) (e : α) (he : e ∉ G) (h : Finset α → ℤ)
    (hs : SubmodOn (insert e G) h) (c : ℤ) :
    SubmodOn G (fun X => min (h X) (h (insert e X) - c)) := by
  intro X hX Y hY
  have hXe : e ∉ X := fun h => he (hX h)
  have hYe : e ∉ Y := fun h => he (hY h)
  have hXG : X ⊆ insert e G := hX.trans (subset_insert _ _)
  have hYG : Y ⊆ insert e G := hY.trans (subset_insert _ _)
  have hXG' : insert e X ⊆ insert e G := insert_subset_insert e hX
  have hYG' : insert e Y ⊆ insert e G := insert_subset_insert e hY
  have h1 := hs X hXG Y hYG
  have h2 := hs (insert e X) hXG' (insert e Y) hYG'
  have h3 := hs X hXG (insert e Y) hYG'
  have h4 := hs (insert e X) hXG' Y hYG
  have e1 : X ∪ insert e Y = insert e (X ∪ Y) := by
    ext a; simp only [mem_union, mem_insert]; tauto
  have e2 : X ∩ insert e Y = X ∩ Y := by
    ext a; simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · subst h2; exact absurd h1 hXe
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr h2⟩
  have e3 : insert e X ∪ insert e Y = insert e (X ∪ Y) := by
    ext a; simp only [mem_union, mem_insert]; tauto
  have e4 : insert e X ∩ insert e Y = insert e (X ∩ Y) := by
    ext a; simp only [mem_inter, mem_insert]; tauto
  have e5 : insert e X ∪ Y = insert e (X ∪ Y) := by
    ext a; simp only [mem_union, mem_insert]; tauto
  have e6 : insert e X ∩ Y = X ∩ Y := by
    ext a; simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨p1 | p1, p2⟩
      · subst p1; exact absurd p2 hYe
      · exact ⟨p1, p2⟩
    · rintro ⟨p1, p2⟩; exact ⟨Or.inr p1, p2⟩
  rw [e1, e2] at h3
  rw [e3, e4] at h2
  rw [e5, e6] at h4
  simp only
  omega

theorem inter_thm : ∀ (G : Finset α) (h g : Finset α → ℤ), SubmodOn G h → SubmodOn G g →
    h ∅ = 0 → g ∅ = 0 → h G = g G → (∀ S ⊆ G, h G ≤ h S + g (G \ S)) →
    ∃ x : α → ℤ, (∀ S ⊆ G, ∑ i ∈ S, x i ≤ h S ∧ ∑ i ∈ S, x i ≤ g S) ∧
      ∑ i ∈ G, x i = h G := by
  intro G
  induction G using Finset.induction_on with
  | empty =>
    intro h g _ _ h0 g0 _ _
    refine ⟨0, ?_, ?_⟩
    · intro S hS
      rw [subset_empty] at hS
      subst hS
      simp [h0, g0]
    · simp [h0]
  | @insert e G he ih =>
    intro h g hh hg h0 g0 hG hC
    let fL : Finset α → ℤ := fun S => h (insert e G) - h S - g (G \ S)
    let c : ℤ := (G.powerset).sup' ⟨∅, empty_mem_powerset G⟩ fL
    have hcL : ∀ S ⊆ G, fL S ≤ c := fun S hS => Finset.le_sup' fL (mem_powerset.2 hS)
    have hLU : ∀ S ⊆ G, ∀ T ⊆ G,
        fL S ≤ h (insert e T) + g (insert e G \ T) - h (insert e G) := by
      intro S hS T hT
      have hSe : e ∉ S := fun h => he (hS h)
      have hTe : e ∉ T := fun h => he (hT h)
      have hsub1 := hh S (hS.trans (subset_insert _ _)) (insert e T) (insert_subset_insert e hT)
      have hGS : G \ S ⊆ insert e G := sdiff_subset.trans (subset_insert _ _)
      have hGT : insert e G \ T ⊆ insert e G := sdiff_subset
      have hsub2 := hg (G \ S) hGS (insert e G \ T) hGT
      have u1 : S ∪ insert e T = insert e (S ∪ T) := by
        ext a; simp only [mem_union, mem_insert]; tauto
      have u2 : S ∩ insert e T = S ∩ T := by
        ext a; simp only [mem_inter, mem_insert]
        constructor
        · rintro ⟨h1, h2 | h2⟩
          · subst h2; exact absurd h1 hSe
          · exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr h2⟩
      have u3 : (G \ S) ∪ (insert e G \ T) = insert e G \ (S ∩ T) := by
        ext a; simp only [mem_union, mem_sdiff, mem_insert, mem_inter]
        by_cases ha : a = e
        · subst ha; simp [hSe, hTe, he]
        · simp only [ha, false_or]; tauto
      have u4 : (G \ S) ∩ (insert e G \ T) = insert e G \ insert e (S ∪ T) := by
        ext a; simp only [mem_union, mem_sdiff, mem_insert, mem_inter]
        by_cases ha : a = e
        · subst ha; simp [he]
        · simp only [ha, false_or]; tauto
      rw [u1, u2] at hsub1
      rw [u3, u4] at hsub2
      have hc1 := hC (insert e (S ∪ T)) (insert_subset_insert e (union_subset hS hT))
      have hc2 := hC (S ∩ T) ((inter_subset_left).trans (hS.trans (subset_insert _ _)))
      simp only [fL]
      linarith
    have hcU : ∀ T ⊆ G, c ≤ h (insert e T) + g (insert e G \ T) - h (insert e G) := by
      intro T hT
      apply Finset.sup'_le
      intro S hS
      exact hLU S (mem_powerset.1 hS) T hT
    let h' : Finset α → ℤ := fun X => min (h X) (h (insert e X) - c)
    let g' : Finset α → ℤ := fun X => min (g X) (g (insert e X) - c)
    have hcLG := hcL G (Subset.refl _)
    have hcL0 := hcL ∅ (empty_subset _)
    have hcU0 := hcU ∅ (empty_subset _)
    have hcUG := hcU G (Subset.refl _)
    simp only [fL, sdiff_self, bot_eq_empty, sdiff_empty] at hcLG hcL0 hcU0 hcUG
    have hins : insert e G \ G = {e} := by
      ext a; simp only [mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact h1
        · exact absurd h1 h2
      · rintro rfl; exact ⟨Or.inl rfl, he⟩
    rw [hins] at hcUG
    have hie : insert e (∅ : Finset α) = {e} := rfl
    rw [hie] at hcU0
    have h'0 : h' ∅ = 0 := by simp only [h', hie]; omega
    have g'0 : g' ∅ = 0 := by simp only [g', hie]; omega
    have hG' : h' G = g' G := by simp only [h', g']; omega
    have hC' : ∀ S ⊆ G, h' G ≤ h' S + g' (G \ S) := by
      intro S hS
      have hSe : e ∉ S := fun h => he (hS h)
      have i1 := hcL S hS
      have i2 := hC S (hS.trans (subset_insert _ _))
      have i3 := hC (insert e S) (insert_subset_insert e hS)
      have i4 := hcU S hS
      have v1 : insert e G \ S = insert e (G \ S) := by
        ext a; simp only [mem_sdiff, mem_insert]
        by_cases ha : a = e
        · subst ha; simp [hSe]
        · simp only [ha, false_or]
      have v2 : insert e G \ insert e S = G \ S := by
        ext a; simp only [mem_sdiff, mem_insert]
        by_cases ha : a = e
        · subst ha; simp [he]
        · simp only [ha, false_or]
      rw [v1] at i2 i4
      rw [v2] at i3
      simp only [fL] at i1
      simp only [h', g']
      omega
    obtain ⟨x', hx', hx'G⟩ := ih h' g'
      (slice_submod G e he h hh c) (slice_submod G e he g hg c) h'0 g'0 hG' hC'
    refine ⟨fun i => if i = e then c else x' i, ?_, ?_⟩
    · intro S hS
      by_cases heS : e ∈ S
      · have hsub : S.erase e ⊆ G := by
          intro a ha
          have ha' := mem_erase.1 ha
          rcases mem_insert.1 (hS ha'.2) with h1 | h1
          · exact absurd h1 ha'.1
          · exact h1
        rw [← Finset.add_sum_erase S _ heS]
        have hsum : ∑ i ∈ S.erase e, (if i = e then c else x' i) = ∑ i ∈ S.erase e, x' i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [if_neg (mem_erase.1 hi).1]
        rw [hsum, if_pos rfl]
        obtain ⟨b1, b2⟩ := hx' (S.erase e) hsub
        have hins2 : insert e (S.erase e) = S := insert_erase heS
        simp only [h', g', hins2] at b1 b2
        constructor <;> omega
      · have hsub : S ⊆ G := by
          intro a ha
          rcases mem_insert.1 (hS ha) with h1 | h1
          · subst h1; exact absurd ha heS
          · exact h1
        have hsum : ∑ i ∈ S, (if i = e then c else x' i) = ∑ i ∈ S, x' i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [if_neg]
          rintro rfl; exact heS hi
        rw [hsum]
        obtain ⟨b1, b2⟩ := hx' S hsub
        simp only [h', g'] at b1 b2
        constructor <;> omega
    · rw [Finset.sum_insert he, if_pos rfl]
      have hsum : ∑ i ∈ G, (if i = e then c else x' i) = ∑ i ∈ G, x' i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [if_neg]
        rintro rfl; exact he hi
      rw [hsum, hx'G]
      simp only [h']
      omega

variable [Fintype α]

theorem sum_thm (h1 h2 : Finset α → ℤ) (hs1 : SubmodOn univ h1) (hs2 : SubmodOn univ h2)
    (h10 : h1 ∅ = 0) (h20 : h2 ∅ = 0) (w : α → ℤ)
    (hw : ∀ S, ∑ i ∈ S, w i ≤ h1 S + h2 S) (hwU : ∑ i, w i = h1 univ + h2 univ) :
    ∃ x : α → ℤ, (∀ S, ∑ i ∈ S, x i ≤ h1 S) ∧ ∑ i, x i = h1 univ ∧
      (∀ S, ∑ i ∈ S, (w i - x i) ≤ h2 S) := by
  let g : Finset α → ℤ := fun T => ∑ i ∈ T, w i - h2 univ + h2 (univ \ T)
  have hgs : SubmodOn univ g := by
    intro X _ Y _
    have hs := hs2 (univ \ X) (subset_univ _) (univ \ Y) (subset_univ _)
    have e1 : (univ \ X) ∪ (univ \ Y) = univ \ (X ∩ Y) := by
      ext a; simp only [mem_union, mem_sdiff, mem_univ, true_and, mem_inter]; tauto
    have e2 : (univ \ X) ∩ (univ \ Y) = univ \ (X ∪ Y) := by
      ext a; simp only [mem_inter, mem_sdiff, mem_univ, true_and, mem_union]; tauto
    rw [e1, e2] at hs
    have hm := Finset.sum_union_inter (s₁ := X) (s₂ := Y) (f := w)
    simp only [g]
    linarith
  have hg0 : g ∅ = 0 := by simp [g]
  have hgU : h1 univ = g univ := by simp only [g, sdiff_self, bot_eq_empty, h20]; linarith
  have hC : ∀ S ⊆ (univ : Finset α), h1 univ ≤ h1 S + g (univ \ S) := by
    intro S _
    have hcomp : univ \ (univ \ S) = S := by
      ext a; simp
    have hsd := Finset.sum_sdiff (s₁ := S) (s₂ := univ) (f := w) (subset_univ S)
    simp only [g, hcomp]
    have := hw S
    linarith
  obtain ⟨x, hx, hxU⟩ := inter_thm univ h1 g hs1 hgs h10 hg0 hgU hC
  refine ⟨x, fun S => (hx S (subset_univ S)).1, hxU, ?_⟩
  intro S
  have h3 := (hx (univ \ S) (subset_univ _)).2
  have hcomp : univ \ (univ \ S) = S := by ext a; simp
  simp only [g, hcomp] at h3
  have hsd1 := Finset.sum_sdiff (s₁ := S) (s₂ := univ) (f := w) (subset_univ S)
  have hsd2 := Finset.sum_sdiff (s₁ := S) (s₂ := univ) (f := x) (subset_univ S)
  rw [Finset.sum_sub_distrib]
  linarith

lemma submod_smul (h : Finset α → ℤ) (hs : SubmodOn univ h) (m : ℕ) :
    SubmodOn univ (fun S => (m : ℤ) * h S) := by
  intro X hX Y hY
  have := hs X hX Y hY
  have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  simp only
  nlinarith

theorem idp (h : Finset α → ℤ) (hs : SubmodOn univ h) (h0 : h ∅ = 0) :
    ∀ (m : ℕ) (w : α → ℤ), (∀ S, ∑ i ∈ S, w i ≤ (m : ℤ) * h S) →
      ∑ i, w i = (m : ℤ) * h univ →
      ∃ u : Fin m → α → ℤ, (∀ j S, ∑ i ∈ S, u j i ≤ h S) ∧ (∀ j, ∑ i, u j i = h univ) ∧
        ∀ i, w i = ∑ j, u j i := by
  intro m
  induction m with
  | zero =>
    intro w hw hwU
    refine ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, ?_⟩
    intro i
    rw [Fin.sum_univ_zero]
    have h1 := hw {i}
    have h2 := hw (univ.erase i)
    have h3 := Finset.add_sum_erase (s := univ) (f := w) (mem_univ i)
    simp only [Nat.cast_zero, zero_mul, sum_singleton] at h1 h2 hwU
    linarith
  | succ m ih =>
    intro w hw hwU
    obtain ⟨x, hx, hxU, hrest⟩ := sum_thm h (fun S => (m : ℤ) * h S) hs (submod_smul h hs m)
      h0 (by simp [h0]) w (fun S => by have := hw S; push_cast at this; linarith)
      (by rw [hwU]; push_cast; ring)
    obtain ⟨u', hu', hu'U, hu'sum⟩ := ih (fun i => w i - x i) hrest
      (by rw [Finset.sum_sub_distrib, hwU, hxU]; push_cast; ring)
    refine ⟨Fin.cons x u', ?_, ?_, ?_⟩
    · intro j S
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hx S
      · simpa using hu' j S
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hxU
      · simpa using hu'U j
    · intro i
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have := hu'sum i
      linarith

end Poly

section Dav
open MvPolynomial

lemma zmod3_sq (a : ZMod 3) (ha : a ≠ 0) : a ^ 2 = 1 := by
  revert a; decide

theorem davenport3 {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (q0 : α) (u : ι → α → ℤ) (c : ℤ) (hc : ∀ j, ∑ q, u j q = c)
    (hcard : 2 * Fintype.card α < Fintype.card ι) :
    ∃ J : Finset ι, J.Nonempty ∧ (3 : ℤ) ∣ (J.card : ℤ) ∧ ∀ q, (3 : ℤ) ∣ ∑ j ∈ J, u j q := by
  classical
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let f : α → MvPolynomial ι (ZMod 3) := fun q =>
    if q = q0 then ∑ j, X j ^ 2 else ∑ j, C ((u j q : ℤ) : ZMod 3) * X j ^ 2
  have hdeg : ∀ q, (f q).totalDegree ≤ 2 := by
    intro q
    simp only [f]
    split_ifs
    · refine (totalDegree_finsetSum _ _).trans ?_
      refine Finset.sup_le fun j _ => ?_
      exact (totalDegree_X_pow _ _).le
    · refine (totalDegree_finsetSum _ _).trans ?_
      refine Finset.sup_le fun j _ => ?_
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_X_pow _ _).le
  have hsum : (∑ q, (f q).totalDegree) < Fintype.card ι := by
    calc (∑ q, (f q).totalDegree) ≤ ∑ _q : α, 2 := Finset.sum_le_sum fun q _ => hdeg q
      _ = 2 * Fintype.card α := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ < Fintype.card ι := hcard
  have hdvd := char_dvd_card_solutions_of_fintype_sum_lt 3 hsum
  let x0 : { x : ι → ZMod 3 // ∀ q, eval x (f q) = 0 } := ⟨0, by
    intro q; simp only [f]; split_ifs <;> simp⟩
  have hpos : 0 < Fintype.card { x : ι → ZMod 3 // ∀ q, eval x (f q) = 0 } :=
    Fintype.card_pos_iff.2 ⟨x0⟩
  have h1 : 1 < Fintype.card { x : ι → ZMod 3 // ∀ q, eval x (f q) = 0 } := by
    rcases hdvd with ⟨t, ht⟩
    omega
  obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card h1 x0
  let J := univ.filter (fun j => x.1 j ≠ 0)
  have hJne : J.Nonempty := by
    by_contra hJ
    apply hx
    apply Subtype.ext
    funext j
    by_contra hj
    exact hJ ⟨j, by simp only [J, mem_filter, mem_univ, true_and]; exact hj⟩
  have hev : ∀ (a : ι → ZMod 3),
      (∑ j, a j * x.1 j ^ 2) = ∑ j ∈ J, a j := by
    intro a
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun j => x.1 j ≠ 0)]
    have h2 : ∑ j ∈ univ.filter (fun j => ¬ x.1 j ≠ 0), a j * x.1 j ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp only [mem_filter, ne_eq, not_not] at hj
      simp [hj.2]
    rw [h2, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [J, mem_filter] at hj
    rw [zmod3_sq _ hj.2, mul_one]
  have hq : ∀ q, q ≠ q0 → (3 : ℤ) ∣ ∑ j ∈ J, u j q := by
    intro q hq
    have := x.2 q
    simp only [f, if_neg hq, map_sum, map_mul, eval_C, map_pow, eval_X] at this
    rw [hev (fun j => ((u j q : ℤ) : ZMod 3))] at this
    have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd (∑ j ∈ J, u j q) 3).1 (by push_cast; exact this)
    exact_mod_cast h3
  have hJc : (3 : ℤ) ∣ (J.card : ℤ) := by
    have := x.2 q0
    simp only [f, if_pos rfl, map_sum, map_pow, eval_X] at this
    have h3 := hev (fun _ => 1)
    simp only [one_mul] at h3
    rw [h3] at this
    have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd (J.card : ℤ) 3).1 (by push_cast; simpa using this)
    exact_mod_cast h4
  refine ⟨J, hJne, hJc, ?_⟩
  intro q
  by_cases hq0 : q = q0
  · subst hq0
    have hrel : ∑ j ∈ J, u j q = (J.card : ℤ) * c - ∑ r ∈ univ.erase q, ∑ j ∈ J, u j r := by
      have : ∀ j, u j q = c - ∑ r ∈ univ.erase q, u j r := by
        intro j
        have h := Finset.add_sum_erase (s := univ) (f := u j) (mem_univ q)
        rw [hc j] at h
        linarith
      rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, Finset.sum_comm]
    rw [hrel]
    apply dvd_sub (dvd_mul_of_dvd_left hJc c)
    apply Finset.dvd_sum
    intro r hr
    exact hq r (mem_erase.1 hr).1
  · exact hq q hq0

end Dav

section Main
open Finset

theorem core_main {F : Type*} [Fintype F] [DecidableEq F] (q0 : F) (total : ℤ)
    (A B : Finset F → ℤ)
    (hAB : ∀ S, A S = 2 * B S) (hBsub : ∀ X Y, B (X ∪ Y) + B (X ∩ Y) ≤ B X + B Y)
    (hA0' : A ∅ ≤ 0) (hAu' : A univ ≤ total)
    (realises : ℕ → (F → ℤ) → Prop)
    (hreal : ∀ k > 0, ∀ z, realises k z ↔
      6 * (∑ h, z h) = (k : ℤ) * total ∧ ∀ S : Finset F, 6 * (∑ h ∈ S, z h) ≤ (k : ℤ) * A S)
    (k : ℕ) (hk : 2 * Fintype.card F - 2 ≤ k) (hk0 : 0 < k) (z : F → ℤ) :
    realises (k + 3) z ↔ ∃ u v, realises k u ∧ realises 3 v ∧ ∀ i, z i = u i + v i := by
  constructor
  · intro hz
    obtain ⟨h6, hS⟩ := (hreal (k + 3) (by omega) z).1 hz
    have hkc : ((k + 3 : ℕ) : ℤ) = (k : ℤ) + 3 := by push_cast; ring
    rw [hkc] at h6 hS
    have hkpos : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk0
    have hA0 : A ∅ = 0 := by
      have h1 := hS ∅
      simp only [sum_empty, mul_zero] at h1
      nlinarith
    have hB0 : B ∅ = 0 := by have := hAB ∅; omega
    have hAu : A univ = total := by
      have h1 := hS univ
      nlinarith

    have hw : ∀ S, ∑ i ∈ S, 3 * z i ≤ ((k + 3 : ℕ) : ℤ) * B S := by
      intro S
      have h1 := hS S
      rw [hAB S, ← Finset.mul_sum] at *
      push_cast
      nlinarith
    have hwU : ∑ i, 3 * z i = ((k + 3 : ℕ) : ℤ) * B univ := by
      rw [← Finset.mul_sum]; push_cast
      have := hAB univ
      nlinarith
    have hBs : SubmodOn univ B := fun X _ Y _ => hBsub X Y
    obtain ⟨u, hu, huU, husum⟩ := idp B hBs hB0 (k + 3) (fun i => 3 * z i) hw hwU
    have hcard : 2 * Fintype.card F < Fintype.card (Fin (k + 3)) := by
      rw [Fintype.card_fin]; omega
    obtain ⟨J, hJne, hJ3, hJq⟩ := davenport3 q0 u (B univ) huU hcard
    have hJ3' : 3 ∣ J.card := by exact_mod_cast hJ3
    obtain ⟨a, ha⟩ := hJ3'
    have hapos : 1 ≤ a := by
      have := hJne.card_pos; omega
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    let y : F → ℤ := fun q => (∑ j ∈ J, u j q) / 3
    have hy3 : ∀ q, 3 * y q = ∑ j ∈ J, u j q := by
      intro q; exact Int.mul_ediv_cancel' (hJq q)
    have hJS : ∀ S, ∑ j ∈ J, ∑ i ∈ S, u j i ≤ (J.card : ℤ) * B S := by
      intro S
      calc ∑ j ∈ J, ∑ i ∈ S, u j i ≤ ∑ _j ∈ J, B S := Finset.sum_le_sum fun j _ => hu j S
        _ = (J.card : ℤ) * B S := by rw [Finset.sum_const, nsmul_eq_mul]
    have hJcS : ∀ S, ∑ j ∈ Jᶜ, ∑ i ∈ S, u j i ≤ (Jᶜ.card : ℤ) * B S := by
      intro S
      calc ∑ j ∈ Jᶜ, ∑ i ∈ S, u j i ≤ ∑ _j ∈ Jᶜ, B S := Finset.sum_le_sum fun j _ => hu j S
        _ = (Jᶜ.card : ℤ) * B S := by rw [Finset.sum_const, nsmul_eq_mul]
    have hJcc : (Jᶜ.card : ℤ) = (k : ℤ) + 3 - 3 * ((a' : ℤ) + 1) := by
      rw [Finset.card_compl, Fintype.card_fin]
      have : J.card ≤ k + 3 := by
        have := Finset.card_le_univ J; rwa [Fintype.card_fin] at this
      rw [ha] at this
      rw [ha, Nat.cast_sub this]; push_cast; ring
    have hySum : ∀ S, 3 * ∑ i ∈ S, y i = ∑ j ∈ J, ∑ i ∈ S, u j i := by
      intro S
      rw [Finset.mul_sum, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => hy3 i
    have hzSum : ∀ S, 3 * ∑ i ∈ S, z i =
        ∑ j ∈ J, ∑ i ∈ S, u j i + ∑ j ∈ Jᶜ, ∑ i ∈ S, u j i := by
      intro S
      rw [Finset.sum_add_sum_compl, Finset.mul_sum, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => husum i
    have hyS : ∀ S, ∑ i ∈ S, y i ≤ B S + (a' : ℤ) * B S := by
      intro S
      have h1 := hySum S
      have h2 := hJS S
      rw [ha] at h2; push_cast at h2
      nlinarith
    have hyU : ∑ i, y i = B univ + (a' : ℤ) * B univ := by
      have h1 := hySum univ
      have h2 : ∑ j ∈ J, ∑ i, u j i = (J.card : ℤ) * B univ := by
        rw [Finset.sum_congr rfl fun j _ => huU j, Finset.sum_const, nsmul_eq_mul]
      rw [h2, ha] at h1; push_cast at h1
      nlinarith
    obtain ⟨v, hv, hvU, hyv⟩ := sum_thm B (fun S => (a' : ℤ) * B S) hBs (submod_smul B hBs a')
      hB0 (by simp [hB0]) y hyS hyU
    refine ⟨fun i => z i - v i, v, ?_, ?_, fun i => by ring⟩
    · refine (hreal k hk0 _).2 ⟨?_, ?_⟩
      · rw [Finset.sum_sub_distrib, hvU]
        have := hAB univ
        nlinarith
      · intro S
        have h1 := hzSum S
        have h2 := hJcS S
        have h3 := hyv S
        have h4 := hySum S
        rw [hJcc] at h2
        rw [Finset.sum_sub_distrib] at h3 ⊢
        rw [hAB S]
        nlinarith
    · refine (hreal 3 (by norm_num) _).2 ⟨?_, ?_⟩
      · rw [hvU]; have := hAB univ; push_cast; linarith
      · intro S; rw [hAB S]; have := hv S; push_cast; linarith
  · rintro ⟨u, v, hu, hv, hz⟩
    obtain ⟨hu1, hu2⟩ := (hreal k hk0 u).1 hu
    obtain ⟨hv1, hv2⟩ := (hreal 3 (by norm_num) v).1 hv
    push_cast at hv1 hv2
    refine (hreal (k + 3) (by omega) z).2 ⟨?_, ?_⟩
    · rw [Finset.sum_congr rfl fun i _ => hz i, Finset.sum_add_distrib]; push_cast; linarith
    · intro S
      rw [Finset.sum_congr rfl fun i _ => hz i, Finset.sum_add_distrib]
      have := hu2 S; have := hv2 S; push_cast at *; linarith

end Main

def realisesW (s b l : ℕ) (sign : Fin 4 → ℕ → ℤ) (k : ℕ) (z : Fin s × Fin s → ℤ) : Prop :=
  ∃ f : ℕ → ℕ → Fin 3,
    (∀ x ≤ k * (s * (b + l) + b), ∀ y ≤ k * (s * (b + l) + b),
      (x % (k * (b + l)) ≤ k * b ∨ y % (k * (b + l)) ≤ k * b) →
      (x < k * (s * (b + l) + b) → ((x + 1) % (k * (b + l)) ≤ k * b ∨ y % (k * (b + l)) ≤ k * b) →
        f x y ≠ f (x + 1) y) ∧
      (y < k * (s * (b + l) + b) → (x % (k * (b + l)) ≤ k * b ∨ (y + 1) % (k * (b + l)) ≤ k * b) →
        f x y ≠ f x (y + 1))) ∧
    f 0 0 = 0 ∧ (∀ e i, i < k * (s * (b + l) + b) →
      rimSteps3 f (k * (s * (b + l) + b)) e i = sign e (i / k)) ∧
    ∀ a : Fin s × Fin s, around3 f (k * (a.1.val * (b + l) + b)) (k * (a.2.val * (b + l) + b)) (k * l) =
      6 * z a

lemma geo_main (s b l : ℕ) (hs : 2 ≤ s) (hb : 0 < b) (hl : 2 ≤ l) (sign : Fin 4 → ℕ → ℤ)
    (hsign_pm : ∀ e i, sign e i = 1 ∨ sign e i = -1) :
    ∃ A : Finset (Fin s × Fin s) → ℤ,
      (∀ S, (2 : ℤ) ∣ A S) ∧ (∀ X Y, A (X ∪ Y) + A (X ∩ Y) ≤ A X + A Y) ∧ A ∅ ≤ 0 ∧
      A Finset.univ ≤ ∑ i ∈ Finset.range (s * (b + l) + b), (sign 0 i + sign 1 i + sign 2 i + sign 3 i) ∧
      ∀ k > 0, ∀ z, realisesW s b l sign k z ↔
        6 * (∑ h, z h) = (k : ℤ) *
          ∑ i ∈ Finset.range (s * (b + l) + b), (sign 0 i + sign 1 i + sign 2 i + sign 3 i) ∧
        ∀ S : Finset (Fin s × Fin s), 6 * (∑ h ∈ S, z h) ≤ (k : ℤ) * A S := by
  let p := b + l
  let D := s * p + b
  let F := Fin s × Fin s
  let C := ℕ → ℕ → Fin 3
  let loc := fun a : F => (a.1.val * p + b, a.2.val * p + b)
  let side := l
  let total := ∑ i ∈ Finset.range D, (sign 0 i + sign 1 i + sign 2 i + sign 3 i)
  let cells := (Finset.range D) ×ˢ (Finset.range D)
  let region := fun (U : Finset (ℕ × ℕ)) => U ⊆ cells ∧ ∀ a : F,
    ∀ x < side, ∀ y < side, ((loc a).1 + x, (loc a).2 + y) ∈ U ↔ loc a ∈ U
  let holes := fun U : Finset (ℕ × ℕ) => Finset.univ.filter (fun a : F => loc a ∈ U)
  have hD : 0 < D := by dsimp only [D, p]; nlinarith
  have hsign_pm' : ∀ dir i, i < s * (b + l) + b → sign dir i = 1 ∨ sign dir i = -1 :=
    fun dir i _ => hsign_pm dir i
  rcases S2184.main_proof s b l hs hb hl sign hsign_pm' with ⟨Agrid, hAgrid⟩
  have hcharge_std1 : ∀ U, S2184.chargeStd D 1 sign U = charge3 D sign U := by
    intro U
    unfold S2184.chargeStd charge3 crossed3
    simp only [one_mul, Nat.div_one]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [S2184.crossedStd_eq]
  have hA : ∀ S : Finset F, ∃ U, region U ∧ holes U = S ∧ charge3 D sign U = Agrid S ∧
      ∀ V, region V → holes V = S → Agrid S ≤ charge3 D sign V := by
    intro S
    obtain ⟨U, hUreg, hUhol, hUch, hUmin⟩ := hAgrid 1 (by omega) S
    simp only [one_mul, Nat.cast_one] at hUreg hUhol hUch hUmin
    rw [hcharge_std1] at hUch
    refine ⟨U, hUreg, hUhol, hUch, fun V hV hVh => ?_⟩
    have := hUmin V hV hVh
    rw [hcharge_std1] at this
    exact this
  have hcharge_cells : charge3 D sign cells = total := charge3_cells D hD sign
  refine ⟨Agrid, ?_, ?_, ?_, ?_, ?_⟩
  · intro S
    obtain ⟨U, hUreg, _, hUch, _⟩ := hA S
    rw [← hUch]
    exact even_charge3 D hD sign (fun e i _ => hsign_pm e i) U hUreg.1
  · intro X Y
    obtain ⟨U, hUreg, hUhol, hUch, _⟩ := hA X
    obtain ⟨V, hVreg, hVhol, hVch, _⟩ := hA Y
    have hUVreg : region (U ∪ V) := by
      refine ⟨Finset.union_subset hUreg.1 hVreg.1, fun a x hx y hy => ?_⟩
      rw [Finset.mem_union, Finset.mem_union]
      exact or_congr (hUreg.2 a x hx y hy) (hVreg.2 a x hx y hy)
    have hUVhol : holes (U ∪ V) = X ∪ Y := by
      rw [← hUhol, ← hVhol]; ext a
      simp only [holes, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have hUVireg : region (U ∩ V) := by
      refine ⟨Finset.Subset.trans Finset.inter_subset_left hUreg.1, fun a x hx y hy => ?_⟩
      rw [Finset.mem_inter, Finset.mem_inter]
      exact and_congr (hUreg.2 a x hx y hy) (hVreg.2 a x hx y hy)
    have hUVihol : holes (U ∩ V) = X ∩ Y := by
      rw [← hUhol, ← hVhol]; ext a
      simp only [holes, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨_, _, _, _, h1min⟩ := hA (X ∪ Y)
    obtain ⟨_, _, _, _, h2min⟩ := hA (X ∩ Y)
    have h1 := h1min (U ∪ V) hUVreg hUVhol
    have h2 := h2min (U ∩ V) hUVireg hUVihol
    have hsm := charge3_submod D sign U V
    linarith
  · have hreg0 : region ∅ := ⟨Finset.empty_subset _, fun _ _ _ _ _ => by simp⟩
    have hhol0 : holes ∅ = ∅ := by ext a; simp [holes]
    obtain ⟨_, _, _, _, hmin0⟩ := hA ∅
    have hle := hmin0 ∅ hreg0 hhol0
    rw [charge3_empty] at hle; exact hle
  · have hloc_in : ∀ a : F, ∀ x < side, ∀ y < side, ((loc a).1 + x, (loc a).2 + y) ∈ cells := by
      intro a x hx y hy
      have h1 : (a.1.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.1.isLt
      have h2 : (a.2.val + 1) * p ≤ s * p := Nat.mul_le_mul_right p a.2.isLt
      simp only [cells, Finset.mem_product, Finset.mem_range, loc, D, p, side] at h1 h2 hx hy ⊢
      constructor <;> nlinarith
    have hloc0_in : ∀ a : F, loc a ∈ cells := fun a => by
      have := hloc_in a 0 (by omega) 0 (by omega)
      simpa using this
    have hregU : region cells := ⟨Finset.Subset.refl _, fun a x hx y hy => by
      simp [hloc_in a x hx y hy, hloc0_in a]⟩
    have hholU : holes cells = Finset.univ := by
      ext a; simp [holes, hloc0_in a]
    obtain ⟨_, _, _, _, hminU⟩ := hA Finset.univ
    have hle := hminU cells hregU hholU
    rw [hcharge_cells] at hle; exact hle
  intro k hk z
  have hrim_mesh : ∀ f : C,
      (∀ x ≤ k * D, ∀ y ≤ k * D, (x % (k * p) ≤ k * b ∨ y % (k * p) ≤ k * b) →
        (x < k * D → ((x + 1) % (k * p) ≤ k * b ∨ y % (k * p) ≤ k * b) → f x y ≠ f (x + 1) y) ∧
        (y < k * D → (x % (k * p) ≤ k * b ∨ (y + 1) % (k * p) ≤ k * b) → f x y ≠ f x (y + 1))) →
      ∀ i < k * D, f i 0 ≠ f (i + 1) 0 ∧ f i (k * D) ≠ f (i + 1) (k * D) ∧
        f 0 i ≠ f 0 (i + 1) ∧ f (k * D) i ≠ f (k * D) (i + 1) := by
    intro f hf i hi
    have h0m : 0 % (k * p) ≤ k * b := by simp
    have hdm : (k * D) % (k * p) ≤ k * b := by
      have h1 : k * D = k * b + (k * p) * s := by dsimp only [D, p]; ring
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by dsimp only [p]; nlinarith)]
    refine ⟨(hf i (le_of_lt hi) 0 (Nat.zero_le _) (Or.inr h0m)).1 hi (Or.inr h0m),
      (hf i (le_of_lt hi) (k * D) le_rfl (Or.inr hdm)).1 hi (Or.inr hdm),
      (hf 0 (Nat.zero_le _) i (le_of_lt hi) (Or.inl h0m)).2 hi (Or.inl h0m),
      (hf (k * D) le_rfl i (le_of_lt hi) (Or.inl hdm)).2 hi (Or.inl hdm)⟩
  by_cases h3 : (3 : ℤ) ∣ (k : ℤ) * total
  swap
  · constructor
    · rintro ⟨f, hfleg, _, hfst, _⟩
      exfalso; apply h3
      have hprop := hrim_mesh f hfleg
      have h3a := three_dvd_around3 f (k * D) hprop
      have har : around3 f 0 0 (k * D) = (k : ℤ) * total := by
        have h1 : around3 f 0 0 (k * D) =
            ∑ i ∈ Finset.range (k * D), (sign 0 (i / k) + sign 1 (i / k) + sign 2 (i / k) + sign 3 (i / k)) := by
          unfold around3
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          have e0 := hfst 0 i hi
          have e1 := hfst 1 i hi
          have e2 := hfst 2 i hi
          have e3 := hfst 3 i hi
          rw [rimSteps3_0] at e0
          rw [rimSteps3_1] at e1
          rw [rimSteps3_2] at e2
          rw [rimSteps3_3] at e3
          simp only [Nat.zero_add]
          linarith
        rw [h1]
        simp only [Finset.sum_add_distrib]
        rw [sum_div_k D k hk (sign 0), sum_div_k D k hk (sign 1),
            sum_div_k D k hk (sign 2), sum_div_k D k hk (sign 3)]
        dsimp only [total]
        simp only [Finset.sum_add_distrib]
        ring
      rw [← har]; exact h3a
    · rintro ⟨h6, _⟩
      exfalso; apply h3
      exact ⟨2 * ∑ h, z h, by linarith⟩
  obtain ⟨hrk_prop, hrk_00, hrk_st, hrk_tot⟩ := rimK_props' D k hD hk sign hsign_pm h3
  let rk := rimK D k 0 sign
  have hd_eq : s * (k * b + k * l) + k * b = k * D := by dsimp only [D, p]; ring
  have hp_eq : k * b + k * l = k * p := by dsimp only [p]; ring
  have hloc_eq : ∀ g : Fin s × Fin s,
      (g.1.val * (k * b + k * l) + k * b, g.2.val * (k * b + k * l) + k * b) =
      (k * (g.1.val * p + b), k * (g.2.val * p + b)) := by
    intro g; dsimp only [p]; ext <;> ring
  have hrk_2130 : ∀ i < s * (k * b + k * l) + k * b,
      rk i 0 ≠ rk (i + 1) 0 ∧ rk i (s * (k * b + k * l) + k * b) ≠ rk (i + 1) (s * (k * b + k * l) + k * b) ∧
      rk 0 i ≠ rk 0 (i + 1) ∧ rk (s * (k * b + k * l) + k * b) i ≠ rk (s * (k * b + k * l) + k * b) (i + 1) := by
    intro i hi; rw [hd_eq] at hi ⊢; exact hrk_prop i hi
  refine Exists.elim (S2130.main_proof s (k * b) (k * l) hs (Nat.mul_pos hk hb) (by nlinarith) rk hrk_2130) ?_
  rintro pick ⟨hpick, hreal2130⟩
  dsimp only at hpick hreal2130
  have hcharge2130_eq : ∀ U : Finset (ℕ × ℕ),
      (∑ v ∈ Finset.range (s * (k * b + k * l) + k * b) ×ˢ Finset.range (s * (k * b + k * l) + k * b),
        ((@ite ℤ (v.1 + 1 < s * (k * b + k * l) + k * b) (Classical.propDecidable _)
            (@ite ℤ (v ∈ U ↔ (v.1 + 1, v.2) ∈ U) (Classical.propDecidable _) 0 1) 0) +
         (@ite ℤ (v.2 + 1 < s * (k * b + k * l) + k * b) (Classical.propDecidable _)
            (@ite ℤ (v ∈ U ↔ (v.1, v.2 + 1) ∈ U) (Classical.propDecidable _) 0 1) 0))) +
      ∑ i ∈ Finset.range (s * (k * b + k * l) + k * b),
        ((@ite ℤ ((i, 0) ∈ U) (Classical.propDecidable _)
            (@ite ℤ (((rk i 0).val + 1) % 3 = (rk (i + 1) 0).val) (Classical.propDecidable _) 1 (-1)) 0) +
         (@ite ℤ ((s * (k * b + k * l) + k * b - 1, i) ∈ U) (Classical.propDecidable _)
            (@ite ℤ (((rk (s * (k * b + k * l) + k * b) i).val + 1) % 3 = (rk (s * (k * b + k * l) + k * b) (i + 1)).val)
              (Classical.propDecidable _) 1 (-1)) 0) -
         (@ite ℤ ((i, s * (k * b + k * l) + k * b - 1) ∈ U) (Classical.propDecidable _)
            (@ite ℤ (((rk i (s * (k * b + k * l) + k * b)).val + 1) % 3 = (rk (i + 1) (s * (k * b + k * l) + k * b)).val)
              (Classical.propDecidable _) 1 (-1)) 0) -
         (@ite ℤ ((0, i) ∈ U) (Classical.propDecidable _)
            (@ite ℤ (((rk 0 i).val + 1) % 3 = (rk 0 (i + 1)).val) (Classical.propDecidable _) 1 (-1)) 0)) =
      S2184.chargeStd D k sign U := by
    intro U
    unfold S2184.chargeStd
    simp only [hd_eq]
    congr 1
    · refine Finset.sum_congr rfl fun v _ => ?_
      congr 1
      · rw [S2184.ite_congr_inst _ inferInstance]
        congr 1
        rw [S2184.ite_congr_inst _ inferInstance]
        exact S2184.crossedStd_eq U v (v.1 + 1, v.2)
      · rw [S2184.ite_congr_inst _ inferInstance]
        congr 1
        rw [S2184.ite_congr_inst _ inferInstance]
        exact S2184.crossedStd_eq U v (v.1, v.2 + 1)
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hs0 : dx3 rk i 0 = sign 0 (i / k) := by rw [← rimSteps3_0 rk (k * D) i]; exact hrk_st 0 i hi
      have hs1 : dy3 rk (k * D) i = sign 1 (i / k) := by rw [← rimSteps3_1 rk (k * D) i]; exact hrk_st 1 i hi
      have hs2 : -(dx3 rk i (k * D)) = sign 2 (i / k) := by rw [← rimSteps3_2 rk (k * D) i]; exact hrk_st 2 i hi
      have hs3 : -(dy3 rk 0 i) = sign 3 (i / k) := by rw [← rimSteps3_3 rk (k * D) i]; exact hrk_st 3 i hi
      simp only [S2184.ite_congr_inst (Classical.propDecidable _) inferInstance]
      have he0 : (if ((rk i 0).val + 1) % 3 = (rk (i + 1) 0).val then (1 : ℤ) else -1) = sign 0 (i / k) := hs0
      have he1 : (if ((rk (k * D) i).val + 1) % 3 = (rk (k * D) (i + 1)).val then (1 : ℤ) else -1) = sign 1 (i / k) := hs1
      have he2 : -(if ((rk i (k * D)).val + 1) % 3 = (rk (i + 1) (k * D)).val then (1 : ℤ) else -1) = sign 2 (i / k) := hs2
      have he3 : -(if ((rk 0 i).val + 1) % 3 = (rk 0 (i + 1)).val then (1 : ℤ) else -1) = sign 3 (i / k) := hs3
      rw [he0, he1]
      by_cases c1 : (i, k * D - 1) ∈ U <;> by_cases c2 : (0, i) ∈ U <;>
        simp only [c1, c2, ↓reduceIte] <;> linarith
  have hpick_eq : ∀ S' : Finset (Fin s × Fin s), S2184.chargeStd D k sign (pick S') = (k : ℤ) * Agrid S' := by
    intro S'
    obtain ⟨U1, hU1reg, hU1hol, hU1ch, hU1min⟩ := hAgrid k hk S'
    obtain ⟨hpreg, hphol, hpmin⟩ := hpick S'
    have hhol_eq : ∀ W : Finset (ℕ × ℕ),
        @Finset.filter (Fin s × Fin s)
          (fun a => (a.1.val * (k * b + k * l) + k * b, a.2.val * (k * b + k * l) + k * b) ∈ W)
          (fun _ => Classical.propDecidable _) (@Finset.univ (Fin s × Fin s) _) =
        Finset.univ.filter (fun a : Fin s × Fin s => (k * (a.1.val * p + b), k * (a.2.val * p + b)) ∈ W) := fun W =>
      S2184.filter_univ_eq _ _ _ _ _ _ (fun a => by rw [hloc_eq a])
    have hreg_eq : ∀ W : Finset (ℕ × ℕ),
        (W ⊆ Finset.range (s * (k * b + k * l) + k * b) ×ˢ Finset.range (s * (k * b + k * l) + k * b) ∧
          ∀ a : Fin s × Fin s, ∀ x < k * l, ∀ y < k * l,
            ((a.1.val * (k * b + k * l) + k * b) + x, (a.2.val * (k * b + k * l) + k * b) + y) ∈ W ↔
            (a.1.val * (k * b + k * l) + k * b, a.2.val * (k * b + k * l) + k * b) ∈ W) ↔
        (W ⊆ Finset.range (k * D) ×ˢ Finset.range (k * D) ∧
          ∀ a : Fin s × Fin s, ∀ x < k * l, ∀ y < k * l,
            (k * (a.1.val * p + b) + x, k * (a.2.val * p + b) + y) ∈ W ↔
            (k * (a.1.val * p + b), k * (a.2.val * p + b)) ∈ W) := by
      intro W
      simp only [hd_eq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun a x hx y hy => ?_⟩
        have h := h2 a x hx y hy
        have ha := hloc_eq a
        simp only [Prod.mk.injEq] at ha
        simpa [ha.1, ha.2] using h
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun a x hx y hy => ?_⟩
        have h := h2 a x hx y hy
        have ha := hloc_eq a
        simp only [Prod.mk.injEq] at ha
        simpa [ha.1, ha.2] using h
    have h1 := hU1min (pick S') ((hreg_eq (pick S')).mp hpreg) ((hhol_eq (pick S')).symm.trans hphol)
    have h2 := hpmin U1 ((hreg_eq U1).mpr hU1reg) ((hhol_eq U1).trans hU1hol)
    rw [hcharge2130_eq (pick S'), hcharge2130_eq U1, hU1ch] at h2
    linarith
  have hreal_iff_2130 : realisesW s b l sign k z ↔
      (6 * ∑ a : Fin s × Fin s, z a) =
        (∑ i ∈ Finset.range (s * (k * b + k * l) + k * b),
          ((@ite ℤ (((rk (0 + i) 0).val + 1) % 3 = (rk (0 + i + 1) 0).val) (Classical.propDecidable _) 1 (-1)) +
           (@ite ℤ (((rk (0 + (s * (k * b + k * l) + k * b)) (0 + i)).val + 1) % 3 =
              (rk (0 + (s * (k * b + k * l) + k * b)) (0 + i + 1)).val) (Classical.propDecidable _) 1 (-1)) -
           (@ite ℤ (((rk (0 + i) (0 + (s * (k * b + k * l) + k * b))).val + 1) % 3 =
              (rk (0 + i + 1) (0 + (s * (k * b + k * l) + k * b))).val) (Classical.propDecidable _) 1 (-1)) -
           (@ite ℤ (((rk 0 (0 + i)).val + 1) % 3 = (rk 0 (0 + i + 1)).val) (Classical.propDecidable _) 1 (-1)))) ∧
      ∀ S' : Finset (Fin s × Fin s), 6 * ∑ a ∈ S', z a ≤ S2184.chargeStd D k sign (pick S') := by
    have hr := hreal2130 z
    have hreal_eq : realisesW s b l sign k z ↔
        ∃ f : C,
          (∀ x ≤ s * (k * b + k * l) + k * b, ∀ y ≤ s * (k * b + k * l) + k * b,
            (x % (k * b + k * l) ≤ k * b ∨ y % (k * b + k * l) ≤ k * b) →
            (x < s * (k * b + k * l) + k * b →
              ((x + 1) % (k * b + k * l) ≤ k * b ∨ y % (k * b + k * l) ≤ k * b) → f x y ≠ f (x + 1) y) ∧
            (y < s * (k * b + k * l) + k * b →
              (x % (k * b + k * l) ≤ k * b ∨ (y + 1) % (k * b + k * l) ≤ k * b) → f x y ≠ f x (y + 1))) ∧
          (∀ i ≤ s * (k * b + k * l) + k * b,
            f i 0 = rk i 0 ∧ f i (s * (k * b + k * l) + k * b) = rk i (s * (k * b + k * l) + k * b) ∧
            f 0 i = rk 0 i ∧ f (s * (k * b + k * l) + k * b) i = rk (s * (k * b + k * l) + k * b) i) ∧
          ∀ a : Fin s × Fin s,
            (∑ i ∈ Finset.range (k * l),
              ((@ite ℤ (((f (a.1.val * (k * b + k * l) + k * b + i) (a.2.val * (k * b + k * l) + k * b)).val + 1) % 3 =
                  (f (a.1.val * (k * b + k * l) + k * b + i + 1) (a.2.val * (k * b + k * l) + k * b)).val)
                  (Classical.propDecidable _) 1 (-1)) +
               (@ite ℤ (((f (a.1.val * (k * b + k * l) + k * b + k * l) (a.2.val * (k * b + k * l) + k * b + i)).val + 1) % 3 =
                  (f (a.1.val * (k * b + k * l) + k * b + k * l) (a.2.val * (k * b + k * l) + k * b + i + 1)).val)
                  (Classical.propDecidable _) 1 (-1)) -
               (@ite ℤ (((f (a.1.val * (k * b + k * l) + k * b + i) (a.2.val * (k * b + k * l) + k * b + k * l)).val + 1) % 3 =
                  (f (a.1.val * (k * b + k * l) + k * b + i + 1) (a.2.val * (k * b + k * l) + k * b + k * l)).val)
                  (Classical.propDecidable _) 1 (-1)) -
               (@ite ℤ (((f (a.1.val * (k * b + k * l) + k * b) (a.2.val * (k * b + k * l) + k * b + i)).val + 1) % 3 =
                  (f (a.1.val * (k * b + k * l) + k * b) (a.2.val * (k * b + k * l) + k * b + i + 1)).val)
                  (Classical.propDecidable _) 1 (-1)))) = 6 * z a := by
      unfold realisesW
      have hd_eq' : s * (k * p) + k * b = k * D := by dsimp only [D, p]; ring
      simp only [hp_eq, hd_eq']
      have har_eq : ∀ (f : C) (a : Fin s × Fin s),
          around3 f (k * (a.1.val * p + b)) (k * (a.2.val * p + b)) (k * l) =
          ∑ i ∈ Finset.range (k * l),
            ((@ite ℤ (((f (a.1.val * (k * p) + k * b + i) (a.2.val * (k * p) + k * b)).val + 1) % 3 =
                (f (a.1.val * (k * p) + k * b + i + 1) (a.2.val * (k * p) + k * b)).val)
                (Classical.propDecidable _) 1 (-1)) +
             (@ite ℤ (((f (a.1.val * (k * p) + k * b + k * l) (a.2.val * (k * p) + k * b + i)).val + 1) % 3 =
                (f (a.1.val * (k * p) + k * b + k * l) (a.2.val * (k * p) + k * b + i + 1)).val)
                (Classical.propDecidable _) 1 (-1)) -
             (@ite ℤ (((f (a.1.val * (k * p) + k * b + i) (a.2.val * (k * p) + k * b + k * l)).val + 1) % 3 =
                (f (a.1.val * (k * p) + k * b + i + 1) (a.2.val * (k * p) + k * b + k * l)).val)
                (Classical.propDecidable _) 1 (-1)) -
             (@ite ℤ (((f (a.1.val * (k * p) + k * b) (a.2.val * (k * p) + k * b + i)).val + 1) % 3 =
                (f (a.1.val * (k * p) + k * b) (a.2.val * (k * p) + k * b + i + 1)).val)
                (Classical.propDecidable _) 1 (-1))) := by
        intro f a
        unfold around3 dx3 dy3 step3
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : k * (a.1.val * p + b) = a.1.val * (k * p) + k * b := by ring
        have h2 : k * (a.2.val * p + b) = a.2.val * (k * p) + k * b := by ring
        simp only [h1, h2, S2184.ite_congr_inst (Classical.propDecidable _) inferInstance]
      constructor
      · rintro ⟨f, hfleg, hf00, hfst, hfa⟩
        refine ⟨f, hfleg, ?_, ?_⟩
        · exact (rim_eq_iff_steps (k * D) f rk (hrim_mesh f hfleg) hrk_prop).mp
            ⟨hf00.trans hrk_00.symm, fun e i hi => (hfst e i hi).trans (hrk_st e i hi).symm⟩
        · intro g
          have h := hfa g
          rw [har_eq f g] at h
          simp only [S2184.ite_congr_inst (Classical.propDecidable _) inferInstance] at h ⊢
          exact h
      · rintro ⟨f, hfleg, hfrim, hfg⟩
        obtain ⟨hf00, hfst⟩ := (rim_eq_iff_steps (k * D) f rk (hrim_mesh f hfleg) hrk_prop).mpr hfrim
        refine ⟨f, hfleg, hf00.trans hrk_00, fun e i hi => (hfst e i hi).trans (hrk_st e i hi), ?_⟩
        intro a
        have h := hfg a
        rw [har_eq f a]
        simp only [S2184.ite_congr_inst (Classical.propDecidable _) inferInstance] at h ⊢
        exact h
    rw [hreal_eq, hr]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun S' => ?_⟩
      rw [← hcharge2130_eq (pick S')]
      exact h2 S'
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun S' => ?_⟩
      rw [hcharge2130_eq (pick S')]
      exact h2 S'
  rw [hreal_iff_2130]
  have har_rk_eq :
      (∑ i ∈ Finset.range (s * (k * b + k * l) + k * b),
        ((@ite ℤ (((rk (0 + i) 0).val + 1) % 3 = (rk (0 + i + 1) 0).val) (Classical.propDecidable _) 1 (-1)) +
         (@ite ℤ (((rk (0 + (s * (k * b + k * l) + k * b)) (0 + i)).val + 1) % 3 =
            (rk (0 + (s * (k * b + k * l) + k * b)) (0 + i + 1)).val) (Classical.propDecidable _) 1 (-1)) -
         (@ite ℤ (((rk (0 + i) (0 + (s * (k * b + k * l) + k * b))).val + 1) % 3 =
            (rk (0 + i + 1) (0 + (s * (k * b + k * l) + k * b))).val) (Classical.propDecidable _) 1 (-1)) -
         (@ite ℤ (((rk 0 (0 + i)).val + 1) % 3 = (rk 0 (0 + i + 1)).val) (Classical.propDecidable _) 1 (-1)))) =
      (k : ℤ) * total := by
    rw [← hrk_tot]
    unfold around3 dx3 dy3 step3
    simp only [hd_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [S2184.ite_congr_inst (Classical.propDecidable _) inferInstance]
    rfl
  rw [har_rk_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun S => ?_⟩
    have hS := h2 S
    rw [hpick_eq] at hS
    exact hS
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun S' => ?_⟩
    rw [hpick_eq]
    exact h2 S'

lemma div_rev (k d i : ℕ) (hk : 0 < k) (hi : i < k * d) : (k * d - 1 - i) / k = d - 1 - i / k := by
  have h1 := Nat.div_add_mod i k
  have h2 := Nat.mod_lt i hk
  have hq : i / k < d := Nat.div_lt_of_lt_mul hi
  obtain ⟨t, ht⟩ : ∃ t, d = i / k + 1 + t := ⟨d - 1 - i / k, by omega⟩
  have e1 : d - 1 - i / k = t := by omega
  rw [e1]
  have e2 : k * d = k * (i / k) + k + k * t := by rw [ht]; ring
  apply Nat.div_eq_of_lt_le
  · rw [e2, mul_comm t k]; omega
  · rw [e2, add_mul, one_mul, mul_comm t k]; omega

lemma step3_swap (u v : Fin 3) (h : u ≠ v) : step3 v u = -step3 u v := by
  fin_cases u <;> fin_cases v <;> simp [step3] at h ⊢

lemma ite_classical {P : Prop} [h : Decidable P] (a b : ℤ) :
    @ite ℤ P (Classical.propDecidable P) a b = @ite ℤ P h a b := by
  congr 1

def wsign (word : ℕ → Bool) (i : ℕ) : ℤ := if word i then 1 else -1

def sgnW (d : ℕ) (word : ℕ → Bool) (e : Fin 4) (j : ℕ) : ℤ :=
  if e = 0 then wsign word j else if e = 1 then wsign word (d + j)
  else if e = 2 then wsign word (2 * d + (d - 1 - j)) else wsign word (3 * d + (d - 1 - j))

lemma sgnW_0 (d : ℕ) (word : ℕ → Bool) (j : ℕ) : sgnW d word 0 j = wsign word j := by
  simp [sgnW]

lemma sgnW_1 (d : ℕ) (word : ℕ → Bool) (j : ℕ) : sgnW d word 1 j = wsign word (d + j) := by
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  simp [sgnW, h10]

lemma sgnW_2 (d : ℕ) (word : ℕ → Bool) (j : ℕ) :
    sgnW d word 2 j = wsign word (2 * d + (d - 1 - j)) := by
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h21 : (2 : Fin 4) ≠ 1 := by decide
  simp [sgnW, h20, h21]

lemma sgnW_3 (d : ℕ) (word : ℕ → Bool) (j : ℕ) :
    sgnW d word 3 j = wsign word (3 * d + (d - 1 - j)) := by
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  have h31 : (3 : Fin 4) ≠ 1 := by decide
  have h32 : (3 : Fin 4) ≠ 2 := by decide
  simp [sgnW, h30, h31, h32]

lemma sgnW_pm (d : ℕ) (word : ℕ → Bool) (e : Fin 4) (j : ℕ) : sgnW d word e j = 1 ∨ sgnW d word e j = -1 := by
  unfold sgnW wsign
  split_ifs <;> try simp

end PEqualNP.Outside.L_lib_2233

theorem PEqualNP.Outside.L_lib_2233 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ s b l : Nat, 2 ≤ s → 0 < b → 2 ≤ l →
  let F := Fin s × Fin s
  let C := Nat → Nat → Fin 3
  let d := s*(b+l)+b
  let step := fun (u v : Fin 3) => if (u.val+1) % 3 = v.val then (1 : Int) else -1
  ∀ word : Nat → Bool,
    let sign := fun i => if word i then (1 : Int) else -1
    let attainable := fun (k : Nat) (w : F → Int) =>
      let B := k*b
      let L := k*l
      let p := B+L
      let D := k*d
      let mesh := fun (x y : Nat) => x % p ≤ B ∨ y % p ≤ B
      ∃ f : C, (f 0 0).val = 0 ∧
        (∀ x ≤ D, ∀ y ≤ D, mesh x y →
          (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
          (y < D → mesh x (y+1) → f x y ≠ f x (y+1))) ∧
        (∀ i < D,
          step (f i 0) (f (i+1) 0) = sign (i/k) ∧
          step (f D i) (f D (i+1)) = sign (d+i/k) ∧
          step (f (D-i) D) (f (D-(i+1)) D) = sign (2*d+i/k) ∧
          step (f 0 (D-i)) (f 0 (D-(i+1))) = sign (3*d+i/k)) ∧
        ∀ q : F,
          let x := q.1.val*p+B
          let y := q.2.val*p+B
          (∑ i ∈ Finset.range L,
            (step (f (x+i) y) (f (x+i+1) y) + step (f (x+L) (y+i)) (f (x+L) (y+i+1)) -
            step (f (x+i) (y+L)) (f (x+i+1) (y+L)) - step (f x (y+i)) (f x (y+i+1)))) = 6*w q
    ∀ k : Nat, 2*(s*s)-2 ≤ k → ∀ z : F → Int,
      attainable (k+3) z ↔ ∃ u v : F → Int,
        attainable k u ∧ attainable 3 v ∧ ∀ i, z i = u i + v i := by
  intro s b l hs hb hl F C d step word sign attainable k hk z
  open PEqualNP.Outside.L_lib_2233 in
  have hd : d = s * (b + l) + b := rfl
  have hdpos : 0 < d := by rw [hd]; nlinarith
  obtain ⟨A, hAev, hAsub, hA0, hAu, hreal⟩ := PEqualNP.Outside.L_lib_2233.geo_main s b l hs hb hl
    (PEqualNP.Outside.L_lib_2233.sgnW d word) (PEqualNP.Outside.L_lib_2233.sgnW_pm d word)
  have hatt : ∀ k' > 0, ∀ w : F → ℤ, attainable k' w ↔
      PEqualNP.Outside.L_lib_2233.realisesW s b l (PEqualNP.Outside.L_lib_2233.sgnW d word) k' w := by
    intro k' hk' w
    have hp : k' * b + k' * l = k' * (b + l) := by ring
    have hxq : ∀ (a : ℕ), a * (k' * b + k' * l) + k' * b = k' * (a * (b + l) + b) := by intro a; ring
    simp only [attainable, step, sign, PEqualNP.Outside.L_lib_2233.ite_classical, F, C]
    unfold PEqualNP.Outside.L_lib_2233.realisesW
    simp only [hp]
    have hwd : ∀ i, (if word i = true then (1 : ℤ) else -1) = PEqualNP.Outside.L_lib_2233.wsign word i :=
      fun i => rfl
    have hsd : ∀ u v : Fin 3, (if (u.val + 1) % 3 = v.val then (1 : ℤ) else -1) =
        PEqualNP.Outside.L_lib_2233.step3 u v := fun u v => rfl
    simp only [hwd, hsd]
    have hxq' : ∀ a : ℕ, k' * (a * (b + l) + b) = a * (k' * (b + l)) + k' * b := by intro a; ring
    have hdd : k' * (s * (b + l) + b) = k' * d := rfl
    have hDm : (k' * d) % (k' * (b + l)) ≤ k' * b := by
      have h1 : k' * d = k' * b + (k' * (b + l)) * s := by
        show k' * (s * (b + l) + b) = _; ring
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ((Nat.mul_lt_mul_left hk').2 (by omega))]
    have h0m : 0 % (k' * (b + l)) ≤ k' * b := by simp
    rw [hdd]
    constructor
    · rintro ⟨f, h0, hleg, hrim, hq⟩
      refine ⟨f, hleg, Fin.ext h0, ?_, ?_⟩
      · intro e i hi
        have hDi : (k' * d - 1 - i) < k' * d := by omega
        have hrev := div_rev k' d i hk' hi
        obtain ⟨r1, r2, r3, r4⟩ := hrim (k' * d - 1 - i) hDi
        have e1 : k' * d - (k' * d - 1 - i) = i + 1 := by omega
        have e2 : k' * d - (k' * d - 1 - i + 1) = i := by omega
        rw [e1, e2, hrev] at r3 r4
        have hpx : f i (k' * d) ≠ f (i + 1) (k' * d) :=
          (hleg i (le_of_lt hi) (k' * d) le_rfl (Or.inr hDm)).1 hi (Or.inr hDm)
        have hpy : f 0 i ≠ f 0 (i + 1) :=
          (hleg 0 (Nat.zero_le _) i (le_of_lt hi) (Or.inl h0m)).2 hi (Or.inl h0m)
        fin_cases e
        · change rimSteps3 f (k' * d) 0 i = sgnW d word 0 (i / k')
          rw [rimSteps3_0, sgnW_0]; exact (hrim i hi).1
        · change rimSteps3 f (k' * d) 1 i = sgnW d word 1 (i / k')
          rw [rimSteps3_1, sgnW_1]; exact (hrim i hi).2.1
        · change rimSteps3 f (k' * d) 2 i = sgnW d word 2 (i / k')
          rw [rimSteps3_2, sgnW_2, ← r3, step3_swap _ _ hpx]; rfl
        · change rimSteps3 f (k' * d) 3 i = sgnW d word 3 (i / k')
          rw [rimSteps3_3, sgnW_3, ← r4, step3_swap _ _ hpy]; rfl
      · intro a
        rw [hxq', hxq']
        exact hq a
    · rintro ⟨f, hleg, h0, hrim, hq⟩
      refine ⟨f, by rw [h0]; rfl, hleg, ?_, ?_⟩
      · intro i hi
        have hj : (k' * d - 1 - i) < k' * d := by omega
        have hrevj := div_rev k' d (k' * d - 1 - i) hk' hj
        have ei : k' * d - 1 - (k' * d - 1 - i) = i := by omega
        rw [ei] at hrevj
        have e1 : k' * d - i = (k' * d - 1 - i) + 1 := by omega
        have e2 : k' * d - (i + 1) = k' * d - 1 - i := by omega
        have hpx : f (k' * d - 1 - i) (k' * d) ≠ f (k' * d - 1 - i + 1) (k' * d) :=
          (hleg _ (le_of_lt hj) (k' * d) le_rfl (Or.inr hDm)).1 hj (Or.inr hDm)
        have hpy : f 0 (k' * d - 1 - i) ≠ f 0 (k' * d - 1 - i + 1) :=
          (hleg 0 (Nat.zero_le _) _ (le_of_lt hj) (Or.inl h0m)).2 hj (Or.inl h0m)
        have r0 := hrim 0 i hi
        have r1 := hrim 1 i hi
        have r2 := hrim 2 _ hj
        have r3 := hrim 3 _ hj
        rw [rimSteps3_0, sgnW_0] at r0
        rw [rimSteps3_1, sgnW_1] at r1
        rw [rimSteps3_2, sgnW_2, ← hrevj] at r2
        rw [rimSteps3_3, sgnW_3, ← hrevj] at r3
        refine ⟨r0, r1, ?_, ?_⟩
        · rw [e1, e2, step3_swap _ _ hpx]; exact r2
        · rw [e1, e2, step3_swap _ _ hpy]; exact r3
      · intro q
        have h := hq q
        rw [hxq', hxq'] at h
        exact h
  have hreal' : ∀ k' > 0, ∀ w : F → ℤ, attainable k' w ↔
      6 * (∑ h, w h) = (k' : ℤ) * ∑ i ∈ Finset.range (s * (b + l) + b),
        (PEqualNP.Outside.L_lib_2233.sgnW d word 0 i + PEqualNP.Outside.L_lib_2233.sgnW d word 1 i +
         PEqualNP.Outside.L_lib_2233.sgnW d word 2 i + PEqualNP.Outside.L_lib_2233.sgnW d word 3 i) ∧
      ∀ S : Finset F, 6 * (∑ h ∈ S, w h) ≤ (k' : ℤ) * A S :=
    fun k' hk' w => (hatt k' hk' w).trans (hreal k' hk' w)
  have hs2 : 4 ≤ s * s := by nlinarith
  have hk0 : 0 < k := by omega
  have hcard : 2 * Fintype.card (Fin s × Fin s) - 2 ≤ k := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact hk
  refine PEqualNP.Outside.L_lib_2233.core_main (F := Fin s × Fin s) (⟨0, by omega⟩, ⟨0, by omega⟩) _ A
    (fun S => A S / 2) ?_ ?_ hA0 hAu attainable hreal' k hcard hk0 z
  · intro S; exact (Int.mul_ediv_cancel' (hAev S)).symm
  · intro X Y
    have h0 := hAsub X Y
    have h1 := Int.mul_ediv_cancel' (hAev (X ∪ Y))
    have h2 := Int.mul_ediv_cancel' (hAev (X ∩ Y))
    have h3 := Int.mul_ediv_cancel' (hAev X)
    have h4 := Int.mul_ediv_cancel' (hAev Y)
    omega
