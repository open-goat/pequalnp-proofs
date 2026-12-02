import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_612_aux

-- Adapted from pin 1ff0dd42c4ea39f7a16fe61dfae09b3bbaf7e7f0, lean/PEqualNP/Outside/L_lib_2130.lean.
-- Names are localized; the mathematical statements are retained.

namespace Donor2130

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

end Donor2130

theorem donor2130 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ s b l : Nat, 2 ≤ s → 0 < b → 2 ≤ l →
  let p := b+l
  let D := s*p+b
  let C := Nat → Nat → Fin 3
  let F := Fin s × Fin s
  let mesh := fun (x y : Nat) => x % p ≤ b ∨ y % p ≤ b
  let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let step := fun (u v : Fin 3) => if (u.val+1) % 3 = v.val then (1 : Int) else -1
  let dx := fun (f : C) x y => step (f x y) (f (x+1) y)
  let dy := fun (f : C) x y => step (f x y) (f x (y+1))
  let around := fun (f : C) (x y len : Nat) => ∑ i ∈ Finset.range len,
    (dx f (x+i) y + dy f (x+len) (y+i) - dx f (x+i) (y+len) - dy f x (y+i))
  let loc := fun a : F => (a.1.val*p+b, a.2.val*p+b)
  let cells := (Finset.range D) ×ˢ (Finset.range D)
  let region := fun (U : Finset (Nat × Nat)) => U ⊆ cells ∧ ∀ a : F,
    ∀ x < l, ∀ y < l, ((loc a).1+x,(loc a).2+y) ∈ U ↔ loc a ∈ U
  let holes := fun U : Finset (Nat × Nat) => Finset.univ.filter (fun a : F => loc a ∈ U)
  let crossed := fun (U : Finset (Nat × Nat)) (v w : Nat × Nat) =>
    if (v ∈ U ↔ w ∈ U) then (0 : Int) else 1
  let boundary := fun U : Finset (Nat × Nat) => ∑ v ∈ cells,
    ((if v.1+1 < D then crossed U v (v.1+1,v.2) else 0) +
     (if v.2+1 < D then crossed U v (v.1,v.2+1) else 0))
  ∀ rim : C, (∀ i < D, rim i 0 ≠ rim (i+1) 0 ∧ rim i D ≠ rim (i+1) D ∧
    rim 0 i ≠ rim 0 (i+1) ∧ rim D i ≠ rim D (i+1)) →
  let charge := fun U : Finset (Nat × Nat) => boundary U + ∑ i ∈ Finset.range D,
    ((if (i,0) ∈ U then dx rim i 0 else 0) + (if (D-1,i) ∈ U then dy rim D i else 0) -
     (if (i,D-1) ∈ U then dx rim i D else 0) - (if (0,i) ∈ U then dy rim 0 i else 0))
  let realizes := fun z : F → Int => ∃ f : C, legal f ∧
    (∀ i ≤ D, f i 0 = rim i 0 ∧ f i D = rim i D ∧ f 0 i = rim 0 i ∧ f D i = rim D i) ∧
    ∀ a : F, around f (loc a).1 (loc a).2 l = 6*z a
  ∃ pick : Finset F → Finset (Nat × Nat),
    (∀ S, region (pick S) ∧ holes (pick S) = S ∧
      ∀ U, region U → holes U = S → charge (pick S) ≤ charge U) ∧
    ∀ z, realizes z ↔ (6 * ∑ a, z a) = around rim 0 0 D ∧
      ∀ S : Finset F, 6 * (∑ a ∈ S, z a) ≤ charge (pick S) := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  intro s b l hs hb hl
  exact Donor2130.main_proof s b l hs hb hl
-- Adapted from pin 1ff0dd42c4ea39f7a16fe61dfae09b3bbaf7e7f0, lean/PEqualNP/Outside/L_pcx_608.lean.
-- Names are localized; the mathematical statements are retained.

namespace Donor608

private abbrev Coord := Fin 4

private def GeoHull (m : ℤ) (r : Coord → ℝ) (b : Finset Coord → ℤ) : Prop :=
  ∃ (v : Coord → Coord → ℤ) (w : Coord → ℝ),
    (∀ j, ∑ i, v j i = m) ∧ (∀ j i, 0 ≤ v j i ∧ v j i ≤ 1) ∧
    (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧ (∀ i, r i = ∑ j, w j * (v j i : ℝ)) ∧
    (∀ S : Finset Coord,
       (∀ j k, (∑ i ∈ S, v j i) ≤ (∑ i ∈ S, v k i) + 1) ∨
       (∀ j, (∑ i ∈ S, v j i) ≤ b S))

private theorem permuteHull (p : Equiv.Perm Coord) (m : ℤ) (r : Coord → ℝ)
    (b : Finset Coord → ℤ)
    (h : GeoHull m (fun i => r (p i)) (fun S => b (S.map p.toEmbedding))) :
    GeoHull m r b := by
  obtain ⟨v,w,hcard,hbin,hw,hone,hmean,hwidth⟩ := h
  refine ⟨fun j i => v j (p.symm i), w, ?_, fun j i => hbin j _, hw, hone, ?_, ?_⟩
  · intro j
    rw [p.symm.sum_comp]
    exact hcard j
  · intro i
    simpa only [Equiv.apply_symm_apply] using hmean (p.symm i)
  · intro S
    let A := S.map p.symm.toEmbedding
    have hA : A.map p.toEmbedding = S := by ext i; simp [A]
    rcases hwidth A with h | h
    · left
      intro j k
      simpa [A] using h j k
    · right
      intro j
      simpa only [hA, A, Finset.sum_map, Equiv.coe_toEmbedding] using h j

private theorem fixedWidth (v : Coord → Coord → ℤ) (b : Finset Coord → ℤ)
    (h : ∀ (S : Finset Coord) (j k : Coord),
       (∑ i ∈ S, v j i) ≤ (∑ i ∈ S, v k i) + 1) :
    ∀ S : Finset Coord,
      (∀ j k, (∑ i ∈ S, v j i) ≤ (∑ i ∈ S, v k i) + 1) ∨
      (∀ j, (∑ i ∈ S, v j i) ≤ b S) :=
  fun S => Or.inl (h S)

private theorem exceptionalWidth (v : Coord → Coord → ℤ) (b : Finset Coord → ℤ)
    (hp : 2 ≤ b {0,1}) (hq : 2 ≤ b {2,3})
    (h : ∀ (S : Finset Coord), S ≠ {0,1} → S ≠ {2,3} → ∀ j k,
      (∑ i ∈ S, v j i) ≤ (∑ i ∈ S, v k i) + 1)
    (h1 : ∀ j, (∑ i ∈ ({0,1} : Finset Coord), v j i) ≤ 2)
    (h2 : ∀ j, (∑ i ∈ ({2,3} : Finset Coord), v j i) ≤ 2) :
    ∀ S : Finset Coord,
      (∀ j k, (∑ i ∈ S, v j i) ≤ (∑ i ∈ S, v k i) + 1) ∨
      (∀ j, (∑ i ∈ S, v j i) ≤ b S) := by
  intro S
  by_cases a : S = {0,1}
  · subst S; exact Or.inr (fun j => (h1 j).trans hp)
  by_cases a : S = {2,3}
  · subst S; exact Or.inr (fun j => (h2 j).trans hq)
  exact Or.inl (h S ‹_› a)

private theorem zeroHull (r : Coord → ℝ) (b : Finset Coord → ℤ)
    (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (hs : ∑ i, r i = 0) : GeoHull 0 r b := by
  let v : Coord → Coord → ℤ := ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]
  let w : Coord → ℝ := ![1, 0, 0, 0]
  have ht : r 0 + r 1 + r 2 + r 3 = 0 := by simpa [Fin.sum_univ_four, add_assoc] using hs
  obtain ⟨h0,h0u⟩ := hr 0
  obtain ⟨h1,h1u⟩ := hr 1
  obtain ⟨h2,h2u⟩ := hr 2
  obtain ⟨h3,h3u⟩ := hr 3
  refine ⟨v, w, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num [w] <;> linarith
  · norm_num [w, Fin.sum_univ_four] <;> linarith
  · intro i; fin_cases i <;> norm_num [v, w, Fin.sum_univ_four] <;> linarith
  · exact fixedWidth v b (by decide +kernel)

private theorem singleHull (r : Coord → ℝ) (b : Finset Coord → ℤ)
    (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (hs : ∑ i, r i = 1) : GeoHull 1 r b := by
  let v : Coord → Coord → ℤ := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  let w : Coord → ℝ := ![r 0, r 1, r 2, r 3]
  have ht : r 0 + r 1 + r 2 + r 3 = 1 := by simpa [Fin.sum_univ_four, add_assoc] using hs
  obtain ⟨h0,h0u⟩ := hr 0
  obtain ⟨h1,h1u⟩ := hr 1
  obtain ⟨h2,h2u⟩ := hr 2
  obtain ⟨h3,h3u⟩ := hr 3
  refine ⟨v, w, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num [w] <;> linarith
  · norm_num [w, Fin.sum_univ_four] <;> linarith
  · intro i; fin_cases i <;> norm_num [v, w, Fin.sum_univ_four] <;> linarith
  · exact fixedWidth v b (by decide +kernel)

private theorem tripleHull (r : Coord → ℝ) (b : Finset Coord → ℤ)
    (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (hs : ∑ i, r i = 3) : GeoHull 3 r b := by
  let v : Coord → Coord → ℤ := ![![0, 1, 1, 1], ![1, 0, 1, 1], ![1, 1, 0, 1], ![1, 1, 1, 0]]
  let w : Coord → ℝ := ![1 - r 0, 1 - r 1, 1 - r 2, 1 - r 3]
  have ht : r 0 + r 1 + r 2 + r 3 = 3 := by simpa [Fin.sum_univ_four, add_assoc] using hs
  obtain ⟨h0,h0u⟩ := hr 0
  obtain ⟨h1,h1u⟩ := hr 1
  obtain ⟨h2,h2u⟩ := hr 2
  obtain ⟨h3,h3u⟩ := hr 3
  refine ⟨v, w, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num [w] <;> linarith
  · norm_num [w, Fin.sum_univ_four] <;> linarith
  · intro i; fin_cases i <;> norm_num [v, w, Fin.sum_univ_four] <;> linarith
  · exact fixedWidth v b (by decide +kernel)

/-- A zero coordinate leaves the three edges of the opposite triangular face. -/
private theorem boundaryHull (r : Coord → ℝ) (b : Finset Coord → ℤ)
    (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (hs : ∑ i, r i = 2)
    (hz : r 0 = 0) : GeoHull 2 r b := by
  let v : Coord → Coord → ℤ := ![![0, 1, 1, 0], ![0, 1, 0, 1], ![0, 0, 1, 1], ![0, 1, 1, 0]]
  let w : Coord → ℝ := ![1 - r 3, 1 - r 2, 1 - r 1, 0]
  have ht : r 0 + r 1 + r 2 + r 3 = 2 := by simpa [Fin.sum_univ_four, add_assoc] using hs
  obtain ⟨h0,h0u⟩ := hr 0
  obtain ⟨h1,h1u⟩ := hr 1
  obtain ⟨h2,h2u⟩ := hr 2
  obtain ⟨h3,h3u⟩ := hr 3
  refine ⟨v, w, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num [w] <;> linarith
  · norm_num [w, Fin.sum_univ_four] <;> linarith
  · intro i; fin_cases i <;> norm_num [v, w, Fin.sum_univ_four] <;> linarith
  · exact fixedWidth v b (by decide +kernel)

/-- One tetrahedron around the diagonal joining the edges 01 and 23. -/
private theorem fanHull (r : Coord → ℝ) (b : Finset Coord → ℤ)
    (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (hs : ∑ i, r i = 2)
    (h02 : 1 ≤ r 0 + r 2) (h03 : 1 ≤ r 0 + r 3)
    (hp : 2 ≤ b {0,1}) (hq : 2 ≤ b {2,3}) : GeoHull 2 r b := by
  let v : Coord → Coord → ℤ := ![![1, 1, 0, 0], ![0, 0, 1, 1], ![1, 0, 1, 0], ![1, 0, 0, 1]]
  let w : Coord → ℝ := ![r 1, 1 - r 0, r 0 + r 2 - 1, r 0 + r 3 - 1]
  have ht : r 0 + r 1 + r 2 + r 3 = 2 := by simpa [Fin.sum_univ_four, add_assoc] using hs
  obtain ⟨h0,h0u⟩ := hr 0
  obtain ⟨h1,h1u⟩ := hr 1
  obtain ⟨h2,h2u⟩ := hr 2
  obtain ⟨h3,h3u⟩ := hr 3
  refine ⟨v, w, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num [w] <;> linarith
  · norm_num [w, Fin.sum_univ_four] <;> linarith
  · intro i; fin_cases i <;> norm_num [v, w, Fin.sum_univ_four] <;> linarith
  · exact exceptionalWidth v b hp hq (by decide +kernel) (by decide +kernel) (by decide +kernel)


private theorem fanPerm (p : Equiv.Perm Coord) (r : Coord → ℝ) (b : Finset Coord → ℤ)
    (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (hs : ∑ i, r i = 2)
    (ha : 1 ≤ r (p 0) + r (p 2)) (hb : 1 ≤ r (p 0) + r (p 3))
    (hp : 2 ≤ b (({0,1} : Finset Coord).map p.toEmbedding))
    (hq : 2 ≤ b (({2,3} : Finset Coord).map p.toEmbedding)) :
    GeoHull 2 r b := by
  apply permuteHull p
  apply fanHull _ _ (fun i => hr _) _ ha hb hp hq
  exact (Equiv.sum_comp p r).trans hs

private theorem alongFirst (r : Coord → ℝ) (b : Finset Coord → ℤ)
    (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (hs : ∑ i, r i = 2)
    (hp : 2 ≤ b {0,1}) (hq : 2 ≤ b {2,3}) : GeoHull 2 r b := by
  have ht : r 0 + r 1 + r 2 + r 3 = 2 := by simpa [Fin.sum_univ_four, add_assoc] using hs
  by_cases x : 1 ≤ r 0 + r 2 <;> by_cases y : 1 ≤ r 0 + r 3
  · exact fanHull r b hr hs x y hp hq
  · let p : Equiv.Perm Coord := (Equiv.swap (0 : Coord) 2).trans (Equiv.swap (1 : Coord) 3)
    have p0 : p 0 = 2 := by decide +kernel
    have p2 : p 2 = 0 := by decide +kernel
    have p3 : p 3 = 1 := by decide +kernel
    exact fanPerm p r b hr hs (by rw [p0,p2]; linarith) (by rw [p0,p3]; linarith)
      (by rw [show ({0, 1} : Finset Coord).map p.toEmbedding = {2, 3} by decide +kernel]; exact hq)
      (by rw [show ({2, 3} : Finset Coord).map p.toEmbedding = {0, 1} by decide +kernel]; exact hp)
  · let p : Equiv.Perm Coord := ((Equiv.swap (0 : Coord) 3).trans (Equiv.swap (1 : Coord) 2)).trans (Equiv.swap (1 : Coord) 0)
    have p0 : p 0 = 3 := by decide +kernel
    have p2 : p 2 = 0 := by decide +kernel
    have p3 : p 3 = 1 := by decide +kernel
    exact fanPerm p r b hr hs (by rw [p0,p2]; linarith) (by rw [p0,p3]; linarith)
      (by rw [show ({0, 1} : Finset Coord).map p.toEmbedding = {2, 3} by decide +kernel]; exact hq)
      (by rw [show ({2, 3} : Finset Coord).map p.toEmbedding = {0, 1} by decide +kernel]; exact hp)
  · let p : Equiv.Perm Coord := (Equiv.swap (0 : Coord) 1)
    have p0 : p 0 = 1 := by decide +kernel
    have p2 : p 2 = 2 := by decide +kernel
    have p3 : p 3 = 3 := by decide +kernel
    exact fanPerm p r b hr hs (by rw [p0,p2]; linarith) (by rw [p0,p3]; linarith)
      (by rw [show ({0, 1} : Finset Coord).map p.toEmbedding = {0, 1} by decide +kernel]; exact hp)
      (by rw [show ({2, 3} : Finset Coord).map p.toEmbedding = {2, 3} by decide +kernel]; exact hq)

private theorem alongPerm (p : Equiv.Perm Coord) (r : Coord → ℝ) (b : Finset Coord → ℤ)
    (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (hs : ∑ i, r i = 2)
    (hp : 2 ≤ b (({0,1} : Finset Coord).map p.toEmbedding))
    (hq : 2 ≤ b (({2,3} : Finset Coord).map p.toEmbedding)) :
    GeoHull 2 r b := by
  apply permuteHull p
  apply alongFirst _ _ (fun i => hr _) _ hp hq
  exact (Equiv.sum_comp p r).trans hs

/-- Decompose the four fractional coordinates into at most four binary vertices.
For residual total two, the permitted complementary pair is a diagonal of the octahedron.
The other three cases are simplices or a triangular boundary face. -/
theorem geom (m : ℤ) (r : Fin 4 → ℝ) (b : Finset (Fin 4) → ℤ)
    (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (hs : ∑ i, r i = (m : ℝ))
    (good : m = 2 → (∀ i, 0 < r i) →
      (2 ≤ b {0,1} ∧ 2 ≤ b {2,3}) ∨ (2 ≤ b {0,2} ∧ 2 ≤ b {1,3}) ∨
      (2 ≤ b {0,3} ∧ 2 ≤ b {1,2})) :
    ∃ (v : Fin 4 → Fin 4 → ℤ) (w : Fin 4 → ℝ),
      (∀ j, ∑ i, v j i = m) ∧ (∀ j i, 0 ≤ v j i ∧ v j i ≤ 1) ∧
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧ (∀ i, r i = ∑ j, w j * (v j i : ℝ)) ∧
      (∀ S : Finset (Fin 4), (∀ j k, (∑ i ∈ S, v j i) ≤ (∑ i ∈ S, v k i) + 1) ∨
                             (∀ j, (∑ i ∈ S, v j i) ≤ b S)) := by
  change GeoHull m r b
  have ha : (0 : ℝ) ≤ (m : ℝ) := by
    rw [← hs]
    exact Finset.sum_nonneg (fun i _ => (hr i).1)
  have hb : (m : ℝ) < 4 := by
    rw [← hs, Fin.sum_univ_four]
    linarith [(hr 0).2, (hr 1).2, (hr 2).2, (hr 3).2]
  have hma : 0 ≤ m := by exact_mod_cast ha
  have hmb : m < 4 := by exact_mod_cast hb
  rcases (show m=0 ∨ m=1 ∨ m=2 ∨ m=3 by omega) with h | h | h | h
  · subst m; exact zeroHull r b hr (by simpa using hs)
  · subst m; exact singleHull r b hr (by simpa using hs)
  · subst m
    have hs2 : ∑ i, r i = 2 := by simpa using hs
    by_cases pos : ∀ i, 0 < r i
    · rcases good rfl pos with h | h | h
      · exact alongFirst r b hr hs2 h.1 h.2
      · let p : Equiv.Perm Coord := (Equiv.swap (1 : Coord) 2)
        exact alongPerm p r b hr hs2
          (by rw [show ({0, 1} : Finset Coord).map p.toEmbedding = {0, 2} by decide +kernel]; exact h.1)
          (by rw [show ({2, 3} : Finset Coord).map p.toEmbedding = {1, 3} by decide +kernel]; exact h.2)
      · let p : Equiv.Perm Coord := (Equiv.swap (1 : Coord) 3)
        exact alongPerm p r b hr hs2
          (by rw [show ({0, 1} : Finset Coord).map p.toEmbedding = {0, 3} by decide +kernel]; exact h.1)
          (by rw [show ({2, 3} : Finset Coord).map p.toEmbedding = {1, 2} by decide +kernel]; exact h.2)

    · push Not at pos
      obtain ⟨i,hi⟩ := pos
      have zi : r i = 0 := le_antisymm hi (hr i).1
      let p : Equiv.Perm Coord := Equiv.swap 0 i
      apply permuteHull p
      apply boundaryHull _ _ (fun j => hr _) _ _
      · exact (Equiv.sum_comp p r).trans hs2
      · simpa [p] using zi
  · subst m; exact tripleHull r b hr (by simpa using hs)

end Donor608

namespace Donor608

lemma blend_le (w : Fin 4 → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (a : Fin 4 → ℤ) (u : ℤ) (ha : ∀ j, a j ≤ u) :
    ∑ j, w j * (a j : ℝ) ≤ (u : ℝ) := by
  calc
    _ ≤ ∑ j, w j * (u : ℝ) := Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast ha j) (hw j))
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]

lemma blend_protect (w : Fin 4 → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (a : Fin 4 → ℤ) (u : ℤ) (h : ∑ j, w j * (a j : ℝ) ≤ (u : ℝ))
    (width : ∀ j k, a j ≤ a k + 1) (j : Fin 4) (hj : 0 < w j) : a j ≤ u := by
  by_contra! bad
  have lows : ∀ k, u ≤ a k := fun k => by have := width j k; omega
  have hl : ∑ k, w k * (u : ℝ) < ∑ k, w k * (a k : ℝ) :=
    Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (by exact_mod_cast lows k) (hw k))
      ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left (by exact_mod_cast bad) hj⟩
  rw [← Finset.sum_mul, hs, one_mul] at hl
  exact (not_lt_of_ge h) hl

lemma blend_subset (w : Fin 4 → ℝ) (z : Fin 4 → Fin 4 → ℤ) (y : Fin 4 → ℝ)
    (hy : ∀ i, y i = ∑ j, w j * (z j i : ℝ)) (S : Finset (Fin 4)) :
    ∑ i ∈ S, y i = ∑ j, w j * ((∑ i ∈ S, z j i : ℤ) : ℝ) := by
  calc
    _ = ∑ i ∈ S, ∑ j, w j * (z j i : ℝ) := Finset.sum_congr rfl (fun i _ => hy i)
    _ = ∑ j, ∑ i ∈ S, w j * (z j i : ℝ) := Finset.sum_comm
    _ = _ := by simp [Finset.mul_sum]

lemma replace_zero (w : Fin 4 → ℝ) (z : Fin 4 → Fin 4 → ℤ) (y : Fin 4 → ℝ)
    (P : (Fin 4 → ℤ) → Prop) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (hy : ∀ i, y i = ∑ j, w j * (z j i : ℝ)) (hp : ∀ j, 0 < w j → P (z j)) :
    ∃ zz : Fin 4 → Fin 4 → ℤ, (∀ j, P (zz j)) ∧ ∀ i, y i = ∑ j, w j * (zz j i : ℝ) := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, 0 < w k := by
    by_contra! h
    have h0 : ∀ k, w k = 0 := fun k => le_antisymm (h k) (hw k)
    simp [h0] at hs
  refine ⟨fun j => if 0 < w j then z j else z k, ?_, ?_⟩
  · intro j
    change P (if 0 < w j then z j else z k)
    split_ifs with h
    · exact hp _ h
    · exact hp _ hk
  · intro i
    rw [hy i]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : 0 < w j
    · simp [h]
    · have h0 : w j = 0 := le_antisymm (le_of_not_gt h) (hw j)
      simp [h0]

def star (u : Finset (Fin 4) → ℤ) (i : Fin 4) : ℤ :=
  (Finset.univ.erase i).sum fun j => u {i,j}

def triangle (u : Finset (Fin 4) → ℤ) (i : Fin 4) : ℤ :=
  (Finset.univ.erase i).sum fun j => u (({i,j} : Finset (Fin 4))ᶜ)

lemma star_vals (u : Finset (Fin 4) → ℤ) (i : Fin 4) :
    star u i = ![u ({0,1} : Finset (Fin 4)) + u ({0,2} : Finset (Fin 4)) + u ({0,3} : Finset (Fin 4)), u ({0,1} : Finset (Fin 4)) + u ({1,2} : Finset (Fin 4)) + u ({1,3} : Finset (Fin 4)), u ({0,2} : Finset (Fin 4)) + u ({1,2} : Finset (Fin 4)) + u ({2,3} : Finset (Fin 4)), u ({0,3} : Finset (Fin 4)) + u ({1,3} : Finset (Fin 4)) + u ({2,3} : Finset (Fin 4))] i := by
  fin_cases i
  · change (Finset.univ.erase (0 : Fin 4)).sum (fun j => u {0,j}) = u ({0,1} : Finset (Fin 4)) + u ({0,2} : Finset (Fin 4)) + u ({0,3} : Finset (Fin 4))
    rw [show (Finset.univ.erase (0 : Fin 4)) = {1,2,3} by decide]
    norm_num [Finset.sum_insert]
    all_goals ring
  · change (Finset.univ.erase (1 : Fin 4)).sum (fun j => u {1,j}) = u ({0,1} : Finset (Fin 4)) + u ({1,2} : Finset (Fin 4)) + u ({1,3} : Finset (Fin 4))
    rw [show (Finset.univ.erase (1 : Fin 4)) = {0,2,3} by decide]
    norm_num [Finset.sum_insert]
    all_goals try rw [show ({1,0} : Finset (Fin 4)) = {0,1} by decide]
    all_goals ring
  · change (Finset.univ.erase (2 : Fin 4)).sum (fun j => u {2,j}) = u ({0,2} : Finset (Fin 4)) + u ({1,2} : Finset (Fin 4)) + u ({2,3} : Finset (Fin 4))
    rw [show (Finset.univ.erase (2 : Fin 4)) = {0,1,3} by decide]
    norm_num [Finset.sum_insert]
    all_goals try rw [show ({2,0} : Finset (Fin 4)) = {0,2} by decide]
    all_goals try rw [show ({2,1} : Finset (Fin 4)) = {1,2} by decide]
    all_goals ring
  · change (Finset.univ.erase (3 : Fin 4)).sum (fun j => u {3,j}) = u ({0,3} : Finset (Fin 4)) + u ({1,3} : Finset (Fin 4)) + u ({2,3} : Finset (Fin 4))
    rw [show (Finset.univ.erase (3 : Fin 4)) = {0,1,2} by decide]
    norm_num [Finset.sum_insert]
    all_goals try rw [show ({3,0} : Finset (Fin 4)) = {0,3} by decide]
    all_goals try rw [show ({3,1} : Finset (Fin 4)) = {1,3} by decide]
    all_goals try rw [show ({3,2} : Finset (Fin 4)) = {2,3} by decide]
    all_goals ring

lemma triangle_vals (u : Finset (Fin 4) → ℤ) (i : Fin 4) :
    triangle u i = ![u ({2,3} : Finset (Fin 4)) + u ({1,3} : Finset (Fin 4)) + u ({1,2} : Finset (Fin 4)), u ({2,3} : Finset (Fin 4)) + u ({0,3} : Finset (Fin 4)) + u ({0,2} : Finset (Fin 4)), u ({1,3} : Finset (Fin 4)) + u ({0,3} : Finset (Fin 4)) + u ({0,1} : Finset (Fin 4)), u ({1,2} : Finset (Fin 4)) + u ({0,2} : Finset (Fin 4)) + u ({0,1} : Finset (Fin 4))] i := by
  fin_cases i
  · change (Finset.univ.erase (0 : Fin 4)).sum (fun j => u (({0,j} : Finset (Fin 4))ᶜ)) = u ({2,3} : Finset (Fin 4)) + u ({1,3} : Finset (Fin 4)) + u ({1,2} : Finset (Fin 4))
    rw [show (Finset.univ.erase (0 : Fin 4)) = {1,2,3} by decide]
    norm_num [Finset.sum_insert]
    all_goals try rw [show (({0,1} : Finset (Fin 4))ᶜ : Finset (Fin 4)) = {2,3} by decide]
    all_goals try rw [show (({0,2} : Finset (Fin 4))ᶜ : Finset (Fin 4)) = {1,3} by decide]
    all_goals try rw [show (({0,3} : Finset (Fin 4))ᶜ : Finset (Fin 4)) = {1,2} by decide]
    all_goals try rw [show (({1} : Finset (Fin 4))ᶜ.erase 0) = {2,3} by decide]
    all_goals try rw [show (({2} : Finset (Fin 4))ᶜ.erase 0) = {1,3} by decide]
    all_goals try rw [show (({3} : Finset (Fin 4))ᶜ.erase 0) = {1,2} by decide]
    all_goals ring
  · change (Finset.univ.erase (1 : Fin 4)).sum (fun j => u (({1,j} : Finset (Fin 4))ᶜ)) = u ({2,3} : Finset (Fin 4)) + u ({0,3} : Finset (Fin 4)) + u ({0,2} : Finset (Fin 4))
    rw [show (Finset.univ.erase (1 : Fin 4)) = {0,2,3} by decide]
    norm_num [Finset.sum_insert]
    all_goals try rw [show (({1,0} : Finset (Fin 4))ᶜ : Finset (Fin 4)) = {2,3} by decide]
    all_goals try rw [show (({1,2} : Finset (Fin 4))ᶜ : Finset (Fin 4)) = {0,3} by decide]
    all_goals try rw [show (({1,3} : Finset (Fin 4))ᶜ : Finset (Fin 4)) = {0,2} by decide]
    all_goals try rw [show (({0} : Finset (Fin 4))ᶜ.erase 1) = {2,3} by decide]
    all_goals try rw [show (({2} : Finset (Fin 4))ᶜ.erase 1) = {0,3} by decide]
    all_goals try rw [show (({3} : Finset (Fin 4))ᶜ.erase 1) = {0,2} by decide]
    all_goals ring
  · change (Finset.univ.erase (2 : Fin 4)).sum (fun j => u (({2,j} : Finset (Fin 4))ᶜ)) = u ({1,3} : Finset (Fin 4)) + u ({0,3} : Finset (Fin 4)) + u ({0,1} : Finset (Fin 4))
    rw [show (Finset.univ.erase (2 : Fin 4)) = {0,1,3} by decide]
    norm_num [Finset.sum_insert]
    all_goals try rw [show (({2,0} : Finset (Fin 4))ᶜ : Finset (Fin 4)) = {1,3} by decide]
    all_goals try rw [show (({2,1} : Finset (Fin 4))ᶜ : Finset (Fin 4)) = {0,3} by decide]
    all_goals try rw [show (({2,3} : Finset (Fin 4))ᶜ : Finset (Fin 4)) = {0,1} by decide]
    all_goals try rw [show (({0} : Finset (Fin 4))ᶜ.erase 2) = {1,3} by decide]
    all_goals try rw [show (({1} : Finset (Fin 4))ᶜ.erase 2) = {0,3} by decide]
    all_goals try rw [show (({3} : Finset (Fin 4))ᶜ.erase 2) = {0,1} by decide]
    all_goals ring
  · change (Finset.univ.erase (3 : Fin 4)).sum (fun j => u (({3,j} : Finset (Fin 4))ᶜ)) = u ({1,2} : Finset (Fin 4)) + u ({0,2} : Finset (Fin 4)) + u ({0,1} : Finset (Fin 4))
    rw [show (Finset.univ.erase (3 : Fin 4)) = {0,1,2} by decide]
    norm_num [Finset.sum_insert]
    all_goals try rw [show (({3,0} : Finset (Fin 4))ᶜ : Finset (Fin 4)) = {1,2} by decide]
    all_goals try rw [show (({3,1} : Finset (Fin 4))ᶜ : Finset (Fin 4)) = {0,2} by decide]
    all_goals try rw [show (({3,2} : Finset (Fin 4))ᶜ : Finset (Fin 4)) = {0,1} by decide]
    all_goals try rw [show (({0} : Finset (Fin 4))ᶜ.erase 3) = {1,2} by decide]
    all_goals try rw [show (({1} : Finset (Fin 4))ᶜ.erase 3) = {0,2} by decide]
    all_goals try rw [show (({2} : Finset (Fin 4))ᶜ.erase 3) = {0,1} by decide]
    all_goals ring

lemma star_id (z : Fin 4 → ℤ) (i : Fin 4) :
    star (fun S => ∑ k ∈ S, z k) i = 2 * z i + ∑ k, z k := by
  rw [star_vals]
  fin_cases i <;> norm_num [Fin.sum_univ_four] <;> ring

lemma triangle_id (z : Fin 4 → ℤ) (i : Fin 4) :
    triangle (fun S => ∑ k ∈ S, z k) i = 2 * ((∑ k, z k) - z i) := by
  rw [triangle_vals]
  fin_cases i <;> norm_num [Fin.sum_univ_four] <;> ring

lemma blend_ge (w : Fin 4 → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (a : Fin 4 → ℤ) (l : ℤ) (ha : ∀ j, l ≤ a j) :
    (l : ℝ) ≤ ∑ j, w j * (a j : ℝ) := by
  calc
    _ = ∑ j, w j * (l : ℝ) := by rw [← Finset.sum_mul, hs, one_mul]
    _ ≤ _ := Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (by exact_mod_cast ha j) (hw j))

lemma protect_lo (w : Fin 4 → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (a : Fin 4 → ℤ) (l : ℤ) (h : (l : ℝ) ≤ ∑ j, w j * (a j : ℝ))
    (width : ∀ j k, a j ≤ a k + 1) (j : Fin 4) (hj : 0 < w j) : l ≤ a j := by
  have hm : ∑ k, w k * ((-a k : ℤ) : ℝ) ≤ ((-l : ℤ) : ℝ) := by
    simpa only [Int.cast_neg, mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] using h
  have hn : ∀ j k, -a j ≤ -a k + 1 := fun j k => by have := width k j; omega
  have hz := blend_protect w hw hs (fun k => -a k) (-l) hm hn j hj
  change -a j ≤ -l at hz
  omega

lemma integer_round (T : ℤ) (u : Finset (Fin 4) → ℤ) (z : Fin 4 → ℤ)
    (hT : ∑ i, z i = T) (hS : ∀ S, (∑ i ∈ S, z i) ≤ u S) (i : Fin 4) :
    z i ≤ (star u i - T) / 2 ∧ T - z i ≤ triangle u i / 2 := by
  have h1 : star (fun S => ∑ k ∈ S, z k) i ≤ star u i :=
    Finset.sum_le_sum (fun j _ => hS {i,j})
  have h2 : triangle (fun S => ∑ k ∈ S, z k) i ≤ triangle u i :=
    Finset.sum_le_sum (fun j _ => hS (({i,j} : Finset (Fin 4))ᶜ))
  rw [star_id, hT] at h1
  rw [triangle_id, hT] at h2
  omega

lemma good_pair (T : ℤ) (u : Finset (Fin 4) → ℤ) (a : Fin 4 → ℤ)
    (b : Finset (Fin 4) → ℤ) (hb : ∀ S, b S = u S - ∑ i ∈ S, a i)
    (hT : T = (∑ i, a i) + 2)
    (hs : ∀ i, T + 2 * (a i + 1) ≤ star u i)
    (ht : ∀ i, 2 * (T - a i) ≤ triangle u i) :
    (2 ≤ b {0,1} ∧ 2 ≤ b {2,3}) ∨ (2 ≤ b {0,2} ∧ 2 ≤ b {1,3}) ∨
      (2 ≤ b {0,3} ∧ 2 ≤ b {1,2}) := by
  have s0 := hs 0
  have s1 := hs 1
  have s2 := hs 2
  have s3 := hs 3
  have t0 := ht 0
  have t1 := ht 1
  have t2 := ht 2
  have t3 := ht 3
  norm_num [star_vals, triangle_vals, Fin.sum_univ_four, hb] at s0 s1 s2 s3 t0 t1 t2 t3 hT ⊢
  omega

def Geometry : Prop :=
  ∀ (m : ℤ) (r : Fin 4 → ℝ) (b : Finset (Fin 4) → ℤ),
    (∀ i, 0 ≤ r i ∧ r i < 1) → (∑ i, r i = (m : ℝ)) →
    (m = 2 → (∀ i, 0 < r i) →
      (2 ≤ b {0,1} ∧ 2 ≤ b {2,3}) ∨ (2 ≤ b {0,2} ∧ 2 ≤ b {1,3}) ∨
      (2 ≤ b {0,3} ∧ 2 ≤ b {1,2})) →
    ∃ (v : Fin 4 → Fin 4 → ℤ) (w : Fin 4 → ℝ),
      (∀ j, ∑ i, v j i = m) ∧ (∀ j i, 0 ≤ v j i ∧ v j i ≤ 1) ∧
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
      (∀ i, r i = ∑ j, w j * (v j i : ℝ)) ∧
      (∀ S : Finset (Fin 4), (∀ j k, (∑ i ∈ S, v j i) ≤ (∑ i ∈ S, v k i) + 1) ∨
                            (∀ j, (∑ i ∈ S, v j i) ≤ b S))

lemma integer_hull (geo : Geometry) (T : ℤ) (u : Finset (Fin 4) → ℤ)
    (lo hi : Fin 4 → ℤ) (y : Fin 4 → ℝ) (hy : ∑ i, y i = (T : ℝ))
    (hS : ∀ S : Finset (Fin 4), (∑ i ∈ S, y i) ≤ (u S : ℝ))
    (hbox : ∀ i, (lo i : ℝ) ≤ y i ∧ y i ≤ (hi i : ℝ))
    (hcut : ∀ i, y i ≤ (((star u i - T) / 2 : ℤ) : ℝ) ∧
                  (T : ℝ) - y i ≤ ((triangle u i / 2 : ℤ) : ℝ)) :
    ∃ (z : Fin 4 → Fin 4 → ℤ) (w : Fin 4 → ℝ),
      (∀ j, ((∑ i, z j i = T) ∧ ∀ S : Finset (Fin 4), (∑ i ∈ S, z j i) ≤ u S) ∧
        ∀ i, lo i ≤ z j i ∧ z j i ≤ hi i) ∧
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧ ∀ i, y i = ∑ j, w j * (z j i : ℝ) := by
  classical
  let a : Fin 4 → ℤ := fun i => ⌊y i⌋
  let r : Fin 4 → ℝ := fun i => y i - (a i : ℝ)
  let m : ℤ := T - ∑ i, a i
  let b : Finset (Fin 4) → ℤ := fun S => u S - ∑ i ∈ S, a i
  have hr : ∀ i, 0 ≤ r i ∧ r i < 1 := by
    intro i
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hm : ∑ i, r i = (m : ℝ) := by simp [r, m, Finset.sum_sub_distrib, hy]
  have good : m = 2 → (∀ i, 0 < r i) →
      (2 ≤ b {0,1} ∧ 2 ≤ b {2,3}) ∨ (2 ≤ b {0,2} ∧ 2 ≤ b {1,3}) ∨
      (2 ≤ b {0,3} ∧ 2 ≤ b {1,2}) := by
    intro hm2 hp
    apply good_pair T u a b (fun _ => rfl) (by dsimp [m] at hm2; omega)
    · intro i
      have hpos := hp i
      change 0 < y i - (a i : ℝ) at hpos
      have hh : (a i : ℝ) < (((star u i - T) / 2 : ℤ) : ℝ) := by linarith [(hcut i).1]
      have hh' : a i < (star u i - T) / 2 := by exact_mod_cast hh
      omega
    · intro i
      have hl : y i < (a i : ℝ) + 1 := Int.lt_floor_add_one _
      have hh : ((T - a i - 1 : ℤ) : ℝ) < ((triangle u i / 2 : ℤ) : ℝ) := by
        push_cast
        linarith [(hcut i).2]
      have hh' : T - a i - 1 < triangle u i / 2 := by exact_mod_cast hh
      omega
  obtain ⟨v, w, hv, hv01, hw, hws, hvr, hwidth⟩ := geo m r b hr hm good
  let z : Fin 4 → Fin 4 → ℤ := fun j i => a i + v j i
  have hyz (i : Fin 4) : y i = ∑ j, w j * (z j i : ℝ) := by
    calc
      _ = (a i : ℝ) + r i := by dsimp [r]; ring
      _ = (∑ j, w j) * (a i : ℝ) + ∑ j, w j * (v j i : ℝ) := by rw [hws, one_mul, ← hvr i]
      _ = _ := by simp [z, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  let P : (Fin 4 → ℤ) → Prop := fun t =>
    ((∑ i, t i = T) ∧ ∀ S : Finset (Fin 4), (∑ i ∈ S, t i) ≤ u S) ∧
      ∀ i, lo i ≤ t i ∧ t i ≤ hi i
  have valid (j : Fin 4) (hj : 0 < w j) : P (z j) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp [z, Finset.sum_add_distrib, hv j, m]
    · intro S
      rcases hwidth S with narrow | bounded
      · apply blend_protect w hw hws (fun k => ∑ i ∈ S, z k i) (u S) _ _ j hj
        · rw [← blend_subset w z y hyz S]
          exact hS S
        · intro l k
          have hd := narrow l k
          simp only [z, Finset.sum_add_distrib]
          omega
      · have hb := bounded j
        dsimp [b] at hb
        simp only [z, Finset.sum_add_distrib]
        omega
    · intro i
      have narrow : ∀ p q, z p i ≤ z q i + 1 := by
        intro p q
        have hp := (hv01 p i).2
        have hq := (hv01 q i).1
        dsimp [z]
        omega
      have low := (hbox i).1
      have high := (hbox i).2
      rw [hyz i] at low high
      exact ⟨protect_lo w hw hws (fun k => z k i) (lo i) low narrow j hj,
        blend_protect w hw hws (fun k => z k i) (hi i) high narrow j hj⟩
  obtain ⟨zz, hzz, hyzz⟩ := replace_zero w z y P hw hws hyz valid
  exact ⟨zz, w, hzz, hw, hws, hyzz⟩

lemma hull_bounds (T : ℤ) (u : Finset (Fin 4) → ℤ) (lo hi : Fin 4 → ℤ)
    (y : Fin 4 → ℝ) (z : Fin 4 → Fin 4 → ℤ) (w : Fin 4 → ℝ)
    (hz : ∀ j, ((∑ i, z j i = T) ∧ ∀ S : Finset (Fin 4), (∑ i ∈ S, z j i) ≤ u S) ∧
      ∀ i, lo i ≤ z j i ∧ z j i ≤ hi i)
    (hw : ∀ j, 0 ≤ w j) (hws : ∑ j, w j = 1) (hy : ∀ i, y i = ∑ j, w j * (z j i : ℝ)) :
    (∑ i, y i = (T : ℝ)) ∧ (∀ S : Finset (Fin 4), (∑ i ∈ S, y i) ≤ (u S : ℝ)) ∧
    (∀ i, (lo i : ℝ) ≤ y i ∧ y i ≤ (hi i : ℝ)) ∧
    (∀ i, y i ≤ (((star u i - T) / 2 : ℤ) : ℝ) ∧
      (T : ℝ) - y i ≤ ((triangle u i / 2 : ℤ) : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [blend_subset w z y hy Finset.univ]
    simp_rw [(hz _).1.1]
    rw [← Finset.sum_mul, hws, one_mul]
  · intro S
    rw [blend_subset w z y hy S]
    exact blend_le w hw hws _ _ (fun j => (hz j).1.2 S)
  · intro i
    rw [hy i]
    exact ⟨blend_ge w hw hws _ _ (fun j => ((hz j).2 i).1),
      blend_le w hw hws _ _ (fun j => ((hz j).2 i).2)⟩
  · intro i
    have bounds (j : Fin 4) := integer_round T u (z j) (hz j).1.1 (hz j).1.2 i
    have hlow := blend_le w hw hws (fun j => T - z j i) (triangle u i / 2) (fun j => (bounds j).2)
    have hx : ∑ j, w j * ((T - z j i : ℤ) : ℝ) = (T : ℝ) - y i := by
      simp only [Int.cast_sub, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hws, one_mul, ← hy i]
    rw [hx] at hlow
    exact ⟨by rw [hy i]; exact blend_le w hw hws _ _ (fun j => (bounds j).1), hlow⟩

end Donor608

open Donor608 in
theorem donor608 :
∀ (T : ℤ) (u : Finset (Fin 4) → ℤ),
  let realizes := fun z : Fin 4 → ℤ =>
    (∑ i, z i) = T ∧ ∀ S : Finset (Fin 4), (∑ i ∈ S, z i) ≤ u S
  let star := fun i : Fin 4 => (Finset.univ.erase i).sum (fun j => u ({i,j} : Finset (Fin 4)))
  let triangle := fun i : Fin 4 => (Finset.univ.erase i).sum (fun j => u (({i,j} : Finset (Fin 4))ᶜ))
  ∀ lo hi : Fin 4 → ℤ, ∀ y : Fin 4 → ℝ,
    ((∑ i, y i) = (T : ℝ) ∧
     (∀ S : Finset (Fin 4), (∑ i ∈ S, y i) ≤ (u S : ℝ)) ∧
     (∀ i, (lo i : ℝ) ≤ y i ∧ y i ≤ (hi i : ℝ)) ∧
     (∀ i, y i ≤ (((star i - T) / 2 : ℤ) : ℝ) ∧
       (T : ℝ) - y i ≤ ((triangle i / 2 : ℤ) : ℝ))) ↔
    ∃ (z : Fin 4 → Fin 4 → ℤ) (w : Fin 4 → ℝ),
      (∀ j, realizes (z j) ∧ ∀ i, lo i ≤ z j i ∧ z j i ≤ hi i) ∧
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
      ∀ i, y i = ∑ j, w j * (z j i : ℝ) := by
  intro T u
  dsimp only
  intro lo hi y
  constructor
  · rintro ⟨hy, hS, hb, hc⟩
    exact integer_hull geom T u lo hi y hy hS hb hc
  · rintro ⟨z, w, hz, hw, hws, hy⟩
    exact hull_bounds T u lo hi y z w hz hw hws hy
-- Adapted from pin 1ff0dd42c4ea39f7a16fe61dfae09b3bbaf7e7f0, lean/PEqualNP/Outside/L_pcx_610.lean.
-- Names are localized; the mathematical statements are retained.

namespace Donor610

def rimStep (u v : Fin 3) : ℤ :=
  if (u.val + 1) % 3 = v.val then 1 else -1

theorem rimStep_mod {u v : Fin 3} (h : u ≠ v) :
    (rimStep u v - (v.val : ℤ) + (u.val : ℤ)) % 3 = 0 ∧ (rimStep u v) % 2 = 1 := by
  fin_cases u <;> fin_cases v <;> first | exact False.elim (h rfl) | decide

def rimPath (a : ℕ → Fin 3) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, rimStep (a i) (a (i + 1))

theorem rimPath_mod (a : ℕ → Fin 3) (n : ℕ) (h : ∀ i < n, a i ≠ a (i + 1)) :
    (rimPath a n - ((a n).val : ℤ) + ((a 0).val : ℤ)) % 3 = 0 ∧
    (rimPath a n - (n : ℤ)) % 2 = 0 := by
  induction n with
  | zero => simp [rimPath]
  | succ n ih =>
    obtain ⟨h3, h2⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨e3, e2⟩ := rimStep_mod (h n (by omega))
    have append : rimPath a (n + 1) = rimPath a n + rimStep (a n) (a (n + 1)) := by
      simp [rimPath, Finset.sum_range_succ]
    rw [append]
    push_cast
    constructor <;> omega

theorem rim_divisible_six (D : ℕ) (rim : ℕ → ℕ → Fin 3)
    (hrim : ∀ i < D, rim i 0 ≠ rim (i + 1) 0 ∧ rim i D ≠ rim (i + 1) D ∧
      rim 0 i ≠ rim 0 (i + 1) ∧ rim D i ≠ rim D (i + 1)) :
    (6 : ℤ) ∣ ∑ i ∈ Finset.range D,
      (rimStep (rim i 0) (rim (i + 1) 0) + rimStep (rim D i) (rim D (i + 1)) -
       rimStep (rim i D) (rim (i + 1) D) - rimStep (rim 0 i) (rim 0 (i + 1))) := by
  have bot := rimPath_mod (fun i => rim i 0) D (fun i hi => (hrim i hi).1)
  have right := rimPath_mod (rim D) D (fun i hi => (hrim i hi).2.2.2)
  have top := rimPath_mod (fun i => rim i D) D (fun i hi => (hrim i hi).2.1)
  have left := rimPath_mod (rim 0) D (fun i hi => (hrim i hi).2.2.1)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  change (6 : ℤ) ∣ rimPath (fun i => rim i 0) D + rimPath (rim D) D -
    rimPath (fun i => rim i D) D - rimPath (rim 0) D
  have h23 : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by decide⟩
  apply h23.mul_dvd <;> apply Int.dvd_of_emod_eq_zero <;> omega

theorem rim_around_divisible_six (D : ℕ) (rim : ℕ → ℕ → Fin 3)
    (hrim : ∀ i < D, rim i 0 ≠ rim (i + 1) 0 ∧ rim i D ≠ rim (i + 1) D ∧
      rim 0 i ≠ rim 0 (i + 1) ∧ rim D i ≠ rim D (i + 1)) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let step := fun (u v : Fin 3) => if (u.val + 1) % 3 = v.val then (1 : Int) else -1
    let dx := fun (f : ℕ → ℕ → Fin 3) x y => step (f x y) (f (x+1) y)
    let dy := fun (f : ℕ → ℕ → Fin 3) x y => step (f x y) (f x (y+1))
    let around := fun (f : ℕ → ℕ → Fin 3) (x y len : Nat) => ∑ i ∈ Finset.range len,
      (dx f (x+i) y + dy f (x+len) (y+i) - dx f (x+i) (y+len) - dy f x (y+i))
    (6 : ℤ) ∣ around rim 0 0 D := by
  simpa [rimStep] using rim_divisible_six D rim hrim

lemma splitSum {F : Type*} [Fintype F] [DecidableEq F] (key : Fin 4 ↪ F)
    (pres : F → ℤ) (z : Fin 4 → ℤ) (A : Finset F) :
    (∑ a ∈ A, Function.extend key z pres a) =
      (∑ i ∈ Finset.univ.filter (fun i => key i ∈ A), z i) +
      ((Finset.univ.filter (fun a : F => a ∉ Finset.univ.image key)).filter
        (fun a => a ∈ A)).sum pres := by
  classical
  let free := Finset.univ.filter (fun i => key i ∈ A)
  let fixed := (Finset.univ.filter (fun a : F => a ∉ Finset.univ.image key)).filter
    (fun a => a ∈ A)
  have hu : free.image key ∪ fixed = A := by
    ext a
    by_cases ha : a ∈ Finset.univ.image key
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      simp [free, fixed, Finset.mem_image, key.injective.eq_iff]
    · have hn : a ∉ free.image key := fun h => ha ((Finset.image_subset_image (Finset.subset_univ free)) h)
      simp only [Finset.mem_union, hn, false_or, fixed, Finset.mem_filter, Finset.mem_univ, true_and, not_false_eq_true, ha]
  have hd : Disjoint (free.image key) fixed := by
    apply Finset.disjoint_left.mpr
    intro a ha hf
    have hout := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
    exact hout ((Finset.image_subset_image (Finset.subset_univ free)) ha)
  calc
    _ = ∑ a ∈ free.image key ∪ fixed, Function.extend key z pres a := by rw [hu]
    _ = _ := by
      rw [Finset.sum_union hd, Finset.sum_image (fun _ _ _ _ h => key.injective h)]
      apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl
        exact fun i _ => key.injective.extend_apply z pres i
      · apply Finset.sum_congr rfl
        intro a ha
        apply Function.extend_apply'
        rintro ⟨i, rfl⟩
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))

lemma sixExact {c : ℤ} (h : 6 ∣ c) : 6 * (c / 6) = c := by
  obtain ⟨n, hn⟩ := h
  omega

lemma totalSix {a b c : ℤ} (h : 6 * (c / 6) = c) :
    6 * (a + b) = c ↔ a = c / 6 - b := by omega

lemma cutSix {a b c : ℤ} (h : 6 * (a + b) ≤ c) :
    a ≤ (c - 6 * b) / 6 := by omega

lemma liftCut {a b c m : ℤ} (h : a ≤ m / 6) (hm : m ≤ c - 6 * b) :
    6 * (a + b) ≤ c := by omega

def fourDecEq : DecidableEq (Fin 4) := inferInstance

lemma fourDecEq_eq : (fun a b : Fin 4 => Classical.propDecidable (a = b)) = fourDecEq :=
  Subsingleton.elim _ _

end Donor610

open Donor610

theorem donor610 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ s b l : Nat, 2 ≤ s → 0 < b → 2 ≤ l →
  let p := b+l
  let D := s*p+b
  let C := Nat → Nat → Fin 3
  let F := Fin s × Fin s
  let mesh := fun (x y : Nat) => x % p ≤ b ∨ y % p ≤ b
  let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let step := fun (u v : Fin 3) => if (u.val+1) % 3 = v.val then (1 : Int) else -1
  let dx := fun (f : C) x y => step (f x y) (f (x+1) y)
  let dy := fun (f : C) x y => step (f x y) (f x (y+1))
  let around := fun (f : C) (x y len : Nat) => ∑ i ∈ Finset.range len,
    (dx f (x+i) y + dy f (x+len) (y+i) - dx f (x+i) (y+len) - dy f x (y+i))
  let loc := fun a : F => (a.1.val*p+b, a.2.val*p+b)
  let cells := (Finset.range D) ×ˢ (Finset.range D)
  let region := fun (U : Finset (Nat × Nat)) => U ⊆ cells ∧ ∀ a : F,
    ∀ x < l, ∀ y < l, ((loc a).1+x,(loc a).2+y) ∈ U ↔ loc a ∈ U
  let crossed := fun (U : Finset (Nat × Nat)) (v w : Nat × Nat) =>
    if (v ∈ U ↔ w ∈ U) then (0 : Int) else 1
  let boundary := fun U : Finset (Nat × Nat) => ∑ v ∈ cells,
    ((if v.1+1 < D then crossed U v (v.1+1,v.2) else 0) +
     (if v.2+1 < D then crossed U v (v.1,v.2+1) else 0))
  ∀ rim : C, (∀ i < D, rim i 0 ≠ rim (i+1) 0 ∧ rim i D ≠ rim (i+1) D ∧
    rim 0 i ≠ rim 0 (i+1) ∧ rim D i ≠ rim D (i+1)) →
  let charge := fun U : Finset (Nat × Nat) => boundary U + ∑ i ∈ Finset.range D,
    ((if (i,0) ∈ U then dx rim i 0 else 0) + (if (D-1,i) ∈ U then dy rim D i else 0) -
     (if (i,D-1) ∈ U then dx rim i D else 0) - (if (0,i) ∈ U then dy rim 0 i else 0))
  ∀ (key : Fin 4 ↪ F) (pres : F → ℤ),
  let off := Finset.univ.filter (fun a : F => a ∉ Finset.univ.image key)
  let T := around rim 0 0 D / 6 - off.sum pres
  let mask := fun U : Finset (Nat × Nat) => Finset.univ.filter (fun i : Fin 4 => loc (key i) ∈ U)
  let score := fun U : Finset (Nat × Nat) => charge U - 6 * (off.filter (fun a => loc a ∈ U)).sum pres
  let realizes := fun z : Fin 4 → ℤ => ∃ f : C, legal f ∧
    (∀ i ≤ D, f i 0 = rim i 0 ∧ f i D = rim i D ∧ f 0 i = rim 0 i ∧ f D i = rim D i) ∧
    (∀ a ∈ off, around f (loc a).1 (loc a).2 l = 6 * pres a) ∧
    ∀ i, around f (loc (key i)).1 (loc (key i)).2 l = 6 * z i
  ∃ pick : Finset (Fin 4) → Finset (Nat × Nat),
    (∀ S, region (pick S) ∧ mask (pick S) = S ∧
      ∀ U, region U → mask U = S → score (pick S) ≤ score U) ∧
    let u := fun S => score (pick S) / 6
    let star := fun i : Fin 4 => (Finset.univ.erase i).sum (fun j => u ({i,j} : Finset (Fin 4)))
    let triangle := fun i : Fin 4 => (Finset.univ.erase i).sum (fun j => u (({i,j} : Finset (Fin 4))ᶜ))
    ∀ lo hi : Fin 4 → ℤ, ∀ y : Fin 4 → ℝ,
      ((∑ i, y i) = (T : ℝ) ∧
       (∀ S : Finset (Fin 4), (∑ i ∈ S, y i) ≤ (u S : ℝ)) ∧
       (∀ i, (lo i : ℝ) ≤ y i ∧ y i ≤ (hi i : ℝ)) ∧
       (∀ i, y i ≤ (((star i - T) / 2 : ℤ) : ℝ) ∧
         (T : ℝ) - y i ≤ ((triangle i / 2 : ℤ) : ℝ))) ↔
      ∃ (z : Fin 4 → Fin 4 → ℤ) (w : Fin 4 → ℝ),
        (∀ j, realizes (z j) ∧ ∀ i, lo i ≤ z j i ∧ z j i ≤ hi i) ∧
        (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
        ∀ i, y i = ∑ j, w j * (z j i : ℝ)) := by
  classical
  intro s b l hs hb hl p D C F mesh legal step dx dy around loc cells region crossed boundary rim hrim charge key pres off T mask score realizes
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let holes := fun U : Finset (Nat × Nat) => Finset.univ.filter (fun a : F => loc a ∈ U)
  let full := fun x : F → ℤ => ∃ f : C, legal f ∧
    (∀ i ≤ D, f i 0 = rim i 0 ∧ f i D = rim i D ∧ f 0 i = rim 0 i ∧ f D i = rim D i) ∧
    ∀ a : F, around f (loc a).1 (loc a).2 l = 6 * x a
  have base : ∃ big : Finset F → Finset (Nat × Nat),
      (∀ A, region (big A) ∧ holes (big A) = A ∧
        ∀ U, region U → holes U = A → charge (big A) ≤ charge U) ∧
      ∀ x, full x ↔ 6 * (∑ a, x a) = around rim 0 0 D ∧
        ∀ A, 6 * (∑ a ∈ A, x a) ≤ charge (big A) :=
    donor2130 s b l hs hb hl rim hrim
  obtain ⟨big, hbig, hcrit⟩ := base
  have hmask (U : Finset (Nat × Nat)) (i : Fin 4) : i ∈ mask U ↔ key i ∈ holes U := by
    simp [mask, holes]
  have mins (S : Finset (Fin 4)) : ∃ V, region V ∧ mask V = S ∧
      ∀ U, region U → mask U = S → score V ≤ score U := by
    let candidates := cells.powerset.filter (fun U => region U ∧ mask U = S)
    have hmember (U) (hU : region U) (hm : mask U = S) : U ∈ candidates :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hU.1, hU, hm⟩
    let A := S.image key
    have hm : mask (big A) = S := by
      ext i
      rw [hmask, (hbig A).2.1]
      simp [A, Finset.mem_image, key.injective.eq_iff]
    obtain ⟨V, hV, hmin⟩ := Finset.exists_min_image candidates score
      ⟨big A, hmember _ (hbig A).1 hm⟩
    obtain ⟨hr, hm⟩ := (Finset.mem_filter.mp hV).2
    exact ⟨V, hr, hm, fun U hU he => hmin U (hmember U hU he)⟩
  choose pick hregion hpMask hmin using mins
  refine ⟨pick, fun S => ⟨hregion S, hpMask S, hmin S⟩, ?_⟩
  let extend := fun z : Fin 4 → ℤ => Function.extend key z pres
  have atKey (z) (i) : extend z (key i) = z i := key.injective.extend_apply z pres i
  have atOff (z) (a) (ha : a ∈ off) : extend z a = pres a := by
    apply Function.extend_apply'
    rintro ⟨i, rfl⟩
    exact (Finset.mem_filter.mp ha).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have realize (z) : realizes z ↔ full (extend z) := by
    constructor
    · rintro ⟨f, hlegal, hboundary, hfixed, hfree⟩
      refine ⟨f, hlegal, hboundary, fun a => ?_⟩
      by_cases ha : a ∈ Finset.univ.image key
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        simpa only [atKey] using hfree i
      · have h : a ∈ off := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
        simpa only [atOff z a h] using hfixed a h
    · rintro ⟨f, hlegal, hboundary, hall⟩
      exact ⟨f, hlegal, hboundary, fun a ha => (hall a).trans (by rw [atOff z a ha]),
        fun i => (hall (key i)).trans (by rw [atKey])⟩
  have total (z) : (∑ a, extend z a) = (∑ i, z i) + off.sum pres := by
    simpa [extend, off] using Donor610.splitSum key pres z Finset.univ
  have onRegion (z) (U : Finset (Nat × Nat)) :
      (∑ a ∈ holes U, extend z a) = (mask U).sum z + (off.filter (fun a => loc a ∈ U)).sum pres := by
    simpa [extend, holes, mask, off] using Donor610.splitSum key pres z (holes U)
  have regionCuts (x : F → ℤ) : full x ↔ 6 * (∑ a, x a) = around rim 0 0 D ∧
      ∀ U, region U → 6 * (∑ a ∈ holes U, x a) ≤ charge U := by
    rw [hcrit]
    constructor
    · rintro ⟨ht, h⟩
      exact ⟨ht, fun U hu => le_trans (h (holes U)) ((hbig (holes U)).2.2 U hu rfl)⟩
    · rintro ⟨ht, h⟩
      exact ⟨ht, fun A => by simpa only [(hbig A).2.1] using h (big A) (hbig A).1⟩
  have hwind : 6 * (around rim 0 0 D / 6) = around rim 0 0 D := by
    exact sixExact (rim_around_divisible_six D rim hrim)
  have project (z) : realizes z ↔ (∑ i, z i) = T ∧
      ∀ S : Finset (Fin 4), S.sum z ≤ score (pick S) / 6 := by
    rw [realize, regionCuts, total]
    constructor
    · rintro ⟨ht, h⟩
      refine ⟨(totalSix hwind).mp ht, fun S => ?_⟩
      have hc := h (pick S) (hregion S)
      rw [onRegion, hpMask] at hc
      exact cutSix hc
    · rintro ⟨ht, h⟩
      refine ⟨(totalSix hwind).mpr ht, fun U hu => ?_⟩
      rw [onRegion]
      have hc := h (mask U)
      have hm := hmin (mask U) U hu rfl
      exact liftCut hc hm
  intro u star triangle lo hi y
  simp only [project, star, triangle]
  rw [fourDecEq_eq]
  exact donor608 T u lo hi y



lemma interpolationHull
    (P : (Fin 4 → ℤ) → Prop) (T : ℝ)
    (u : Finset (Fin 4) → ℝ) (U L : Fin 4 → ℝ)
    (hull : ∀ lo hi : Fin 4 → ℤ, ∀ y : Fin 4 → ℝ,
      ((∑ i, y i) = T ∧
       (∀ S : Finset (Fin 4), (∑ i ∈ S, y i) ≤ u S) ∧
       (∀ i, (lo i : ℝ) ≤ y i ∧ y i ≤ (hi i : ℝ)) ∧
       (∀ i, y i ≤ U i ∧ T - y i ≤ L i)) ↔
      ∃ (z : Fin 4 → Fin 4 → ℤ) (w : Fin 4 → ℝ),
        (∀ j, P (z j) ∧ ∀ i, lo i ≤ z j i ∧ z j i ≤ hi i) ∧
        (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
        ∀ i, y i = ∑ j, w j * (z j i : ℝ)) :
    ∀ (lo hi a g : Fin 4 → ℤ) (θ : ℝ), P a → P g → 0 ≤ θ → θ ≤ 1 →
      (∀ i, (lo i : ℝ) ≤ (1-θ)*(a i : ℝ)+θ*(g i : ℝ) ∧
        (1-θ)*(a i : ℝ)+θ*(g i : ℝ) ≤ (hi i : ℝ)) →
      ∃ (z : Fin 4 → Fin 4 → ℤ) (w : Fin 4 → ℝ),
        (∀ j, P (z j) ∧ ∀ i, lo i ≤ z j i ∧ z j i ≤ hi i) ∧
        (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
        ∀ i, (1-θ)*(a i : ℝ)+θ*(g i : ℝ) = ∑ j, w j * (z j i : ℝ) := by
  classical
  have endpoint (a : Fin 4 → ℤ) (ha : P a) :
      (∑ i, (a i : ℝ)) = T ∧
      (∀ S : Finset (Fin 4), (∑ i ∈ S, (a i : ℝ)) ≤ u S) ∧
      (∀ i, (a i : ℝ) ≤ U i ∧ T - (a i : ℝ) ≤ L i) := by
    have h := (hull a a (fun i => (a i : ℝ))).mpr
      ⟨fun _ => a, fun j => if j = 0 then 1 else 0,
       fun _ => ⟨ha, fun _ => ⟨le_rfl, le_rfl⟩⟩,
       fun j => by dsimp; split_ifs <;> norm_num,
       by simp,
       fun i => by simp⟩
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  intro lo hi a g θ ha hg hθ hθ1 hb
  obtain ⟨haT, haS, haB⟩ := endpoint a ha
  obtain ⟨hgT, hgS, hgB⟩ := endpoint g hg
  apply (hull lo hi _).mp
  have hpos : 0 ≤ 1-θ := sub_nonneg.mpr hθ1
  have sumMix (S : Finset (Fin 4)) :
      (∑ i ∈ S, ((1-θ)*(a i : ℝ)+θ*(g i : ℝ))) =
        (1-θ)*(∑ i ∈ S, (a i : ℝ))+θ*(∑ i ∈ S, (g i : ℝ)) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  refine ⟨?_, ?_, hb, ?_⟩
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, haT, hgT]
    ring
  · intro S
    rw [sumMix]
    have h1 := mul_le_mul_of_nonneg_left (haS S) hpos
    have h2 := mul_le_mul_of_nonneg_left (hgS S) hθ
    nlinarith
  · intro i
    have h1 := mul_le_mul_of_nonneg_left (haB i).1 hpos
    have h2 := mul_le_mul_of_nonneg_left (hgB i).1 hθ
    have h3 := mul_le_mul_of_nonneg_left (haB i).2 hpos
    have h4 := mul_le_mul_of_nonneg_left (hgB i).2 hθ
    constructor <;> nlinarith



/-- The integer sup distance used by the path construction. -/
def pathDist (z w : Fin 4 → ℤ) : ℕ :=
  Finset.univ.sup (fun i => (z i - w i).natAbs)

/-- The linear objective used by the path construction. -/
def pathValue (c : Fin 4 → ℝ) (z : Fin 4 → ℤ) : ℝ :=
  ∑ i, c i * (z i : ℝ)

private theorem pathDist_eq_zero {a g : Fin 4 → ℤ}
    (h : pathDist a g = 0) : a = g := by
  funext i
  have hi : (a i - g i).natAbs ≤ pathDist a g := by
    exact Finset.le_sup (f := fun j => (a j - g j).natAbs) (Finset.mem_univ i)
  have hz : (a i - g i).natAbs = 0 := by omega
  exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz)

/-- A distance-decreasing one-step improvement produces the entire prescribed path.
The maximizing hypothesis is included so this theorem can be applied directly with
its geometric one-step counterpart; the induction itself only needs the steps. -/
theorem path_of_unit_steps
    (P : (Fin 4 → ℤ) → Prop) (c : Fin 4 → ℝ) (g : Fin 4 → ℤ)
    (hg : P g)
    (_hmax : ∀ z, P z → pathValue c z ≤ pathValue c g)
    (hstep : ∀ a, P a → 0 < pathDist a g →
      ∃ b, P b ∧ pathDist b g = pathDist a g - 1 ∧ pathDist a b = 1 ∧
        (∀ i, min (a i) (g i) ≤ b i ∧ b i ≤ max (a i) (g i)) ∧
        pathValue c g - pathValue c a ≤
          (pathDist a g : ℝ) * (pathValue c b - pathValue c a))
    (a : Fin 4 → ℤ) (ha : P a) :
    ∃ v : ℕ → Fin 4 → ℤ,
      v 0 = a ∧ v (pathDist a g) = g ∧
      (∀ t ≤ pathDist a g, P (v t) ∧
        pathDist (v t) g = pathDist a g - t) ∧
      ∀ t < pathDist a g, pathDist (v t) (v (t + 1)) = 1 ∧
        (∀ i, min (v t i) (g i) ≤ v (t + 1) i ∧
          v (t + 1) i ≤ max (v t i) (g i)) ∧
        pathValue c g - pathValue c (v t) ≤
          ((pathDist a g - t : ℕ) : ℝ) *
            (pathValue c (v (t + 1)) - pathValue c (v t)) := by
  suffices H : ∀ n : ℕ, ∀ a : Fin 4 → ℤ, P a → pathDist a g = n →
      ∃ v : ℕ → Fin 4 → ℤ,
        v 0 = a ∧ v n = g ∧
        (∀ t ≤ n, P (v t) ∧ pathDist (v t) g = n - t) ∧
        ∀ t < n, pathDist (v t) (v (t + 1)) = 1 ∧
          (∀ i, min (v t i) (g i) ≤ v (t + 1) i ∧
            v (t + 1) i ≤ max (v t i) (g i)) ∧
          pathValue c g - pathValue c (v t) ≤
            ((n - t : ℕ) : ℝ) *
              (pathValue c (v (t + 1)) - pathValue c (v t)) from
    H (pathDist a g) a ha rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a ha hdist
    cases n with
    | zero =>
      have hag : a = g := pathDist_eq_zero hdist
      refine ⟨fun _ => a, rfl, hag, ?_, ?_⟩
      · intro t ht
        have ht0 : t = 0 := by omega
        subst t
        exact ⟨ha, hdist⟩
      · intro t ht
        omega
    | succ n =>
      have hpos : 0 < pathDist a g := by omega
      obtain ⟨b, hb, hbg, hab, hbox, hgain⟩ := hstep a ha hpos
      have hbDist : pathDist b g = n := by omega
      obtain ⟨w, hw0, hwn, hwP, hwStep⟩ :=
        ih n (Nat.lt_succ_self n) b hb hbDist
      let v : ℕ → Fin 4 → ℤ := fun t =>
        match t with
        | 0 => a
        | k + 1 => w k
      refine ⟨v, rfl, ?_, ?_, ?_⟩
      · exact hwn
      · intro t ht
        cases t with
        | zero =>
          exact ⟨ha, by simpa using hdist⟩
        | succ t =>
          have ht' : t ≤ n := by omega
          simpa only [v, Nat.succ_sub_succ_eq_sub] using hwP t ht'
      · intro t ht
        cases t with
        | zero =>
          have hv1 : v (0 + 1) = b := hw0
          change pathDist a (v (0 + 1)) = 1 ∧
            (∀ i, min (a i) (g i) ≤ v (0 + 1) i ∧
              v (0 + 1) i ≤ max (a i) (g i)) ∧
            pathValue c g - pathValue c a ≤
              ((n + 1 - 0 : ℕ) : ℝ) *
                (pathValue c (v (0 + 1)) - pathValue c a)
          rw [hv1]
          refine ⟨hab, hbox, ?_⟩
          simpa only [hdist, Nat.sub_zero] using hgain
        | succ t =>
          have ht' : t < n := by omega
          simpa only [v, Nat.succ_sub_succ_eq_sub] using hwStep t ht'


lemma fitsInterpolation
    (P : (Fin 4 → ℤ) → Prop) (lo hi : Fin 4 → ℤ)
    (h : ∀ (blo bhi a g : Fin 4 → ℤ) (θ : ℝ), P a → P g → 0 ≤ θ → θ ≤ 1 →
      (∀ i, (blo i : ℝ) ≤ (1-θ)*(a i : ℝ)+θ*(g i : ℝ) ∧
        (1-θ)*(a i : ℝ)+θ*(g i : ℝ) ≤ (bhi i : ℝ)) →
      ∃ (z : Fin 4 → Fin 4 → ℤ) (w : Fin 4 → ℝ),
        (∀ j, P (z j) ∧ ∀ i, blo i ≤ z j i ∧ z j i ≤ bhi i) ∧
        (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
        ∀ i, (1-θ)*(a i : ℝ)+θ*(g i : ℝ) = ∑ j, w j * (z j i : ℝ)) :
    let Q := fun z => P z ∧ ∀ i, lo i ≤ z i ∧ z i ≤ hi i
    ∀ (blo bhi a g : Fin 4 → ℤ) (θ : ℝ), Q a → Q g → 0 ≤ θ → θ ≤ 1 →
      (∀ i, (blo i : ℝ) ≤ (1-θ)*(a i : ℝ)+θ*(g i : ℝ) ∧
        (1-θ)*(a i : ℝ)+θ*(g i : ℝ) ≤ (bhi i : ℝ)) →
      ∃ (z : Fin 4 → Fin 4 → ℤ) (w : Fin 4 → ℝ),
        (∀ j, Q (z j) ∧ ∀ i, blo i ≤ z j i ∧ z j i ≤ bhi i) ∧
        (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
        ∀ i, (1-θ)*(a i : ℝ)+θ*(g i : ℝ) = ∑ j, w j * (z j i : ℝ) := by
  intro Q blo bhi a g θ ha hg ht ht1 hb
  have hpos : 0 ≤ 1-θ := sub_nonneg.mpr ht1
  have hbox : ∀ i, ((max (blo i) (lo i) : ℤ) : ℝ) ≤
      (1-θ)*(a i : ℝ)+θ*(g i : ℝ) ∧
      (1-θ)*(a i : ℝ)+θ*(g i : ℝ) ≤ ((min (bhi i) (hi i) : ℤ) : ℝ) := by
    intro i
    have haL : (lo i : ℝ) ≤ (a i : ℝ) := by exact_mod_cast (ha.2 i).1
    have hgL : (lo i : ℝ) ≤ (g i : ℝ) := by exact_mod_cast (hg.2 i).1
    have haH : (a i : ℝ) ≤ (hi i : ℝ) := by exact_mod_cast (ha.2 i).2
    have hgH : (g i : ℝ) ≤ (hi i : ℝ) := by exact_mod_cast (hg.2 i).2
    have h1 := mul_le_mul_of_nonneg_left haL hpos
    have h2 := mul_le_mul_of_nonneg_left hgL ht
    have h3 := mul_le_mul_of_nonneg_left haH hpos
    have h4 := mul_le_mul_of_nonneg_left hgH ht
    rw [Int.cast_max, Int.cast_min]
    exact ⟨max_le (hb i).1 (by nlinarith), le_min (hb i).2 (by nlinarith)⟩
  obtain ⟨z, w, hz, hw, hs, he⟩ := h (fun i => max (blo i) (lo i))
    (fun i => min (bhi i) (hi i)) a g θ ha.1 hg.1 ht ht1 hbox
  refine ⟨z, w, fun j => ?_, hw, hs, he⟩
  refine ⟨⟨(hz j).1, fun i => ?_⟩, fun i => ?_⟩
  · exact ⟨le_trans (le_max_right _ _) ((hz j).2 i).1,
      le_trans ((hz j).2 i).2 (min_le_right _ _)⟩
  · exact ⟨le_trans (le_max_left _ _) ((hz j).2 i).1,
      le_trans ((hz j).2 i).2 (min_le_left _ _)⟩


abbrev Point := Fin 4 → ℤ

def dist (a b : Point) : ℕ :=
  Finset.univ.sup (fun i => (a i - b i).natAbs)

def value (c : Fin 4 → ℝ) (a : Point) : ℝ :=
  ∑ i, c i * (a i : ℝ)

/-- Uniform boxed convex-hull property, restricted to points on feasible segments. -/
def BoxHull (P : Point → Prop) : Prop :=
  ∀ (lo hi : Point) (a g : Point) (θ : ℝ),
    P a → P g → 0 ≤ θ → θ ≤ 1 →
    (∀ i, (lo i : ℝ) ≤ (1 - θ) * (a i : ℝ) + θ * (g i : ℝ) ∧
      (1 - θ) * (a i : ℝ) + θ * (g i : ℝ) ≤ (hi i : ℝ)) →
    ∃ (z : Fin 4 → Point) (w : Fin 4 → ℝ),
      (∀ j, P (z j) ∧ ∀ i, lo i ≤ z j i ∧ z j i ≤ hi i) ∧
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
      ∀ i, (1 - θ) * (a i : ℝ) + θ * (g i : ℝ) =
        ∑ j, w j * (z j i : ℝ)

lemma natAbs_le_bounds (x : ℤ) (n : ℕ) :
    x.natAbs ≤ n ↔ -(n : ℤ) ≤ x ∧ x ≤ (n : ℤ) := by
  rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, abs_le]

lemma coordinate_dist_le (a b : Point) (i : Fin 4) :
    (a i - b i).natAbs ≤ dist a b :=
  Finset.le_sup (f := fun j => (a j - b j).natAbs) (Finset.mem_univ i)

lemma dist_triangle (a b g : Point) : dist a g ≤ dist a b + dist b g := by
  apply Finset.sup_le
  intro i hi
  apply (natAbs_le_bounds _ _).mpr
  obtain ⟨ha, ha'⟩ := (natAbs_le_bounds _ _).mp (coordinate_dist_le a b i)
  obtain ⟨hb, hb'⟩ := (natAbs_le_bounds _ _).mp (coordinate_dist_le b g i)
  constructor <;> push_cast <;> omega

private lemma real_cancel_positive (D X Y : ℝ) (hp : 0 < D)
    (h : D * X ≤ D * Y) : X ≤ Y := by
  by_contra hn
  have hxy : 0 < X - Y := sub_pos.mpr (lt_of_not_ge hn)
  have hprod : 0 < D * (X - Y) := mul_pos hp hxy
  nlinarith

private lemma real_step_bounds (A G D : ℝ) (hD : 1 ≤ D)
    (hlo : -D ≤ A - G) (hhi : A - G ≤ D) :
    let Y := (1 - 1 / D) * A + (1 / D) * G
    min A G ≤ Y ∧ Y ≤ max A G ∧
      A - 1 ≤ Y ∧ Y ≤ A + 1 ∧
      G - (D - 1) ≤ Y ∧ Y ≤ G + (D - 1) := by
  let Y := (1 - 1 / D) * A + (1 / D) * G
  change min A G ≤ Y ∧ Y ≤ max A G ∧
    A - 1 ≤ Y ∧ Y ≤ A + 1 ∧
    G - (D - 1) ≤ Y ∧ Y ≤ G + (D - 1)
  have hp : 0 < D := by linarith
  have hk : 0 ≤ D - 1 := by linarith
  have hy : D * Y = (D - 1) * A + G := by
    dsimp [Y]
    field_simp [ne_of_gt hp]
    <;> ring
  have hbetween : min A G ≤ Y ∧ Y ≤ max A G := by
    rcases le_total A G with h | h
    · rw [min_eq_left h, max_eq_right h]
      constructor
      · apply real_cancel_positive D _ _ hp
        nlinarith
      · apply real_cancel_positive D _ _ hp
        nlinarith [mul_nonneg hk (sub_nonneg.mpr h)]
    · rw [min_eq_right h, max_eq_left h]
      constructor
      · apply real_cancel_positive D _ _ hp
        nlinarith [mul_nonneg hk (sub_nonneg.mpr h)]
      · apply real_cancel_positive D _ _ hp
        nlinarith
  refine ⟨hbetween.1, hbetween.2, ?_, ?_, ?_, ?_⟩
  · apply real_cancel_positive D _ _ hp
    nlinarith
  · apply real_cancel_positive D _ _ hp
    nlinarith
  · apply real_cancel_positive D _ _ hp
    have h : 0 ≤ D - G + A := by linarith
    nlinarith [mul_nonneg hk h]
  · apply real_cancel_positive D _ _ hp
    have h : 0 ≤ D + G - A := by linarith
    nlinarith [mul_nonneg hk h]

/-- A boxed hull supplies a unit geodesic step with at least the average
objective improvement toward any other feasible point. No optimality assumption
on the endpoint is needed. -/
theorem unitStep_of_boxHull {P : Point → Prop} (hull : BoxHull P)
    (c : Fin 4 → ℝ) (a g : Point) (ha : P a) (hg : P g)
    (hd : 0 < dist a g) :
    ∃ b : Point, P b ∧ dist a b = 1 ∧ dist b g = dist a g - 1 ∧
      (∀ i, min (a i) (g i) ≤ b i ∧ b i ≤ max (a i) (g i)) ∧
      (value c g - value c a) / (dist a g : ℝ) ≤ value c b - value c a := by
  classical
  let d := dist a g
  let θ : ℝ := 1 / (d : ℝ)
  let lo : Point := fun i =>
    max (min (a i) (g i)) (max (a i - 1) (g i - ((d - 1 : ℕ) : ℤ)))
  let hi : Point := fun i =>
    min (max (a i) (g i)) (min (a i + 1) (g i + ((d - 1 : ℕ) : ℤ)))
  have hdNat : 1 ≤ d := by dsimp [d]; omega
  have hdReal : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdNat
  have hdPos : (0 : ℝ) < (d : ℝ) := by linarith
  have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ1 : θ ≤ 1 := by
    dsimp [θ]
    apply (div_le_iff₀ hdPos).mpr
    linarith
  have hpred : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hdNat]
    norm_num
  have hybox : ∀ i,
      (lo i : ℝ) ≤ (1 - θ) * (a i : ℝ) + θ * (g i : ℝ) ∧
      (1 - θ) * (a i : ℝ) + θ * (g i : ℝ) ≤ (hi i : ℝ) := by
    intro i
    have hcoord := (natAbs_le_bounds _ _).mp (coordinate_dist_le a g i)
    have hl : -(d : ℝ) ≤ (a i : ℝ) - (g i : ℝ) := by
      exact_mod_cast hcoord.1
    have hu : (a i : ℝ) - (g i : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast hcoord.2
    obtain ⟨hmin, hmax, hal, hau, hgl, hgu⟩ :=
      real_step_bounds (a i : ℝ) (g i : ℝ) (d : ℝ) hdReal hl hu
    dsimp [lo, hi, θ]
    simp only [Int.cast_max, Int.cast_min, Int.cast_sub, Int.cast_add,
      Int.cast_one, Int.cast_natCast, hpred]
    exact ⟨max_le hmin (max_le hal hgl), le_min hmax (le_min hau hgu)⟩
  obtain ⟨z, w, hz, hw, hsum, hy⟩ := hull lo hi a g θ ha hg hθ0 hθ1 hybox
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin 4 => value c (z j)) (by simp)
  have havg : (1 - θ) * value c a + θ * value c g =
      ∑ k, w k * value c (z k) := by
    calc
      _ = ∑ i, ((1 - θ) * (c i * (a i : ℝ)) +
          θ * (c i * (g i : ℝ))) := by
        simp only [value, Finset.mul_sum, Finset.sum_add_distrib]
      _ = ∑ i, c i * ((1 - θ) * (a i : ℝ) + θ * (g i : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = ∑ i, c i * (∑ k, w k * (z k i : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hy i]
      _ = ∑ k, w k * value c (z k) := by
        simp only [Finset.mul_sum, value]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k hk
        apply Finset.sum_congr rfl
        intro i hi
        ring
  have hgain : (1 - θ) * value c a + θ * value c g ≤ value c (z j) := by
    rw [havg]
    calc
      _ ≤ ∑ k, w k * value c (z j) := by
        apply Finset.sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_left (hmax k (Finset.mem_univ k)) (hw k)
      _ = value c (z j) := by rw [← Finset.sum_mul, hsum, one_mul]
  let b := z j
  have hb : ∀ i, lo i ≤ b i ∧ b i ≤ hi i := (hz j).2
  have hab : dist a b ≤ 1 := by
    apply Finset.sup_le
    intro i hi
    apply (natAbs_le_bounds _ _).mpr
    have h1 : a i - 1 ≤ b i :=
      (le_trans (le_max_left _ _) (le_max_right _ _)).trans (hb i).1
    have h2 : b i ≤ a i + 1 :=
      (hb i).2.trans (le_trans (min_le_right _ _) (min_le_left _ _))
    constructor <;> norm_num <;> omega
  have hbg : dist b g ≤ d - 1 := by
    apply Finset.sup_le
    intro i hi
    apply (natAbs_le_bounds _ _).mpr
    have h1 : g i - ((d - 1 : ℕ) : ℤ) ≤ b i :=
      (le_trans (le_max_right _ _) (le_max_right _ _)).trans (hb i).1
    have h2 : b i ≤ g i + ((d - 1 : ℕ) : ℤ) :=
      (hb i).2.trans (le_trans (min_le_right _ _) (min_le_right _ _))
    constructor <;> omega
  have htriangle : d ≤ dist a b + dist b g := dist_triangle a b g
  have habEq : dist a b = 1 := by omega
  have hbgEq : dist b g = d - 1 := by omega
  refine ⟨b, (hz j).1, habEq, hbgEq, ?_, ?_⟩
  · intro i
    exact ⟨(le_max_left _ _).trans (hb i).1,
      (hb i).2.trans (min_le_left _ _)⟩
  · have hid : (1 - θ) * value c a + θ * value c g =
        value c a + (value c g - value c a) / (d : ℝ) := by
      dsimp [θ]
      ring
    rw [hid] at hgain
    change (value c g - value c a) / (d : ℝ) ≤ value c b - value c a
    dsimp [b]
    linarith

end PEqualNP.Outside.L_pcx_612_aux

open PEqualNP.Outside.L_pcx_612_aux in
theorem PEqualNP.Outside.L_pcx_612 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ s b l : Nat, 2 ≤ s → 0 < b → 2 ≤ l →
  let p := b+l
  let D := s*p+b
  let C := Nat → Nat → Fin 3
  let F := Fin s × Fin s
  let mesh := fun (x y : Nat) => x % p ≤ b ∨ y % p ≤ b
  let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let step := fun (u v : Fin 3) => if (u.val+1) % 3 = v.val then (1 : Int) else -1
  let dx := fun (f : C) x y => step (f x y) (f (x+1) y)
  let dy := fun (f : C) x y => step (f x y) (f x (y+1))
  let around := fun (f : C) (x y len : Nat) => ∑ i ∈ Finset.range len,
    (dx f (x+i) y + dy f (x+len) (y+i) - dx f (x+i) (y+len) - dy f x (y+i))
  let loc := fun a : F => (a.1.val*p+b, a.2.val*p+b)
  ∀ rim : C, (∀ i < D, rim i 0 ≠ rim (i+1) 0 ∧ rim i D ≠ rim (i+1) D ∧
    rim 0 i ≠ rim 0 (i+1) ∧ rim D i ≠ rim D (i+1)) →
  ∀ (key : Fin 4 ↪ F) (pres : F → ℤ),
  let off := Finset.univ.filter (fun a : F => a ∉ Finset.univ.image key)
  let realizes := fun z : Fin 4 → ℤ => ∃ f : C, legal f ∧
    (∀ i ≤ D, f i 0 = rim i 0 ∧ f i D = rim i D ∧ f 0 i = rim 0 i ∧ f D i = rim D i) ∧
    (∀ a ∈ off, around f (loc a).1 (loc a).2 l = 6 * pres a) ∧
    ∀ i, around f (loc (key i)).1 (loc (key i)).2 l = 6 * z i
  ∀ lo hi : Fin 4 → ℤ,
  let fits := fun z : Fin 4 → ℤ => realizes z ∧ ∀ i, lo i ≤ z i ∧ z i ≤ hi i
  ∀ (c : Fin 4 → ℝ) (a g : Fin 4 → ℤ),
  let value := fun z : Fin 4 → ℤ => ∑ i, c i * (z i : ℝ)
  let dist := fun (z w : Fin 4 → ℤ) => Finset.univ.sup (fun i => (z i - w i).natAbs)
  let d := dist a g
  fits a → fits g → (∀ z, fits z → value z ≤ value g) →
  ∃ v : ℕ → Fin 4 → ℤ,
    v 0 = a ∧ v d = g ∧
    (∀ t ≤ d, fits (v t) ∧ dist (v t) g = d-t) ∧
    ∀ t < d, dist (v t) (v (t+1)) = 1 ∧
      (∀ i, min (v t i) (g i) ≤ v (t+1) i ∧ v (t+1) i ≤ max (v t i) (g i)) ∧
      value g - value (v t) ≤ ((d-t : ℕ) : ℝ) * (value (v (t+1)) - value (v t)) := by
  classical
  intro s b l hs hb hl p D C F mesh legal step dx dy around loc rim hrim key pres off realizes lo hi fits c a g value dist d ha hg hmax
  obtain ⟨pick, hpick, hh⟩ := donor610 s b l hs hb hl rim hrim key pres
  have interp := interpolationHull realizes _ _ _ _ hh
  have fitInterp := fitsInterpolation realizes lo hi interp
  apply path_of_unit_steps fits c g hg hmax
  · intro x hx hd
    obtain ⟨q, hq, hxq, hqg, hbox, hgain⟩ :=
      unitStep_of_boxHull fitInterp c x g hx hg hd
    refine ⟨q, hq, hqg, hxq, hbox, ?_⟩
    have hdR : (0 : ℝ) < (pathDist x g : ℝ) := by exact_mod_cast hd
    have h := (div_le_iff₀ hdR).mp hgain
    simpa only [PEqualNP.Outside.L_pcx_612_aux.value, pathValue, mul_comm] using h
  · exact ha
