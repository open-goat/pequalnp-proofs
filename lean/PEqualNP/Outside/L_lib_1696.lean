import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1696

open Finset

noncomputable section

def Hits {n : ℕ} (G : Finset (Fin n × Fin n)) (C : Finset (Fin n)) : Prop :=
  ∀ edge ∈ G, edge.1 ∈ C ∨ edge.2 ∈ C

def Cuts {p : ℕ} (B : Finset (Finset (Fin p))) (T : Finset (Fin p)) : Prop :=
  ∀ X ∈ B, ∃ i ∈ T, i ∈ X

def Pool (p d : ℕ) (a : Fin p → ℕ) (fam : Finset (Finset (Fin p))) (bounded : Bool) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∃ (n K : Nat) (G : Finset (Fin n × Fin n)) (port : Fin p → Fin n) (w : Fin n → Nat),
    (∀ edge ∈ G, edge.1 < edge.2) ∧ Function.Injective port ∧ (∀ i, w (port i) = a i) ∧
    (bounded = true → n ≤ 5*d+4*p+2+(3*(p+(p*p)/4)+1)*2^d) ∧
    (∃ D S : Finset (Fin n), D.card ≤ d ∧
      (∀ edge ∈ G, edge.1 ∈ Finset.univ \ D → edge.2 ∈ Finset.univ \ D →
        (edge.1 ∈ S ↔ edge.2 ∉ S))) ∧
    (∀ b : Nat, (∃ C, Hits G C ∧ C.sum w ≤ b) ↔ K ≤ b) ∧
    ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
      (∀ edge ∈ F, edge.1 < edge.2) → ∀ b : Nat,
        ((∃ C I, Hits G C ∧ Hits F I ∧ (∀ edge ∈ A, port edge.1 ∈ C ∨ edge.2 ∈ I) ∧
          C.sum w + I.card ≤ K+b) ↔
         ∃ Q ∈ fam, ∃ (L : Finset (Fin p)) (I : Finset (Fin t)), L ⊆ Q ∧ Hits F I ∧
           (∀ edge ∈ A, edge.1 ∈ Q → edge.1 ∈ L ∨ edge.2 ∈ I) ∧ L.sum a + I.card ≤ b)

def Crit (p d : ℕ) (fam : Finset (Finset (Fin p))) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∃ (S : Finset (Fin p)) (piece : Fin (2^d) → Finset (Finset (Fin p))),
      (∀ j, (piece j).Nonempty ∧ piece j ⊆ fam) ∧
      (∀ X ∈ fam, ∃ j, X ∈ piece j) ∧
      ∀ j (T : Finset (Fin p)), Cuts fam T → (∀ i ∈ T, ¬ Cuts fam (T.erase i)) →
        (∃ i ∈ T, Cuts (piece j) {i}) ∨
        (∃ i ∈ T, ∃ k ∈ T, i ∈ S ∧ k ∉ S ∧ Cuts (piece j) {i,k})

theorem pool_core {p n K : ℕ} {a : Fin p → ℕ} {fam : Finset (Finset (Fin p))}
    (hne : fam.Nonempty)
    (G : Finset (Fin n × Fin n)) (port : Fin p → Fin n) (w : Fin n → ℕ)
    (hUB : ∀ Q ∈ fam, ∀ L ⊆ Q, ∃ C, Hits G C ∧ (∀ i, i ∉ Q ∨ i ∈ L → port i ∈ C) ∧
      C.sum w ≤ K + L.sum a)
    (hLB : ∀ C, Hits G C → ∃ Q ∈ fam,
      K + (Q.filter (fun i => port i ∈ C)).sum a ≤ C.sum w) :
    (∀ b : Nat, (∃ C, Hits G C ∧ C.sum w ≤ b) ↔ K ≤ b) ∧
    ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
      (∀ edge ∈ F, edge.1 < edge.2) → ∀ b : Nat,
        ((∃ C I, Hits G C ∧ Hits F I ∧ (∀ edge ∈ A, port edge.1 ∈ C ∨ edge.2 ∈ I) ∧
          C.sum w + I.card ≤ K+b) ↔
         ∃ Q ∈ fam, ∃ (L : Finset (Fin p)) (I : Finset (Fin t)), L ⊆ Q ∧ Hits F I ∧
           (∀ edge ∈ A, edge.1 ∈ Q → edge.1 ∈ L ∨ edge.2 ∈ I) ∧ L.sum a + I.card ≤ b) := by
  refine ⟨fun b => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨C, hC, hs⟩
    obtain ⟨Q, -, hQ⟩ := hLB C hC
    omega
  · intro hK
    obtain ⟨Q, hQ⟩ := hne
    obtain ⟨C, hC, -, hs⟩ := hUB Q hQ ∅ (empty_subset _)
    exact ⟨C, hC, by simp at hs; omega⟩
  · intro t A F _ b
    constructor
    · rintro ⟨C, I, hC, hI, hA, hs⟩
      obtain ⟨Q, hQ, hle⟩ := hLB C hC
      refine ⟨Q, hQ, Q.filter (fun i => port i ∈ C), I, filter_subset _ _, hI, ?_, by omega⟩
      intro e he heQ
      rcases hA e he with h | h
      · left; exact mem_filter.2 ⟨heQ, h⟩
      · right; exact h
    · rintro ⟨Q, hQ, L, I, hLQ, hI, hA, hs⟩
      obtain ⟨C, hC, hport, hsC⟩ := hUB Q hQ L hLQ
      refine ⟨C, I, hC, hI, ?_, by omega⟩
      intro e he
      by_cases heQ : e.1 ∈ Q
      · rcases hA e he heQ with h | h
        · left; exact hport _ (Or.inr h)
        · right; exact h
      · left; exact hport _ (Or.inl heQ)

theorem pool_of_gadget {p d : ℕ} {a : Fin p → ℕ} {fam : Finset (Finset (Fin p))}
    (hne : fam.Nonempty) (bounded : Bool)
    {V : Type} [Fintype V] [DecidableEq V] (adj : V → V → Prop) (hirr : ∀ v, ¬ adj v v)
    (wt : V → ℕ) (port : Fin p → V) (hport : Function.Injective port)
    (hw : ∀ i, wt (port i) = a i)
    (D Sg : Finset V) (hD : D.card ≤ d)
    (hbip : ∀ u v, adj u v → u ∉ D → v ∉ D → (u ∈ Sg ↔ v ∉ Sg))
    (K : ℕ) (hcard : bounded = true → Fintype.card V ≤ 5*d+4*p+2+(3*(p+(p*p)/4)+1)*2^d)
    (hUB : ∀ Q ∈ fam, ∀ L ⊆ Q, ∃ C : Finset V, (∀ u v, adj u v → u ∈ C ∨ v ∈ C) ∧
      (∀ i, i ∉ Q ∨ i ∈ L → port i ∈ C) ∧ C.sum wt ≤ K + L.sum a)
    (hLB : ∀ C : Finset V, (∀ u v, adj u v → u ∈ C ∨ v ∈ C) → ∃ Q ∈ fam,
      K + (Q.filter (fun i => port i ∈ C)).sum a ≤ C.sum wt) :
    Pool p d a fam bounded := by
  classical
  set eq := Fintype.equivFin V
  set n := Fintype.card V
  let f : V × V → Fin n × Fin n := fun q =>
    if eq q.1 < eq q.2 then (eq q.1, eq q.2) else (eq q.2, eq q.1)
  let E : Finset (Fin n × Fin n) := (univ.filter (fun q : V × V => adj q.1 q.2)).image f
  have hmemE : ∀ edge ∈ E, ∃ u v, adj u v ∧
      ((edge.1 = eq u ∧ edge.2 = eq v) ∨ (edge.1 = eq v ∧ edge.2 = eq u)) := by
    intro edge he
    obtain ⟨⟨u, v⟩, hq, rfl⟩ := mem_image.1 he
    refine ⟨u, v, (mem_filter.1 hq).2, ?_⟩
    simp only [f]
    split_ifs <;> simp
  have hEmem : ∀ u v, adj u v → f (u, v) ∈ E := fun u v h =>
    mem_image.2 ⟨(u, v), mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩
  have hitsE : ∀ C' : Finset (Fin n), Hits E C' ↔ ∀ u v, adj u v → eq u ∈ C' ∨ eq v ∈ C' := by
    intro C'
    constructor
    · intro h u v huv
      have := h _ (hEmem u v huv)
      simp only [f] at this
      split_ifs at this <;> simp at this <;> tauto
    · intro h edge he
      obtain ⟨u, v, huv, hh⟩ := hmemE edge he
      rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> have := h u v huv <;> tauto
  have toV : ∀ C' : Finset (Fin n), ∀ u, u ∈ C'.map eq.symm.toEmbedding ↔ eq u ∈ C' := by
    intro C' u; simp [Finset.mem_map_equiv]
  have toF : ∀ C : Finset V, ∀ u, eq u ∈ C.map eq.toEmbedding ↔ u ∈ C := by
    intro C u; simp [Finset.mem_map_equiv]
  have sumV : ∀ C' : Finset (Fin n), (C'.map eq.symm.toEmbedding).sum wt =
      C'.sum (fun x => wt (eq.symm x)) := by
    intro C'; simp [Finset.sum_map]
  have sumF : ∀ C : Finset V, (C.map eq.toEmbedding).sum (fun x => wt (eq.symm x)) =
      C.sum wt := by
    intro C; simp [Finset.sum_map]
  obtain ⟨h1, h2⟩ := pool_core (K := K) hne E (fun i => eq (port i)) (fun x => wt (eq.symm x))
    (by
      intro Q hQ L hL
      obtain ⟨C, hC, hp, hs⟩ := hUB Q hQ L hL
      refine ⟨C.map eq.toEmbedding, ?_, ?_, ?_⟩
      · rw [hitsE]; intro u v huv; rw [toF, toF]; exact hC u v huv
      · intro i hi; rw [toF]; exact hp i hi
      · rw [sumF]; exact hs)
    (by
      intro C' hC'
      obtain ⟨Q, hQ, hle⟩ := hLB (C'.map eq.symm.toEmbedding)
        (by intro u v huv; rw [toV, toV]; exact (hitsE C').1 hC' u v huv)
      refine ⟨Q, hQ, ?_⟩
      rw [← sumV]
      convert hle using 3
      ext i; simp [toV])
  refine ⟨n, K, E, fun i => eq (port i), fun x => wt (eq.symm x), ?_, ?_, ?_, ?_, ?_, h1, h2⟩
  · intro edge he
    obtain ⟨⟨u, v⟩, hq, rfl⟩ := mem_image.1 he
    have huv : u ≠ v := by
      rintro rfl; exact hirr u (mem_filter.1 hq).2
    have hne' : eq u ≠ eq v := fun h => huv (eq.injective h)
    simp only [f]
    split_ifs with h
    · exact h
    · simp only
      exact lt_of_le_of_ne (not_lt.1 h) (Ne.symm hne')
  · exact eq.injective.comp hport
  · intro i; simp [hw]
  · exact hcard
  · refine ⟨D.map eq.toEmbedding, Sg.map eq.toEmbedding, by simpa using hD, ?_⟩
    intro edge he h1 h2
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨u, v, huv, hh⟩ := hmemE edge he
    have := hbip u v huv
    rcases hh with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp only [e1, e2, toF] at h1 h2 ⊢ <;> tauto

theorem exch {n : ℕ} (G : Finset (Fin n × Fin n)) (D Sg : Finset (Fin n))
    (hbip : ∀ edge ∈ G, edge.1 ∉ D → edge.2 ∉ D → (edge.1 ∈ Sg ↔ edge.2 ∉ Sg))
    (w : Fin n → ℕ) (C1 C2 : Finset (Fin n)) (h1 : Hits G C1) (h2 : Hits G C2)
    (hD : C1 ∩ D = C2 ∩ D) :
    Hits G ((C1 ∩ C2) ∪ ((C1 ∪ C2) ∩ Sg)) ∧ Hits G ((C1 ∩ C2) ∪ ((C1 ∪ C2) \ Sg)) ∧
    ((C1 ∩ C2) ∪ ((C1 ∪ C2) ∩ Sg)).sum w + ((C1 ∩ C2) ∪ ((C1 ∪ C2) \ Sg)).sum w =
      C1.sum w + C2.sum w ∧
    ((C1 ∩ C2) ∪ ((C1 ∪ C2) ∩ Sg)) ∩ D = C1 ∩ D ∧
    ((C1 ∩ C2) ∪ ((C1 ∪ C2) \ Sg)) ∩ D = C1 ∩ D := by
  have hDm : ∀ x ∈ D, (x ∈ C1 ↔ x ∈ C2) := by
    intro x hx
    have := congrArg (fun s => x ∈ s) hD
    simp only [mem_inter, eq_iff_iff] at this
    tauto
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    have a1 := h1 e he; have a2 := h2 e he
    have b := hbip e he
    have d1 := hDm e.1; have d2 := hDm e.2
    simp only [mem_union, mem_inter]
    by_cases x1 : e.1 ∈ D <;> by_cases x2 : e.2 ∈ D <;> by_cases y1 : e.1 ∈ Sg <;>
      by_cases y2 : e.2 ∈ Sg <;> simp_all <;> tauto
  · intro e he
    have a1 := h1 e he; have a2 := h2 e he
    have b := hbip e he
    have d1 := hDm e.1; have d2 := hDm e.2
    simp only [mem_union, mem_inter, mem_sdiff]
    by_cases x1 : e.1 ∈ D <;> by_cases x2 : e.2 ∈ D <;> by_cases y1 : e.1 ∈ Sg <;>
      by_cases y2 : e.2 ∈ Sg <;> simp_all <;> tauto
  · rw [← Finset.sum_union_inter, ← Finset.sum_union_inter (s₁ := C1)]
    congr 2
    · ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    · ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  · ext x; simp only [mem_union, mem_inter]
    constructor
    · rintro ⟨h | h, hx⟩
      · exact ⟨h.1, hx⟩
      · have := hDm x hx; tauto
    · rintro ⟨h, hx⟩; have := hDm x hx; tauto
  · ext x; simp only [mem_union, mem_inter, mem_sdiff]
    constructor
    · rintro ⟨h | h, hx⟩
      · exact ⟨h.1, hx⟩
      · have := hDm x hx; tauto
    · rintro ⟨h, hx⟩; have := hDm x hx; tauto

theorem necessity {p d : ℕ} {a : Fin p → ℕ} (ha : ∀ i, 0 < a i)
    {fam : Finset (Finset (Fin p))} (hne : fam.Nonempty) (hpool : Pool p d a fam false) :
    Crit p d fam := by
  classical
  obtain ⟨n, K, G, port, w, -, -, -, -, ⟨D, Sg, hD, hbip0⟩, hK, hatt⟩ := hpool
  have hbip : ∀ edge ∈ G, edge.1 ∉ D → edge.2 ∉ D → (edge.1 ∈ Sg ↔ edge.2 ∉ Sg) :=
    fun e he h1 h2 => hbip0 e he (by simpa using h1) (by simpa using h2)
  have hKmin : ∀ C, Hits G C → K ≤ C.sum w := fun C hC => (hK _).1 ⟨C, hC, le_rfl⟩
  have hFe : ∀ (I : Finset (Fin p)), Hits (∅ : Finset (Fin p × Fin p)) I := by
    intro I e he; simp at he

  have hA : ∀ Q ∈ fam, ∃ C, Hits G C ∧ C.sum w ≤ K ∧ ∀ i, i ∉ Q → port i ∈ C := by
    intro Q hQ
    have := (hatt p ((univ.filter (fun i => i ∉ Q)).image (fun i => (i, i))) ∅
      (by simp) 0).2 ⟨Q, hQ, ∅, ∅, empty_subset _, hFe _, by
        intro e he heQ
        obtain ⟨i, hi, rfl⟩ := mem_image.1 he
        exact absurd heQ (mem_filter.1 hi).2, by simp⟩
    obtain ⟨C, I, hC, -, hA, hs⟩ := this
    have hk := hKmin C hC
    have hI : I = ∅ := by
      apply Finset.card_eq_zero.1; omega
    refine ⟨C, hC, by omega, fun i hi => ?_⟩
    have := hA (i, i) (mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩, rfl⟩)
    rw [hI] at this; simpa using this

  have hB : ∀ R : Finset (Fin p), (∃ C, Hits G C ∧ C.sum w ≤ K ∧ ∀ i ∈ R, port i ∈ C) →
      ∃ Q ∈ fam, ∀ i ∈ R, i ∉ Q := by
    rintro R ⟨C, hC, hs, hR⟩
    have := (hatt p (R.image (fun i => (i, i))) ∅ (by simp) 0).1 ⟨C, ∅, hC, hFe _, by
        intro e he
        obtain ⟨i, hi, rfl⟩ := mem_image.1 he
        left; exact hR i hi, by simp; omega⟩
    obtain ⟨Q, hQ, L, I, hLQ, -, hA, hs⟩ := this
    have hI : I = ∅ := by apply Finset.card_eq_zero.1; omega
    have hL : L = ∅ := by
      have h0 : L.sum a = 0 := by omega
      rw [Finset.sum_eq_zero_iff] at h0
      apply Finset.eq_empty_of_forall_notMem
      intro i hi; have := ha i; have := h0 i hi; omega
    refine ⟨Q, hQ, fun i hi hiQ => ?_⟩
    have := hA (i, i) (mem_image.2 ⟨i, hi, rfl⟩) hiQ
    rw [hI, hL] at this; simp at this
  let fr : Finset (Fin n) → Finset (Fin p) → Prop := fun J R =>
    ∃ C, Hits G C ∧ C.sum w ≤ K ∧ C ∩ D = J ∧ ∀ i ∈ R, port i ∈ C
  have frdown : ∀ J R R', fr J R → R' ⊆ R → fr J R' := by
    rintro J R R' ⟨C, h1, h2, h3, h4⟩ hsub
    exact ⟨C, h1, h2, h3, fun i hi => h4 i (hsub hi)⟩
  let pieceJ : Finset (Fin n) → Finset (Finset (Fin p)) := fun J =>
    fam.filter (fun Q => fr J (univ \ Q))
  let goodJ : Finset (Finset (Fin n)) := D.powerset.filter (fun J => (pieceJ J).Nonempty)
  have hcov : ∀ X ∈ fam, ∃ J ∈ goodJ, X ∈ pieceJ J := by
    intro X hX
    obtain ⟨C, hC, hs, hi⟩ := hA X hX
    have hXJ : X ∈ pieceJ (C ∩ D) := by
      refine mem_filter.2 ⟨hX, C, hC, hs, rfl, fun i hi' => hi i ?_⟩
      simpa using hi'
    exact ⟨C ∩ D, mem_filter.2 ⟨mem_powerset.2 inter_subset_right, ⟨X, hXJ⟩⟩, hXJ⟩
  obtain ⟨Q0, hQ0⟩ := hne
  obtain ⟨J0, hJ0, -⟩ := hcov Q0 hQ0
  haveI : Nonempty goodJ := ⟨⟨J0, hJ0⟩⟩
  have hcardg : Fintype.card goodJ ≤ Fintype.card (Fin (2^d)) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    calc goodJ.card ≤ D.powerset.card := card_filter_le _ _
      _ = 2 ^ D.card := card_powerset _
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hD
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcardg
  let g : Fin (2^d) → goodJ := Function.invFun emb
  have hg : Function.Surjective g := Function.invFun_surjective emb.injective
  let S : Finset (Fin p) := univ.filter (fun i => port i ∈ Sg)
  refine ⟨S, fun j => pieceJ (g j).1, ?_, ?_, ?_⟩
  · intro j
    exact ⟨(mem_filter.1 (g j).2).2, filter_subset _ _⟩
  · intro X hX
    obtain ⟨J, hJ, hXJ⟩ := hcov X hX
    obtain ⟨j, hj⟩ := hg ⟨J, hJ⟩
    exact ⟨j, by show X ∈ pieceJ (g j).1; rw [hj]; exact hXJ⟩
  · intro j T hT _
    set J := (g j).1 with hJdef
    have hJne : (pieceJ J).Nonempty := (mem_filter.1 (g j).2).2
    have hnotT : ¬ fr J T := by
      rintro ⟨C, hC, hs, -, hR⟩
      obtain ⟨Q, hQ, hQT⟩ := hB T ⟨C, hC, hs, hR⟩
      obtain ⟨i, hiT, hiQ⟩ := hT Q hQ
      exact hQT i hiT hiQ
    have hemp : fr J ∅ := by
      obtain ⟨Q, hQ⟩ := hJne
      exact frdown J _ _ (mem_filter.1 hQ).2 (empty_subset _)

    have hex : (T.powerset.filter (fun U => ¬ fr J U)).Nonempty :=
      ⟨T, mem_filter.2 ⟨mem_powerset_self _, hnotT⟩⟩
    obtain ⟨U, hU, hUmin⟩ := Finset.exists_min_image _ Finset.card hex
    obtain ⟨hUT, hUnf⟩ := mem_filter.1 hU
    rw [mem_powerset] at hUT
    have hUer : ∀ x ∈ U, fr J (U.erase x) := by
      intro x hx
      by_contra hc
      have := hUmin (U.erase x) (mem_filter.2 ⟨mem_powerset.2 ((erase_subset _ _).trans hUT), hc⟩)
      have := card_erase_of_mem hx
      have := card_pos.2 ⟨x, hx⟩
      omega
    have hside : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (port x ∈ Sg ↔ port y ∉ Sg) := by
      intro x hx y hy hxy
      obtain ⟨C1, hC1, hs1, hd1, hr1⟩ := hUer x hx
      obtain ⟨C2, hC2, hs2, hd2, hr2⟩ := hUer y hy
      obtain ⟨hM, hM', hsum, hMD, hM'D⟩ := exch G D Sg hbip w C1 C2 hC1 hC2 (by rw [hd1, hd2])
      have k1 := hKmin _ hM; have k2 := hKmin _ hM'
      have hxC2 : port x ∈ C2 := hr2 x (mem_erase.2 ⟨hxy, hx⟩)
      have hyC1 : port y ∈ C1 := hr1 y (mem_erase.2 ⟨Ne.symm hxy, hy⟩)
      have hoth : ∀ i ∈ U, i ≠ x → i ≠ y → port i ∈ C1 ∧ port i ∈ C2 := fun i hi h1 h2 =>
        ⟨hr1 i (mem_erase.2 ⟨h1, hi⟩), hr2 i (mem_erase.2 ⟨h2, hi⟩)⟩
      constructor
      · intro hxS hyS
        apply hUnf
        refine ⟨_, hM, by omega, by rw [hMD, hd1], fun i hi => ?_⟩
        simp only [mem_union, mem_inter]
        by_cases h1 : i = x
        · subst h1; right; exact ⟨Or.inr hxC2, hxS⟩
        by_cases h2 : i = y
        · subst h2; right; exact ⟨Or.inl hyC1, hyS⟩
        left; exact hoth i hi h1 h2
      · intro hyS
        by_contra hxS
        apply hUnf
        refine ⟨_, hM', by omega, by rw [hM'D, hd1], fun i hi => ?_⟩
        simp only [mem_union, mem_inter, mem_sdiff]
        by_cases h1 : i = x
        · subst h1; right; exact ⟨Or.inr hxC2, hxS⟩
        by_cases h2 : i = y
        · subst h2; right; exact ⟨Or.inl hyC1, hyS⟩
        left; exact hoth i hi h1 h2
    have hhit : ∀ Q ∈ pieceJ J, ∃ z ∈ U, z ∈ Q := by
      intro Q hQ
      by_contra hc
      push_neg at hc
      apply hUnf
      refine frdown J _ _ (mem_filter.1 hQ).2 ?_
      intro z hz; simpa using hc z hz
    have hUne : U.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; rintro rfl; exact hUnf hemp
    obtain ⟨x0, hx0⟩ := hUne
    by_cases hall : ∀ y ∈ U, y = x0
    · left
      refine ⟨x0, hUT hx0, ?_⟩
      intro Q hQ
      obtain ⟨z, hz, hzQ⟩ := hhit Q hQ
      exact ⟨x0, by simp, by rw [← hall z hz]; exact hzQ⟩
    · right
      push_neg at hall
      obtain ⟨y, hy, hyx⟩ := hall
      have key : ∀ i ∈ U, ∀ k ∈ U, port i ∈ Sg → port k ∉ Sg →
          ∀ Q ∈ pieceJ J, i ∈ Q ∨ k ∈ Q := by
        intro i hi k hk hiS hkS Q hQ
        obtain ⟨z, hz, hzQ⟩ := hhit Q hQ
        by_cases hzi : z = i
        · exact Or.inl (hzi ▸ hzQ)
        by_cases hzk : z = k
        · exact Or.inr (hzk ▸ hzQ)
        exfalso
        have a1 := hside z hz i hi hzi
        have a2 := hside z hz k hk hzk
        tauto
      obtain ⟨i, hi, k, hk, hiS, hkS⟩ : ∃ i ∈ U, ∃ k ∈ U, port i ∈ Sg ∧ port k ∉ Sg := by
        by_cases hx0S : port x0 ∈ Sg
        · exact ⟨x0, hx0, y, hy, hx0S, (hside x0 hx0 y hy (Ne.symm hyx)).1 hx0S⟩
        · exact ⟨y, hy, x0, hx0, by have := hside x0 hx0 y hy (Ne.symm hyx); tauto, hx0S⟩
      refine ⟨i, hUT hi, k, hUT hk, by simpa [S] using hiS, by simpa [S] using hkS, ?_⟩
      intro Q hQ
      rcases key i hi k hk hiS hkS Q hQ with h | h
      · exact ⟨i, by simp, h⟩
      · exact ⟨k, by simp, h⟩

abbrev Vt (p e : ℕ) :=
  (Fin p ⊕ Fin p) ⊕ ((Fin e ⊕ (Fin e ⊕ Fin e)) ⊕ ((Fin (2^e) × Bool) ⊕ (Fin (2^e) × Fin p × Fin 3)))

set_option synthInstance.maxSize 1000 in
instance instDecVt (p e : ℕ) : DecidableEq (Vt p e) := inferInstance

set_option synthInstance.maxSize 1000 in
instance instFinVt (p e : ℕ) : Fintype (Vt p e) := inferInstance

section Cons
variable {p e : ℕ}

def vP (i : Fin p) : Vt p e := Sum.inl (Sum.inl i)
def vX (i : Fin p) : Vt p e := Sum.inl (Sum.inr i)
def vS (b : Fin e) : Vt p e := Sum.inr (Sum.inl (Sum.inl b))
def vT (b : Fin e) : Vt p e := Sum.inr (Sum.inl (Sum.inr (Sum.inl b)))
def vTT (b : Fin e) : Vt p e := Sum.inr (Sum.inl (Sum.inr (Sum.inr b)))
def vH (j : Fin (2^e)) (c : Bool) : Vt p e := Sum.inr (Sum.inr (Sum.inl (j, c)))
def vU (j : Fin (2^e)) (i : Fin p) : Vt p e := Sum.inr (Sum.inr (Sum.inr (j, i, 0)))
def vUB (j : Fin (2^e)) (i : Fin p) : Vt p e := Sum.inr (Sum.inr (Sum.inr (j, i, 1)))
def vV (j : Fin (2^e)) (i : Fin p) : Vt p e := Sum.inr (Sum.inr (Sum.inr (j, i, 2)))

def code (j : Fin (2^e)) (b : Fin e) : Bool := decide ((finFunctionFinEquiv.symm j) b = 1)

theorem code_surj (β : Fin e → Bool) : ∃ j : Fin (2^e), ∀ b, code j b = β b := by
  refine ⟨finFunctionFinEquiv (fun b => if β b then 1 else 0), fun b => ?_⟩
  simp only [code, Equiv.symm_apply_apply]
  cases β b <;> simp

theorem code_inj (j j' : Fin (2^e)) (h : ∀ b, code j b = code j' b) : j = j' := by
  apply finFunctionFinEquiv.symm.injective
  funext b
  have := h b
  simp only [code] at this
  revert this
  generalize (finFunctionFinEquiv.symm j) b = x
  generalize (finFunctionFinEquiv.symm j') b = y
  fin_cases x <;> fin_cases y <;> simp

def hubLit (j : Fin (2^e)) (c : Bool) (b : Fin e) : Vt p e :=
  if code j b then vS b else if c then vT b else vTT b
def ubLit (j : Fin (2^e)) (c : Bool) (b : Fin e) : Vt p e :=
  if code j b then vS b else if c then vTT b else vT b

def cls (S : Finset (Fin p)) (i : Fin p) : Bool := decide (i ∈ S)

def bp (piece : Fin (2^e) → Finset (Finset (Fin p))) (j : Fin (2^e)) (i k : Fin p) : Prop :=
  ∀ X ∈ piece j, i ∈ X ∨ k ∈ X
def bad (piece : Fin (2^e) → Finset (Finset (Fin p))) (j : Fin (2^e)) (i : Fin p) : Prop :=
  ∀ X ∈ piece j, i ∈ X

instance instDecBad (piece : Fin (2^e) → Finset (Finset (Fin p))) (j : Fin (2^e)) (i : Fin p) :
    Decidable (bad piece j i) := by unfold bad; infer_instance

instance instDecBp (piece : Fin (2^e) → Finset (Finset (Fin p))) (j : Fin (2^e)) (i k : Fin p) :
    Decidable (bp piece j i k) := by unfold bp; infer_instance

def adj (S : Finset (Fin p)) (piece : Fin (2^e) → Finset (Finset (Fin p))) (u v : Vt p e) :
    Prop :=
  (∃ i, u = vP i ∧ v = vX i) ∨
  (∃ b, u = vS b ∧ v = vT b) ∨ (∃ b, u = vS b ∧ v = vTT b) ∨
  (∃ j c b, u = vH j c ∧ v = hubLit j c b) ∨
  (∃ j i, u = vX i ∧ v = vU j i) ∨
  (∃ j i, u = vU j i ∧ v = vUB j i) ∨
  (∃ j i, u = vU j i ∧ v = vV j i) ∨
  (∃ j i, u = vV j i ∧ v = vH j (cls S i)) ∨
  (∃ j i b, u = vUB j i ∧ v = ubLit j (cls S i) b) ∨
  (∃ j i k, i ∈ S ∧ k ∉ S ∧ bp piece j i k ∧ u = vUB j i ∧ v = vUB j k)

theorem cov_iff (S : Finset (Fin p)) (piece : Fin (2^e) → Finset (Finset (Fin p)))
    (C : Finset (Vt p e)) :
    (∀ u v, adj S piece u v → u ∈ C ∨ v ∈ C) ↔
    ((∀ i, vP i ∈ C ∨ vX i ∈ C) ∧ (∀ b, vS b ∈ C ∨ vT b ∈ C) ∧ (∀ b, vS b ∈ C ∨ vTT b ∈ C) ∧
     (∀ j c b, vH j c ∈ C ∨ hubLit j c b ∈ C) ∧ (∀ j i, vX i ∈ C ∨ vU j i ∈ C) ∧
     (∀ j i, vU j i ∈ C ∨ vUB j i ∈ C) ∧ (∀ j i, vU j i ∈ C ∨ vV j i ∈ C) ∧
     (∀ j i, vV j i ∈ C ∨ vH j (cls S i) ∈ C) ∧
     (∀ j i b, vUB j i ∈ C ∨ ubLit j (cls S i) b ∈ C) ∧
     (∀ j i k, i ∈ S → k ∉ S → bp piece j i k → vUB j i ∈ C ∨ vUB j k ∈ C)) := by
  constructor
  · intro h
    refine ⟨fun i => h _ _ (Or.inl ⟨i, rfl, rfl⟩),
      fun b => h _ _ (Or.inr (Or.inl ⟨b, rfl, rfl⟩)),
      fun b => h _ _ (Or.inr (Or.inr (Or.inl ⟨b, rfl, rfl⟩))),
      fun j c b => h _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, c, b, rfl, rfl⟩)))),
      fun j i => h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, i, rfl, rfl⟩))))),
      fun j i => h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, i, rfl, rfl⟩)))))),
      fun j i => h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨j, i, rfl, rfl⟩))))))),
      fun j i => h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨j, i, rfl, rfl⟩)))))))),
      fun j i b => h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨j, i, b, rfl, rfl⟩))))))))),
      fun j i k hi hk hb => h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr ⟨j, i, k, hi, hk, hb, rfl, rfl⟩)))))))))⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ u v huv
    rcases huv with ⟨i, rfl, rfl⟩ | ⟨b, rfl, rfl⟩ | ⟨b, rfl, rfl⟩ | ⟨j, c, b, rfl, rfl⟩ |
      ⟨j, i, rfl, rfl⟩ | ⟨j, i, rfl, rfl⟩ | ⟨j, i, rfl, rfl⟩ | ⟨j, i, rfl, rfl⟩ |
      ⟨j, i, b, rfl, rfl⟩ | ⟨j, i, k, hi, hk, hb, rfl, rfl⟩
    · exact h1 i
    · exact h2 b
    · exact h3 b
    · exact h4 j c b
    · exact h5 j i
    · exact h6 j i
    · exact h7 j i
    · exact h8 j i
    · exact h9 j i b
    · exact h10 j i k hi hk hb

theorem adj_irr (S : Finset (Fin p)) (piece : Fin (2^e) → Finset (Finset (Fin p)))
    (v : Vt p e) : ¬ adj S piece v v := by
  intro h
  rcases h with ⟨i, h1, h2⟩ | ⟨b, h1, h2⟩ | ⟨b, h1, h2⟩ | ⟨j, c, b, h1, h2⟩ |
      ⟨j, i, h1, h2⟩ | ⟨j, i, h1, h2⟩ | ⟨j, i, h1, h2⟩ | ⟨j, i, h1, h2⟩ |
      ⟨j, i, b, h1, h2⟩ | ⟨j, i, k, hi, hk, hb, h1, h2⟩ <;> rw [h1] at h2
  · simp [vP, vX] at h2
  · simp [vS, vT] at h2
  · simp [vS, vTT] at h2
  · unfold hubLit at h2; split_ifs at h2 <;> simp [vH, vS, vT, vTT] at h2
  · simp [vX, vU] at h2
  · simp [vU, vUB] at h2
  · simp [vU, vV] at h2
  · simp [vV, vH] at h2
  · unfold ubLit at h2; split_ifs at h2 <;> simp [vUB, vS, vT, vTT] at h2
  · simp [vUB] at h2; subst h2; exact hk hi

def wub (piece : Fin (2^e) → Finset (Finset (Fin p))) (a : Fin p → ℕ) (j : Fin (2^e))
    (i : Fin p) : ℕ :=
  if bad piece j i then 0 else a i

theorem wub_le (piece : Fin (2^e) → Finset (Finset (Fin p))) (a : Fin p → ℕ) (j i) :
    wub piece a j i ≤ a i := by
  unfold wub; split_ifs <;> omega

def wt (piece : Fin (2^e) → Finset (Finset (Fin p))) (a : Fin p → ℕ) (W δ : ℕ) :
    Vt p e → ℕ
  | Sum.inl (Sum.inl i) => a i
  | Sum.inl (Sum.inr i) => a i
  | Sum.inr (Sum.inl (Sum.inl _)) => 2 * W
  | Sum.inr (Sum.inl (Sum.inr _)) => W
  | Sum.inr (Sum.inr (Sum.inl _)) => δ
  | Sum.inr (Sum.inr (Sum.inr (j, i, r))) => if r = 1 then wub piece a j i else a i

def ind (piece : Fin (2^e) → Finset (Finset (Fin p))) (a : Fin p → ℕ) (W δ : ℕ)
    (C : Finset (Vt p e)) (v : Vt p e) : ℕ :=
  if v ∈ C then wt piece a W δ v else 0

theorem cost_split (piece : Fin (2^e) → Finset (Finset (Fin p))) (a : Fin p → ℕ) (W δ : ℕ)
    (C : Finset (Vt p e)) :
    C.sum (wt piece a W δ) =
      (∑ i, (ind piece a W δ C (vP i) + ind piece a W δ C (vX i))) +
      (∑ b, (ind piece a W δ C (vS b) + ind piece a W δ C (vT b) +
        ind piece a W δ C (vTT b))) +
      (∑ j, (ind piece a W δ C (vH j true) + ind piece a W δ C (vH j false))) +
      (∑ j, ∑ i, (ind piece a W δ C (vU j i) + ind piece a W δ C (vUB j i) +
        ind piece a W δ C (vV j i))) := by
  have : C.sum (wt piece a W δ) = ∑ v, ind piece a W δ C v := by
    unfold ind; rw [← Finset.sum_filter]; congr 1; ext v; simp
  rw [this]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three,
    Fintype.sum_bool, Finset.sum_add_distrib]
  simp only [vP, vX, vS, vT, vTT, vH, vU, vUB, vV]
  ring

end Cons

section Bounds
variable {p e : ℕ}

theorem min_trans (fam : Finset (Finset (Fin p))) (B : Finset (Fin p)) (h : Cuts fam B) :
    ∃ T ⊆ B, Cuts fam T ∧ ∀ T' ⊂ T, ¬ Cuts fam T' := by
  classical
  obtain ⟨T, hT, hmin⟩ := exists_min_image (B.powerset.filter (Cuts fam)) card
    ⟨B, mem_filter.2 ⟨mem_powerset_self _, h⟩⟩
  obtain ⟨hTB, hTc⟩ := mem_filter.1 hT
  refine ⟨T, mem_powerset.1 hTB, hTc, fun T' hT' hc => ?_⟩
  have := hmin T' (mem_filter.2 ⟨mem_powerset.2 (hT'.subset.trans (mem_powerset.1 hTB)), hc⟩)
  have := card_lt_card hT'
  omega

theorem sum_ite_js (js : Fin (2^e)) (x y : ℕ) :
    ∑ j : Fin (2^e), (if j = js then x else y) = x + (2^e - 1) * y := by
  rw [← Finset.add_sum_erase _ _ (mem_univ js)]
  rw [if_pos rfl]
  rw [Finset.sum_congr rfl (g := fun _ => y) (fun j hj => if_neg (mem_erase.1 hj).1)]
  rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul]

variable (piece : Fin (2^e) → Finset (Finset (Fin p))) (a : Fin p → ℕ) (W δ : ℕ)

@[simp] theorem wt_vP (i : Fin p) : wt piece a W δ (vP (e := e) i) = a i := rfl
@[simp] theorem wt_vX (i : Fin p) : wt piece a W δ (vX (e := e) i) = a i := rfl
@[simp] theorem wt_vS (b : Fin e) : wt piece a W δ (vS (p := p) b) = 2 * W := rfl
@[simp] theorem wt_vT (b : Fin e) : wt piece a W δ (vT (p := p) b) = W := rfl
@[simp] theorem wt_vTT (b : Fin e) : wt piece a W δ (vTT (p := p) b) = W := rfl
@[simp] theorem wt_vH (j : Fin (2^e)) (c : Bool) : wt piece a W δ (vH (p := p) j c) = δ := rfl
@[simp] theorem wt_vU (j : Fin (2^e)) (i : Fin p) : wt piece a W δ (vU j i) = a i := by
  simp [wt, vU]
@[simp] theorem wt_vUB (j : Fin (2^e)) (i : Fin p) :
    wt piece a W δ (vUB j i) = wub piece a j i := by
  simp [wt, vUB]
@[simp] theorem wt_vV (j : Fin (2^e)) (i : Fin p) : wt piece a W δ (vV j i) = a i := by
  simp [wt, vV]

theorem ind_in {C : Finset (Vt p e)} {v : Vt p e} (h : v ∈ C) :
    ind piece a W δ C v = wt piece a W δ v := by simp [ind, h]
theorem ind_out {C : Finset (Vt p e)} {v : Vt p e} (h : v ∉ C) :
    ind piece a W δ C v = 0 := by simp [ind, h]

theorem locA {C : Finset (Vt p e)} {j : Fin (2^e)} {i : Fin p}
    (h6 : vU j i ∈ C ∨ vUB j i ∈ C) (h7 : vU j i ∈ C ∨ vV j i ∈ C) :
    a i + wub piece a j i ≤ ind piece a W δ C (vU j i) + ind piece a W δ C (vUB j i) +
      ind piece a W δ C (vV j i) + a i := by
  have := wub_le piece a j i
  by_cases hu : vU j i ∈ C
  · rw [ind_in piece a W δ hu, wt_vU]; omega
  · have h1 := h6.resolve_left hu; have h2 := h7.resolve_left hu
    rw [ind_in piece a W δ h1, ind_in piece a W δ h2, wt_vUB, wt_vV]; omega

theorem locB {C : Finset (Vt p e)} {j : Fin (2^e)} {i : Fin p}
    (h6 : vU j i ∈ C ∨ vUB j i ∈ C) (hV : vV j i ∈ C) :
    a i + wub piece a j i ≤ ind piece a W δ C (vU j i) + ind piece a W δ C (vUB j i) +
      ind piece a W δ C (vV j i) := by
  have := wub_le piece a j i
  rw [ind_in piece a W δ hV, wt_vV]
  by_cases hu : vU j i ∈ C
  · rw [ind_in piece a W δ hu, wt_vU]; omega
  · have h1 := h6.resolve_left hu
    rw [ind_in piece a W δ h1, wt_vUB]; omega

theorem locC {C : Finset (Vt p e)} {j : Fin (2^e)} {i : Fin p}
    (h7 : vU j i ∈ C ∨ vV j i ∈ C) (hUB : vUB j i ∈ C) :
    a i + wub piece a j i ≤ ind piece a W δ C (vU j i) + ind piece a W δ C (vUB j i) +
      ind piece a W δ C (vV j i) := by
  rw [ind_in piece a W δ hUB, wt_vUB]
  by_cases hu : vU j i ∈ C
  · rw [ind_in piece a W δ hu, wt_vU]; omega
  · have h2 := h7.resolve_left hu
    rw [ind_in piece a W δ h2, wt_vV]; omega

theorem locD {C : Finset (Vt p e)} {j : Fin (2^e)} {i : Fin p}
    (hU : vU j i ∈ C) (hV : vV j i ∈ C) (h : vUB j i ∈ C ∨ bad piece j i) :
    a i + wub piece a j i + a i ≤ ind piece a W δ C (vU j i) + ind piece a W δ C (vUB j i) +
      ind piece a W δ C (vV j i) := by
  rw [ind_in piece a W δ hU, ind_in piece a W δ hV, wt_vU, wt_vV]
  rcases h with h | h
  · rw [ind_in piece a W δ h, wt_vUB] <;> omega
  · have : wub piece a j i = 0 := by classical simp [wub, h]
    omega

end Bounds

section UB
variable {p e : ℕ}

def Kc (piece : Fin (2^e) → Finset (Finset (Fin p))) (a : Fin p → ℕ) (W δ : ℕ) : ℕ :=
  (∑ i, a i) + e * (2 * W) + (2^e - 1) * (2 * δ) + ∑ j, ∑ i, (a i + wub piece a j i)

def inUB (js : Fin (2^e)) (Q L : Finset (Fin p)) : Vt p e → Prop
  | Sum.inl (Sum.inl i) => i ∉ Q ∨ i ∈ L
  | Sum.inl (Sum.inr i) => i ∈ Q
  | Sum.inr (Sum.inl (Sum.inl b)) => code js b = true
  | Sum.inr (Sum.inl (Sum.inr (Sum.inl b))) => code js b = false
  | Sum.inr (Sum.inl (Sum.inr (Sum.inr b))) => code js b = false
  | Sum.inr (Sum.inr (Sum.inl (j, _))) => j ≠ js
  | Sum.inr (Sum.inr (Sum.inr (j, i, r))) =>
      (r = 0 ∧ i ∉ Q) ∨ (r = 1 ∧ (j ≠ js ∨ i ∈ Q)) ∨ (r = 2 ∧ (j = js ∨ i ∈ Q))

theorem ub_cover (S : Finset (Fin p)) (piece : Fin (2^e) → Finset (Finset (Fin p)))
    (a : Fin p → ℕ) (W δ : ℕ) (js : Fin (2^e)) (Q L : Finset (Fin p))
    (hQ : Q ∈ piece js) (hL : L ⊆ Q) :
    ∃ C : Finset (Vt p e), (∀ u v, adj S piece u v → u ∈ C ∨ v ∈ C) ∧
      (∀ i, i ∉ Q ∨ i ∈ L → vP i ∈ C) ∧
      C.sum (wt piece a W δ) = Kc piece a W δ + L.sum a := by
  classical
  let C : Finset (Vt p e) := univ.filter (inUB js Q L)
  have mP : ∀ i, vP i ∈ C ↔ (i ∉ Q ∨ i ∈ L) := by intro i; simp [C, inUB, vP]
  have mX : ∀ i, vX i ∈ C ↔ i ∈ Q := by intro i; simp [C, inUB, vX]
  have mS : ∀ b, vS b ∈ C ↔ code js b = true := by intro b; simp [C, inUB, vS]
  have mT : ∀ b, vT b ∈ C ↔ code js b = false := by intro b; simp [C, inUB, vT]
  have mTT : ∀ b, vTT b ∈ C ↔ code js b = false := by intro b; simp [C, inUB, vTT]
  have mH : ∀ j c, vH j c ∈ C ↔ j ≠ js := by intro j c; simp [C, inUB, vH]
  have mU : ∀ j i, vU j i ∈ C ↔ i ∉ Q := by intro j i; simp [C, inUB, vU]
  have mUB : ∀ j i, vUB j i ∈ C ↔ (j ≠ js ∨ i ∈ Q) := by intro j i; simp [C, inUB, vUB]
  have mV : ∀ j i, vV j i ∈ C ↔ (j = js ∨ i ∈ Q) := by intro j i; simp [C, inUB, vV]
  have mlit : ∀ c b, hubLit (p := p) js c b ∈ C ∧ ubLit (p := p) js c b ∈ C := by
    intro c b
    unfold hubLit ubLit
    by_cases h : code js b = true
    · simp only [h, if_true]; exact ⟨(mS b).2 h, (mS b).2 h⟩
    · have h' : code js b = false := by simpa using h
      simp only [h', if_false, Bool.false_eq_true]
      cases c <;> simp [mT, mTT, h']
  refine ⟨C, ?_, fun i hi => (mP i).2 hi, ?_⟩
  · rw [cov_iff]
    refine ⟨fun i => ?_, fun b => ?_, fun b => ?_, fun j c b => ?_, fun j i => ?_, fun j i => ?_,
      fun j i => ?_, fun j i => ?_, fun j i b => ?_, fun j i k _ _ hb => ?_⟩
    · rw [mP, mX]; tauto
    · rw [mS, mT]; cases code js b <;> simp
    · rw [mS, mTT]; cases code js b <;> simp
    · by_cases hj : j = js
      · subst hj; exact Or.inr (mlit c b).1
      · exact Or.inl ((mH j c).2 hj)
    · rw [mX, mU]; tauto
    · rw [mU, mUB]; tauto
    · rw [mU, mV]; tauto
    · rw [mV, mH]; tauto
    · by_cases hj : j = js
      · subst hj; exact Or.inr (mlit _ b).2
      · exact Or.inl ((mUB j i).2 (Or.inl hj))
    · rw [mUB, mUB]
      by_cases hj : j = js
      · subst hj
        rcases hb Q hQ with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)
      · exact Or.inl (Or.inl hj)
  · rw [cost_split]
    have hPP : ∑ i, (ind piece a W δ C (vP i) + ind piece a W δ C (vX i)) =
        ∑ i, a i + L.sum a := by
      have : ∀ i, ind piece a W δ C (vP i) + ind piece a W δ C (vX i) =
          a i + if i ∈ L then a i else 0 := by
        intro i
        by_cases hiL : i ∈ L
        · have hiQ := hL hiL
          rw [ind_in piece a W δ ((mP i).2 (Or.inr hiL)), ind_in piece a W δ ((mX i).2 hiQ),
            if_pos hiL, wt_vP, wt_vX]
        · rw [if_neg hiL]
          by_cases hiQ : i ∈ Q
          · rw [ind_out piece a W δ (by rw [mP]; tauto), ind_in piece a W δ ((mX i).2 hiQ),
              wt_vX]; omega
          · rw [ind_in piece a W δ ((mP i).2 (Or.inl hiQ)),
              ind_out piece a W δ (by rw [mX]; exact hiQ), wt_vP]
      rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, ← Finset.sum_filter]
      congr 1
      congr 1
      ext i; simp
    have hBB : ∑ b, (ind piece a W δ C (vS b) + ind piece a W δ C (vT b) +
        ind piece a W δ C (vTT b)) = e * (2 * W) := by
      have : ∀ b, ind piece a W δ C (vS b) + ind piece a W δ C (vT b) +
          ind piece a W δ C (vTT b) = 2 * W := by
        intro b
        cases h : code js b
        · rw [ind_out piece a W δ (by rw [mS, h]; simp), ind_in piece a W δ ((mT b).2 h),
            ind_in piece a W δ ((mTT b).2 h), wt_vT, wt_vTT]; omega
        · rw [ind_in piece a W δ ((mS b).2 h), ind_out piece a W δ (by rw [mT, h]; simp),
            ind_out piece a W δ (by rw [mTT, h]; simp), wt_vS] <;> omega
      rw [Finset.sum_congr rfl (fun b _ => this b), sum_const, card_univ, Fintype.card_fin,
        smul_eq_mul]
    have hHH : ∑ j, (ind piece a W δ C (vH j true) + ind piece a W δ C (vH j false)) =
        (2^e - 1) * (2 * δ) := by
      have : ∀ j, ind piece a W δ C (vH j true) + ind piece a W δ C (vH j false) =
          if j = js then 0 else 2 * δ := by
        intro j
        by_cases hj : j = js
        · rw [if_pos hj, ind_out piece a W δ (by rw [mH]; simpa using hj),
            ind_out piece a W δ (by rw [mH]; simpa using hj)]
        · rw [if_neg hj, ind_in piece a W δ ((mH j true).2 hj),
            ind_in piece a W δ ((mH j false).2 hj), wt_vH, wt_vH]; omega
      rw [Finset.sum_congr rfl (fun j _ => this j), sum_ite_js]; omega
    have hUU : ∑ j, ∑ i, (ind piece a W δ C (vU j i) + ind piece a W δ C (vUB j i) +
        ind piece a W δ C (vV j i)) = ∑ j, ∑ i, (a i + wub piece a j i) := by
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
      by_cases hj : j = js <;> by_cases hiQ : i ∈ Q
      · rw [ind_out piece a W δ (by rw [mU]; simpa using hiQ),
          ind_in piece a W δ ((mUB j i).2 (Or.inr hiQ)),
          ind_in piece a W δ ((mV j i).2 (Or.inr hiQ)), wt_vUB, wt_vV]; omega
      · have hnb : ¬ bad piece j i := by
          intro hb; subst hj; exact hiQ (hb Q hQ)
        have hw : wub piece a j i = a i := by simp [wub, hnb]
        rw [ind_in piece a W δ ((mU j i).2 hiQ),
          ind_out piece a W δ (by rw [mUB]; tauto),
          ind_in piece a W δ ((mV j i).2 (Or.inl hj)), wt_vU, wt_vV, hw]; omega
      · rw [ind_out piece a W δ (by rw [mU]; simpa using hiQ),
          ind_in piece a W δ ((mUB j i).2 (Or.inr hiQ)),
          ind_in piece a W δ ((mV j i).2 (Or.inr hiQ)), wt_vUB, wt_vV]; omega
      · rw [ind_in piece a W δ ((mU j i).2 hiQ),
          ind_in piece a W δ ((mUB j i).2 (Or.inl hj)),
          ind_out piece a W δ (by rw [mV]; tauto), wt_vU, wt_vUB]; omega
    rw [hPP, hBB, hHH, hUU]
    unfold Kc
    ring

end UB

section LB
variable {p e : ℕ}

theorem lb_cover (S : Finset (Fin p)) (piece : Fin (2^e) → Finset (Finset (Fin p)))
    (a : Fin p → ℕ) (fam : Finset (Finset (Fin p))) (hne : fam.Nonempty)
    (hcrit : ∀ j T, Cuts fam T → (∀ T' ⊂ T, ¬ Cuts fam T') →
      (∃ i ∈ T, bad piece j i) ∨ (∃ i ∈ T, ∃ k ∈ T, i ∈ S ∧ k ∉ S ∧ bp piece j i k))
    (W δ : ℕ) (hδ : δ = 2 * ∑ i, a i) (hW : W = 5 * (2^e * ∑ i, a i) + ∑ i, a i)
    (C : Finset (Vt p e)) (hC : ∀ u v, adj S piece u v → u ∈ C ∨ v ∈ C) :
    ∃ Q ∈ fam, Kc piece a W δ + (Q.filter (fun i => vP i ∈ C)).sum a ≤
      C.sum (wt piece a W δ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := (cov_iff S piece C).1 hC
  obtain ⟨M, hM⟩ : ∃ x, x = ∑ i, a i := ⟨_, rfl⟩
  obtain ⟨PP, hPP⟩ : ∃ x, x = ∑ i, (ind piece a W δ C (vP i) + ind piece a W δ C (vX i)) :=
    ⟨_, rfl⟩
  obtain ⟨BB, hBB⟩ : ∃ x, x = ∑ b, (ind piece a W δ C (vS b) + ind piece a W δ C (vT b) +
        ind piece a W δ C (vTT b)) := ⟨_, rfl⟩
  obtain ⟨HH, hHH⟩ : ∃ x, x = ∑ j, (ind piece a W δ C (vH j true) +
      ind piece a W δ C (vH j false)) := ⟨_, rfl⟩
  obtain ⟨UU, hUU⟩ : ∃ x, x = ∑ j, ∑ i, (ind piece a W δ C (vU j i) +
      ind piece a W δ C (vUB j i) + ind piece a W δ C (vV j i)) := ⟨_, rfl⟩
  obtain ⟨SB, hSB⟩ : ∃ x, x = ∑ j, ∑ i, (a i + wub piece a j i) := ⟨_, rfl⟩
  obtain ⟨hb, hhb⟩ : ∃ x, x = (2^e - 1) * (2 * δ) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ x, x = 2^e * M := ⟨_, rfl⟩
  have hKc : Kc piece a W δ = M + e * (2 * W) + hb + SB := by
    rw [hM, hhb, hSB]; rfl
  have hcost : C.sum (wt piece a W δ) = PP + BB + HH + UU := by
    rw [cost_split, hPP, hBB, hHH, hUU]
  rw [hKc, hcost]
  have hYb : hb + 4 * M = 4 * Y := by
    obtain ⟨k, hk⟩ : ∃ k, 2^e = k + 1 := ⟨2^e - 1, by have := Nat.one_le_two_pow (n := e); omega⟩
    rw [hhb, hY, hδ, ← hM, hk]; simp only [Nat.add_sub_cancel]; ring
  have hW' : W = 5 * Y + M := by rw [hW, hY, hM]
  have hδ' : δ = 2 * M := by rw [hδ, hM]

  have hPX : M + (univ.filter (fun i => vP i ∈ C ∧ vX i ∈ C)).sum a ≤ PP := by
    rw [hM, hPP, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply sum_le_sum; intro i _
    by_cases hp : vP i ∈ C <;> by_cases hx : vX i ∈ C
    · rw [ind_in piece a W δ hp, ind_in piece a W δ hx, if_pos ⟨hp, hx⟩]; simp
    · rw [ind_in piece a W δ hp, ind_out piece a W δ hx, if_neg (by tauto)]; simp
    · rw [ind_out piece a W δ hp, ind_in piece a W δ hx, if_neg (by tauto)]; simp
    · exact absurd (h1 i) (by tauto)
  have hQs : ∀ Q : Finset (Fin p), (Q.filter (fun i => vP i ∈ C)).sum a ≤ M := by
    intro Q; rw [hM]
    exact Finset.sum_le_sum_of_subset ((filter_subset _ _).trans (subset_univ _))
  have hbit : ∀ b, 2 * W ≤ ind piece a W δ C (vS b) + ind piece a W δ C (vT b) +
      ind piece a W δ C (vTT b) := by
    intro b
    by_cases hs : vS b ∈ C
    · rw [ind_in piece a W δ hs, wt_vS]; omega
    · rw [ind_in piece a W δ ((h2 b).resolve_left hs), ind_in piece a W δ ((h3 b).resolve_left hs),
        wt_vT, wt_vTT]; omega
  have hBB0 : e * (2 * W) ≤ BB := by
    rw [hBB]
    calc e * (2 * W) = ∑ _b : Fin e, 2 * W := by simp
      _ ≤ _ := sum_le_sum (fun b _ => hbit b)
  have hUU0 : SB ≤ UU + Y := by
    rw [hSB, hUU, hY, hM]
    calc ∑ j, ∑ i, (a i + wub piece a j i) ≤ ∑ j : Fin (2^e), ∑ i, (ind piece a W δ C (vU j i) +
          ind piece a W δ C (vUB j i) + ind piece a W δ C (vV j i) + a i) :=
          sum_le_sum (fun j _ => sum_le_sum (fun i _ => locA piece a W δ (h6 j i) (h7 j i)))
      _ = _ := by simp [Finset.sum_add_distrib]
  by_cases hdirty : ∃ b, vS b ∈ C ∧ (vT b ∈ C ∨ vTT b ∈ C)
  ·
    obtain ⟨b0, hs0, ht0⟩ := hdirty
    have hBB1 : e * (2 * W) + W ≤ BB := by
      rw [hBB]
      calc e * (2 * W) + W = ∑ b : Fin e, (2 * W + if b = b0 then W else 0) := by
            simp [Finset.sum_add_distrib]
        _ ≤ _ := by
          apply sum_le_sum; intro b _
          by_cases hb0 : b = b0
          · subst hb0; rw [if_pos rfl, ind_in piece a W δ hs0, wt_vS]
            rcases ht0 with h | h
            · rw [ind_in piece a W δ h, wt_vT]; omega
            · rw [ind_in piece a W δ h, wt_vTT]; omega
          · rw [if_neg hb0]; have := hbit b; omega
    obtain ⟨Q0, hQ0⟩ := hne
    refine ⟨Q0, hQ0, ?_⟩
    have := hQs Q0
    omega
  push_neg at hdirty
  obtain ⟨js, hjs⟩ := code_surj (e := e) (fun b => decide (vS (p := p) b ∈ C))
  have hcodeS : ∀ b, code js b = true ↔ vS (p := p) b ∈ C := by intro b; rw [hjs]; simp
  have hlitout : ∀ j, j ≠ js → ∃ b, ∀ c, hubLit (p := p) j c b ∉ C ∧ ubLit (p := p) j c b ∉ C := by
    intro j hj
    have : ∃ b, code j b ≠ code js b := by
      by_contra h; push_neg at h; exact hj (code_inj j js h)
    obtain ⟨b, hb⟩ := this
    refine ⟨b, fun c => ?_⟩
    unfold hubLit ubLit
    cases hcj : code j b
    · have hjsb : code js b = true := by rw [hcj] at hb; cases h : code js b <;> simp_all
      have hS := (hcodeS b).1 hjsb
      obtain ⟨hT, hTT⟩ := hdirty b hS
      cases c <;> simp [hT, hTT]
    · have hjsb : code js b = false := by rw [hcj] at hb; cases h : code js b <;> simp_all
      have hS : vS (p := p) b ∉ C := fun h => by have := (hcodeS b).2 h; simp_all
      simp [hS]
  have hHin : ∀ j, j ≠ js → ∀ c, vH (p := p) j c ∈ C := by
    intro j hj c
    obtain ⟨b, hb⟩ := hlitout j hj
    exact (h4 j c b).resolve_right (hb c).1
  have hother : ∀ j, j ≠ js → ∀ i, a i + wub piece a j i ≤ ind piece a W δ C (vU j i) +
      ind piece a W δ C (vUB j i) + ind piece a W δ C (vV j i) := by
    intro j hj i
    obtain ⟨b, hb⟩ := hlitout j hj
    exact locC piece a W δ (h7 j i) ((h9 j i b).resolve_right (hb _).2)
  by_cases hhub : vH (p := p) js true ∉ C ∧ vH (p := p) js false ∉ C
  · have hHout : ∀ i, vH (p := p) js (cls S i) ∉ C := by
      intro i; rcases Bool.eq_false_or_eq_true (cls S i) with h | h <;> rw [h] <;> tauto
    have hUU1 : SB + (univ.filter (fun i => vX i ∉ C ∧ (vUB js i ∈ C ∨ bad piece js i))).sum a ≤ UU := by
      have e1 : ∑ j : Fin (2^e), ∑ i, (if j = js ∧ (vX i ∉ C ∧ (vUB js i ∈ C ∨ bad piece js i)) then a i else 0) =
          (univ.filter (fun i => vX i ∉ C ∧ (vUB js i ∈ C ∨ bad piece js i))).sum a := by
        rw [Finset.sum_comm, Finset.sum_filter]
        apply sum_congr rfl; intro i _
        split_ifs with hc
        · simp [hc]
        · simp [hc]
      rw [hSB, hUU, ← e1, ← Finset.sum_add_distrib]
      apply sum_le_sum; intro j _
      rw [← Finset.sum_add_distrib]
      apply sum_le_sum; intro i _
      by_cases hj : j = js
      · subst hj
        have hV : vV j i ∈ C := (h8 j i).resolve_right (hHout i)
        by_cases hc : vX i ∉ C ∧ (vUB j i ∈ C ∨ bad piece j i)
        · rw [if_pos ⟨rfl, hc⟩]
          exact locD piece a W δ ((h5 j i).resolve_left hc.1) hV hc.2
        · rw [if_neg (by tauto)]
          have := locB piece a W δ (h6 j i) hV; omega
      · rw [if_neg (by tauto)]
        have := hother j hj i; omega
    have hHH1 : hb ≤ HH := by
      rw [hHH, hhb]
      calc (2^e - 1) * (2 * δ) = ∑ j : Fin (2^e), (if j = js then 0 else 2 * δ) := by
            rw [sum_ite_js]; simp
        _ ≤ _ := by
          apply sum_le_sum; intro j _
          by_cases hj : j = js
          · rw [if_pos hj]; omega
          · rw [if_neg hj, ind_in piece a W δ (hHin j hj true),
              ind_in piece a W δ (hHin j hj false), wt_vH, wt_vH]; omega
    let B : Finset (Fin p) := univ.filter (fun i => vX i ∉ C ∧ vUB js i ∉ C ∧ ¬ bad piece js i)
    have hQex : ∃ Q ∈ fam, ∀ i ∈ B, i ∉ Q := by
      by_contra hno
      push_neg at hno
      obtain ⟨T, hTB, hTc, hTmin⟩ := min_trans fam B hno
      rcases hcrit js T hTc hTmin with ⟨i, hiT, hb⟩ | ⟨i, hiT, k, hkT, hiS, hkS, hbp⟩
      · exact (mem_filter.1 (hTB hiT)).2.2.2 hb
      · have hi := (mem_filter.1 (hTB hiT)).2
        have hk := (mem_filter.1 (hTB hkT)).2
        rcases h10 js i k hiS hkS hbp with h | h
        · exact hi.2.1 h
        · exact hk.2.1 h
    obtain ⟨Q, hQ, hQB⟩ := hQex
    refine ⟨Q, hQ, ?_⟩
    have hsub : (Q.filter (fun i => vP i ∈ C)).sum a ≤
        (univ.filter (fun i => vP i ∈ C ∧ vX i ∈ C)).sum a + (univ.filter (fun i => vX i ∉ C ∧ (vUB js i ∈ C ∨ bad piece js i))).sum a := by
      have hss : Q.filter (fun i => vP i ∈ C) ⊆
          univ.filter (fun i => vP i ∈ C ∧ vX i ∈ C) ∪ univ.filter (fun i => vX i ∉ C ∧ (vUB js i ∈ C ∨ bad piece js i)) := by
        intro i hi
        obtain ⟨hiQ, hiP⟩ := mem_filter.1 hi
        rw [mem_union]
        by_cases hx : vX i ∈ C
        · left; exact mem_filter.2 ⟨mem_univ _, hiP, hx⟩
        · right
          refine mem_filter.2 ⟨mem_univ _, hx, ?_⟩
          by_contra hc
          push_neg at hc
          exact hQB i (mem_filter.2 ⟨mem_univ _, hx, hc.1, hc.2⟩) hiQ
      have k1 : (Q.filter (fun i => vP i ∈ C)).sum a ≤
          (univ.filter (fun i => vP i ∈ C ∧ vX i ∈ C) ∪
            univ.filter (fun i => vX i ∉ C ∧ (vUB js i ∈ C ∨ bad piece js i))).sum a :=
        Finset.sum_le_sum_of_subset hss
      have k2 : (univ.filter (fun i => vP i ∈ C ∧ vX i ∈ C) ∪
            univ.filter (fun i => vX i ∉ C ∧ (vUB js i ∈ C ∨ bad piece js i))).sum a +
          (univ.filter (fun i => vP i ∈ C ∧ vX i ∈ C) ∩
            univ.filter (fun i => vX i ∉ C ∧ (vUB js i ∈ C ∨ bad piece js i))).sum a =
          (univ.filter (fun i => vP i ∈ C ∧ vX i ∈ C)).sum a +
            (univ.filter (fun i => vX i ∉ C ∧ (vUB js i ∈ C ∨ bad piece js i))).sum a :=
        Finset.sum_union_inter
      omega
    omega
  · have hHH2 : hb + δ ≤ HH := by
      rw [hHH, hhb]
      calc (2^e - 1) * (2 * δ) + δ = ∑ j : Fin (2^e), (if j = js then δ else 2 * δ) := by
            rw [sum_ite_js]; ring
        _ ≤ _ := by
          apply sum_le_sum; intro j _
          by_cases hj : j = js
          · rw [if_pos hj]; subst hj
            by_cases ht : vH (p := p) j true ∈ C
            · rw [ind_in piece a W δ ht, wt_vH]; omega
            · have hf : vH (p := p) j false ∈ C := by tauto
              rw [ind_in piece a W δ hf, wt_vH]; omega
          · rw [if_neg hj, ind_in piece a W δ (hHin j hj true),
              ind_in piece a W δ (hHin j hj false), wt_vH, wt_vH]; omega
    have hUU2 : SB ≤ UU + M := by
      have e1 : ∑ j : Fin (2^e), ∑ i, (if j = js then a i else 0) = M := by
        rw [Finset.sum_comm, hM]
        apply sum_congr rfl; intro i _
        simp
      rw [hSB, hUU, ← e1, ← Finset.sum_add_distrib]
      apply sum_le_sum; intro j _
      rw [← Finset.sum_add_distrib]
      apply sum_le_sum; intro i _
      by_cases hj : j = js
      · rw [if_pos hj]; exact locA piece a W δ (h6 j i) (h7 j i)
      · rw [if_neg hj]; have := hother j hj i; omega
    obtain ⟨Q0, hQ0⟩ := hne
    refine ⟨Q0, hQ0, ?_⟩
    have := hQs Q0
    omega

end LB

section Final
variable {p e : ℕ}

def side0 (S : Finset (Fin p)) : Vt p e → Prop
  | Sum.inl (Sum.inl i) => i ∉ S
  | Sum.inl (Sum.inr i) => i ∈ S
  | Sum.inr (Sum.inl (Sum.inl _)) => True
  | Sum.inr (Sum.inl (Sum.inr (Sum.inl _))) => True
  | Sum.inr (Sum.inl (Sum.inr (Sum.inr _))) => False
  | Sum.inr (Sum.inr (Sum.inl (_, c))) => c = false
  | Sum.inr (Sum.inr (Sum.inr (_, i, r))) => (r = 0 ∧ i ∉ S) ∨ (r ≠ 0 ∧ i ∈ S)

instance instDecSide0 (S : Finset (Fin p)) : DecidablePred (side0 (e := e) S) :=
  fun _ => Classical.dec _

theorem bip_ok (S : Finset (Fin p)) (piece : Fin (2^e) → Finset (Finset (Fin p))) :
    ∀ u v : Vt p e, adj S piece u v → u ∉ univ.image (vS (p := p)) →
      v ∉ univ.image (vS (p := p)) →
      (u ∈ univ.filter (side0 S) ↔ v ∉ univ.filter (side0 S)) := by
  classical
  intro u v huv hu hv
  have hSD : ∀ b, vS (p := p) (e := e) b ∈ univ.image (vS (p := p)) :=
    fun b => mem_image.2 ⟨b, mem_univ _, rfl⟩
  simp only [mem_filter, mem_univ, true_and]
  rcases huv with ⟨i, rfl, rfl⟩ | ⟨b, rfl, rfl⟩ | ⟨b, rfl, rfl⟩ | ⟨j, c, b, rfl, rfl⟩ |
      ⟨j, i, rfl, rfl⟩ | ⟨j, i, rfl, rfl⟩ | ⟨j, i, rfl, rfl⟩ | ⟨j, i, rfl, rfl⟩ |
      ⟨j, i, b, rfl, rfl⟩ | ⟨j, i, k, hi, hk, hb, rfl, rfl⟩
  · simp [side0, vP, vX]
  · exact absurd (hSD b) hu
  · exact absurd (hSD b) hu
  · unfold hubLit at hv ⊢
    split_ifs with h1 h2
    · rw [if_pos h1] at hv; exact absurd (hSD b) hv
    · subst h2; simp [side0, vH, vT]
    · simp only [Bool.not_eq_true] at h2; subst h2; simp [side0, vH, vTT]
  · simp [side0, vX, vU]
  · simp [side0, vU, vUB]
  · simp [side0, vU, vV]
  · simp only [side0, vV, vH, cls]; by_cases h : i ∈ S <;> simp [h]
  · unfold ubLit at hv ⊢
    split_ifs with h1 h2
    · rw [if_pos h1] at hv; exact absurd (hSD b) hv
    · simp only [cls, decide_eq_true_eq] at h2; simp [side0, vUB, vTT, h2]
    · simp only [cls, decide_eq_true_eq] at h2; simp [side0, vUB, vT, h2]
  · simp [side0, vUB, hi, hk]

theorem card_Vt (p e : ℕ) : Fintype.card (Vt p e) = 2 * p + 3 * e + 2^e * 2 + 2^e * (p * 3) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

theorem construct {p d e : ℕ} (hed : e ≤ d) (a : Fin p → ℕ) (fam : Finset (Finset (Fin p)))
    (hne : fam.Nonempty) (S : Finset (Fin p)) (piece : Fin (2^e) → Finset (Finset (Fin p)))
    (hcov : ∀ X ∈ fam, ∃ j, X ∈ piece j)
    (hcrit : ∀ j T, Cuts fam T → (∀ T' ⊂ T, ¬ Cuts fam T') →
      (∃ i ∈ T, bad piece j i) ∨ (∃ i ∈ T, ∃ k ∈ T, i ∈ S ∧ k ∉ S ∧ bp piece j i k))
    (hcard : 2 * p + 3 * e + 2^e * 2 + 2^e * (p * 3) ≤
      5*d+4*p+2+(3*(p+(p*p)/4)+1)*2^d) :
    Pool p d a fam true := by
  classical
  refine pool_of_gadget hne true (adj S piece) (adj_irr S piece)
    (wt piece a (5 * (2^e * ∑ i, a i) + ∑ i, a i) (2 * ∑ i, a i)) vP ?_ (fun i => rfl)
    (univ.image (vS (p := p))) (univ.filter (side0 S)) ?_ (bip_ok S piece)
    (Kc piece a (5 * (2^e * ∑ i, a i) + ∑ i, a i) (2 * ∑ i, a i)) ?_ ?_ ?_
  · intro i j h; simpa [vP] using h
  · exact card_image_le.trans (by simpa using hed)
  · intro _; rw [card_Vt]; exact hcard
  · intro Q hQ L hL
    obtain ⟨j, hj⟩ := hcov Q hQ
    obtain ⟨C, hC, hP, hs⟩ := ub_cover S piece a (5 * (2^e * ∑ i, a i) + ∑ i, a i)
      (2 * ∑ i, a i) j Q L hj hL
    exact ⟨C, hC, hP, hs.le⟩
  · intro C hC
    exact lb_cover S piece a fam hne hcrit _ _ rfl rfl C hC

theorem pool_tf {p d : ℕ} {a : Fin p → ℕ} {fam : Finset (Finset (Fin p))}
    (h : Pool p d a fam true) : Pool p d a fam false := by
  obtain ⟨n, K, G, port, w, h1, h2, h3, -, h5, h6, h7⟩ := h
  exact ⟨n, K, G, port, w, h1, h2, h3, fun h => absurd h (by simp), h5, h6, h7⟩

theorem sufficiency {p d : ℕ} (a : Fin p → ℕ) {fam : Finset (Finset (Fin p))}
    (hne : fam.Nonempty) (hc : Crit p d fam) : Pool p d a fam true := by
  obtain ⟨S, piece, -, hcov, hcr⟩ := hc
  by_cases hp : 2 ≤ p
  · refine construct le_rfl a fam hne S piece hcov ?_ ?_
    · intro j T hT hmin
      rcases hcr j T hT (fun i hi hc => by refine hmin _ ?_ hc; convert Finset.erase_ssubset hi) with
        ⟨i, hi, h⟩ | ⟨i, hi, k, hk, hiS, hkS, h⟩
      · left
        refine ⟨i, hi, fun X hX => ?_⟩
        obtain ⟨y, hy, hyX⟩ := h X hX
        simp only [Finset.mem_singleton] at hy
        exact hy ▸ hyX
      · right
        refine ⟨i, hi, k, hk, hiS, hkS, fun X hX => ?_⟩
        obtain ⟨y, hy, hyX⟩ := h X hX
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact Or.inl hyX
        · exact Or.inr hyX
    · have hq : 1 ≤ p * p / 4 := by
        rw [Nat.le_div_iff_mul_le (by norm_num)]; nlinarith
      generalize 2^d = X
      generalize p * p / 4 = q at hq ⊢
      have hXq : X ≤ q * X := Nat.le_mul_of_pos_left _ hq
      have e1 : (3 * (p + q) + 1) * X = 3 * (p * X) + 3 * (q * X) + X := by ring
      have e2 : X * (p * 3) = 3 * (p * X) := by ring
      rw [e1, e2]; omega
  · refine construct (e := 0) (Nat.zero_le d) a fam hne S (fun _ => fam)
      (fun X hX => ⟨0, hX⟩) ?_ ?_
    · intro j T hT _
      left
      obtain ⟨Q0, hQ0⟩ := hne
      obtain ⟨i, hi, -⟩ := hT Q0 hQ0
      refine ⟨i, hi, fun X hX => ?_⟩
      obtain ⟨y, -, hyX⟩ := hT X hX
      have : y = i := Fin.ext (by have := y.2; have := i.2; omega)
      exact this ▸ hyX
    · have h1 : 1 ≤ 2^d := Nat.one_le_two_pow
      have : 3 * p + 1 ≤ (3 * (p + p * p / 4) + 1) * 2^d := by
        calc 3 * p + 1 ≤ 3 * (p + p * p / 4) + 1 := by omega
          _ ≤ _ := Nat.le_mul_of_pos_right _ h1
      simp only [pow_zero]
      omega

theorem main (p d : ℕ) (a : Fin p → ℕ) (ha : ∀ i, 0 < a i) (fam : Finset (Finset (Fin p)))
    (hne : fam.Nonempty) :
    (Pool p d a fam false ↔ Crit p d fam) ∧ (Crit p d fam → Pool p d a fam true) :=
  ⟨⟨necessity ha hne, fun h => pool_tf (sufficiency a hne h)⟩, sufficiency a hne⟩

end Final

end

end PEqualNP.Outside.L_lib_1696

theorem PEqualNP.Outside.L_lib_1696 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p d : Nat) (a : Fin p → Nat), (∀ i, 0 < a i) →
let hits := fun {n : Nat} (G : Finset (Fin n × Fin n)) (C : Finset (Fin n)) =>
  ∀ edge ∈ G, edge.1 ∈ C ∨ edge.2 ∈ C
let bipOn := fun {n : Nat} (G : Finset (Fin n × Fin n)) (U S : Finset (Fin n)) =>
  ∀ edge ∈ G, edge.1 ∈ U → edge.2 ∈ U → (edge.1 ∈ S ↔ edge.2 ∉ S)
let pool := fun (fam : Finset (Finset (Fin p))) (bounded : Bool) =>
  ∃ (n K : Nat) (G : Finset (Fin n × Fin n)) (port : Fin p → Fin n) (w : Fin n → Nat),
    (∀ edge ∈ G, edge.1 < edge.2) ∧ Function.Injective port ∧ (∀ i, w (port i) = a i) ∧
    (bounded = true → n ≤ 5*d+4*p+2+(3*(p+(p*p)/4)+1)*2^d) ∧
    (∃ D S : Finset (Fin n), D.card ≤ d ∧ bipOn G (Finset.univ \ D) S) ∧
    (∀ b : Nat, (∃ C, hits G C ∧ C.sum w ≤ b) ↔ K ≤ b) ∧
    ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
      (∀ edge ∈ F, edge.1 < edge.2) → ∀ b : Nat,
        ((∃ C I, hits G C ∧ hits F I ∧ (∀ edge ∈ A, port edge.1 ∈ C ∨ edge.2 ∈ I) ∧
          C.sum w + I.card ≤ K+b) ↔
         ∃ Q ∈ fam, ∃ (L : Finset (Fin p)) (I : Finset (Fin t)), L ⊆ Q ∧ hits F I ∧
           (∀ edge ∈ A, edge.1 ∈ Q → edge.1 ∈ L ∨ edge.2 ∈ I) ∧ L.sum a + I.card ≤ b)
∀ fam : Finset (Finset (Fin p)), fam.Nonempty →
  (∀ X ∈ fam, ∀ Y ∈ fam, X ⊆ Y → X = Y) →
  let cuts := fun (B : Finset (Finset (Fin p))) (T : Finset (Fin p)) =>
    ∀ X ∈ B, ∃ i ∈ T, i ∈ X
  let criterion :=
    ∃ (S : Finset (Fin p)) (piece : Fin (2^d) → Finset (Finset (Fin p))),
      (∀ j, (piece j).Nonempty ∧ piece j ⊆ fam) ∧
      (∀ X ∈ fam, ∃ j, X ∈ piece j) ∧
      ∀ j (T : Finset (Fin p)), cuts fam T → (∀ i ∈ T, ¬ cuts fam (T.erase i)) →
        (∃ i ∈ T, cuts (piece j) {i}) ∨
        (∃ i ∈ T, ∃ k ∈ T, i ∈ S ∧ k ∉ S ∧ cuts (piece j) {i,k})
  (pool fam false ↔ criterion) ∧ (criterion → pool fam true) := by
  intro p d a ha hits bipOn pool fam hne hanti cuts criterion
  exact PEqualNP.Outside.L_lib_1696.main p d a ha fam hne
