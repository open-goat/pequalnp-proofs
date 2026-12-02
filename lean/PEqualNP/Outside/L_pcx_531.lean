import Mathlib

namespace PEqualNP.Outside.L_pcx_531

def PM {n : Nat} (A : Finset (Fin n × Fin n)) : Prop :=
  ∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ A

noncomputable def Recover {n : Nat} (r m : Nat)
    (D : Finset (Fin n × Fin n)) (twoBatches : Bool) : Prop := by
  classical
  exact ∃ (ask : Nat → List Bool → Finset (Fin n × Fin n))
      (decode : List Bool → Finset (Fin n × Fin n)),
    ∀ X ⊆ D, X.card ≤ 1 → ∀ y : Fin m → Bool,
      let w := List.ofFn y
      (∀ i : Fin m,
        let history := if twoBatches then
          (if i.val < r-1 then [] else w.take (r-1)) else w.take i.val
        y i = decide (PM (ask i.val history \ X))) → decode w = X

-- Supported permutation argument adapted from accepted commit
-- 6f0f29ddb48b1e7d818c22f17763701ad2978540,
-- lean/PEqualNP/Outside/L_meta_25886.lean.
lemma supported531 {n b : ℕ} (hb : 0 < b)
    (M : Fin n → Fin n → ℕ)
    (hr : ∀ i, ∑ j, M i j = b) (hc : ∀ j, ∑ i, M i j = b) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, 0 < M i (σ i) := by
  classical
  let S := fun i => (Finset.univ : Finset (Fin n)).filter (fun j => 0 < M i j)
  have hall : ∀ A : Finset (Fin n), A.card ≤ (A.biUnion S).card := by
    intro A
    have h1 : ∑ i ∈ A, ∑ j ∈ S i, M i j = A.card * b := by
      have ht : ∀ i, ∑ j ∈ S i, M i j = b := by
        intro i
        rw [← hr i]
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro j _ hj
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        omega
      simp [ht]
    have h2 : ∑ i : Fin n, ∑ j ∈ A.biUnion S, M i j = (A.biUnion S).card * b := by
      rw [Finset.sum_comm]
      simp [hc]
    have hle : A.card * b ≤ (A.biUnion S).card * b := by
      rw [← h1, ← h2]
      calc
        _ ≤ ∑ i ∈ A, ∑ j ∈ A.biUnion S, M i j := by
          apply Finset.sum_le_sum
          intro i hi
          exact Finset.sum_le_sum_of_subset (Finset.subset_biUnion_of_mem S hi)
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    exact Nat.le_of_mul_le_mul_right hle hb
  obtain ⟨g, hg, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' S).mp hall
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg), ?_⟩
  intro i
  exact (Finset.mem_filter.mp (hmem i)).2

lemma matrixDecompose531 {n r : ℕ} (M : Fin n → Fin n → ℕ)
    (hr : ∀ i, ∑ j, M i j = r) (hc : ∀ j, ∑ i, M i j = r) :
    ∃ p : Fin r → Equiv.Perm (Fin n),
      ∀ i j, (∑ a, if p a i = j then 1 else 0) = M i j := by
  classical
  induction r generalizing M with
  | zero =>
      refine ⟨Fin.elim0, ?_⟩
      intro i j
      have h : M i j ≤ ∑ k, M i k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      simp only [hr] at h
      simp [Nat.eq_zero_of_le_zero h]
  | succ r ih =>
      obtain ⟨q, hq⟩ := supported531 (Nat.succ_pos r) M hr hc
      let N : Fin n → Fin n → ℕ := fun i j => M i j - if q i = j then 1 else 0
      have hle (i j : Fin n) : (if q i = j then 1 else 0) ≤ M i j := by
        split_ifs with h
        · subst j; exact hq i
        · omega
      have row (i : Fin n) : ∑ j, N i j = r := by
        simp only [N]
        rw [Finset.sum_tsub_distrib Finset.univ (fun j _ => hle i j)]
        simp [hr]
      have col (j : Fin n) : ∑ i, N i j = r := by
        simp only [N]
        rw [Finset.sum_tsub_distrib Finset.univ (fun i _ => hle i j)]
        have eq (i : Fin n) : q i = j ↔ i = q.symm j := q.apply_eq_iff_eq_symm_apply
        simp_rw [eq]
        simp [hc]
      obtain ⟨p, hp⟩ := ih N row col
      refine ⟨Fin.cons q p, ?_⟩
      intro i j
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hp]
      exact Nat.add_sub_of_le (hle i j)

lemma decompose531 {n r : Nat} (hn : 0 < n) (D : Finset (Fin n × Fin n))
    (hreg : ∀ i, (D.filter (fun u => u.1 = i)).card = r ∧
      (D.filter (fun u => u.2 = i)).card = r) :
    ∃ p : Fin r → Equiv.Perm (Fin n),
      (∀ a i, (i,p a i) ∈ D) ∧
      ∀ e : Fin n × Fin n, e ∈ D ↔ ∃! a : Fin r, p a e.1 = e.2 := by
  classical
  let M : Fin n → Fin n → ℕ := fun i j => if (i,j) ∈ D then 1 else 0
  have rowCard (i : Fin n) : (Finset.univ.filter (fun j : Fin n => (i,j) ∈ D)).card =
      (D.filter (fun u => u.1 = i)).card := by
    symm
    apply Finset.card_bij (fun e _ => e.2)
    · intro e he
      obtain ⟨he, hi⟩ := Finset.mem_filter.mp he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [← hi] using he
    · intro e he f hf eq
      exact Prod.ext ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm) eq
    · intro j hj
      refine ⟨(i,j), ?_, rfl⟩
      simpa using (Finset.mem_filter.mp hj).2
  have colCard (j : Fin n) : (Finset.univ.filter (fun i : Fin n => (i,j) ∈ D)).card =
      (D.filter (fun u => u.2 = j)).card := by
    symm
    apply Finset.card_bij (fun e _ => e.1)
    · intro e he
      obtain ⟨he, hj⟩ := Finset.mem_filter.mp he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [← hj] using he
    · intro e he f hf eq
      exact Prod.ext eq ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm)
    · intro i hi
      refine ⟨(i,j), ?_, rfl⟩
      simpa using (Finset.mem_filter.mp hi).2
  have hr (i : Fin n) : ∑ j, M i j = r := by
    simpa [M, rowCard] using (hreg i).1
  have hc (j : Fin n) : ∑ i, M i j = r := by
    simpa [M, colCard] using (hreg j).2
  obtain ⟨p, hp⟩ := matrixDecompose531 M hr hc
  refine ⟨p, ?_, ?_⟩
  · intro a i
    have hs : (if p a i = p a i then 1 else 0) ≤
        ∑ b : Fin r, if p b i = p a i then 1 else 0 :=
      Finset.single_le_sum (f := fun b : Fin r => if p b i = p a i then (1 : Nat) else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    rw [hp] at hs
    by_contra he
    simp [M, he] at hs
  intro e
  have eq : (Finset.univ.filter (fun a : Fin r => p a e.1 = e.2)).card =
      if e ∈ D then 1 else 0 := by simpa [M] using hp e.1 e.2
  constructor
  · intro he
    rw [if_pos he, Finset.card_eq_one] at eq
    obtain ⟨a, ha⟩ := eq
    have mem (x : Fin r) : p x e.1 = e.2 ↔ x = a := by
      have h := congrArg (fun S : Finset (Fin r) => x ∈ S) ha
      simpa using h
    exact ⟨a, (mem a).mpr rfl, fun x hx => (mem x).mp hx⟩
  · rintro ⟨a, ha, _⟩
    by_contra he
    rw [if_neg he, Finset.card_eq_zero] at eq
    have hm : a ∈ Finset.univ.filter (fun a : Fin r => p a e.1 = e.2) := by simp [ha]
    rw [eq] at hm
    exact Finset.notMem_empty a hm

lemma boardCard531 {n r : Nat} (D : Finset (Fin n × Fin n))
    (hreg : ∀ i, (D.filter (fun u => u.1 = i)).card = r ∧
      (D.filter (fun u => u.2 = i)).card = r) :
    D.card = n * r := by
  classical
  have row (i : Fin n) : (D.filter (fun u => u.1 = i)).card = r := (hreg i).1
  calc
    D.card = ∑ i : Fin n, (D.filter (fun u => u.1 = i)).card :=
      Finset.card_eq_sum_card_fiberwise (fun e _ => Finset.mem_univ e.1)
    _ = n * r := by simp [row]

lemma binarySum531 (k : Nat) : (∑ j ∈ Finset.range k, 2 ^ j) + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, Nat.pow_succ]
      omega

lemma arithmetic531 {n r m : Nat} (hn : 4 ≤ n) (hr : 0 < r)
    (hc : n * r ≤ ∑ j ∈ Finset.range m, min n (2 ^ j)) :
    r + Nat.log2 n ≤ m := by
  let k := Nat.log2 n
  have hk : 2 ^ k ≤ n := (Nat.le_log2 (by omega : n ≠ 0)).mp (Nat.le_refl k)
  by_contra h
  have hm : m < r + k := by dsimp only [k]; omega
  by_cases hmk : m ≤ k
  · have hcap : (∑ j ∈ Finset.range m, min n (2 ^ j)) ≤
        ∑ j ∈ Finset.range m, 2 ^ j :=
      Finset.sum_le_sum (fun j _ => min_le_right n (2 ^ j))
    have hpow : 2 ^ m ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hmk
    have hsum := binarySum531 m
    have hnr : n ≤ n * r := by nlinarith
    omega
  · have hkm : k ≤ m := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkm
    have hcap : (∑ j ∈ Finset.range m, min n (2 ^ j)) ≤
        (∑ j ∈ Finset.range k, 2 ^ j) + d * n := by
      rw [hd, Finset.sum_range_add]
      apply Nat.add_le_add
      · exact Finset.sum_le_sum (fun j _ => min_le_right n (2 ^ j))
      · calc
          (∑ j ∈ Finset.range d, min n (2 ^ (k+j))) ≤
              ∑ _j ∈ Finset.range d, n :=
            Finset.sum_le_sum (fun j _ => min_le_left n (2 ^ (k+j)))
          _ = d * n := by simp
    have hsum := binarySum531 k
    have hdlt : d < r := by omega
    have hmul : (d+1) * n ≤ r * n := Nat.mul_le_mul_right n hdlt
    nlinarith

private lemma ofFn_snoc_take {m k : Nat} (y : Fin m → Bool) (a : Bool)
    (hk : k ≤ m) :
    (List.ofFn (Fin.snoc y a)).take k = (List.ofFn y).take k := by
  apply List.ext_getElem
  · simp [List.length_take, Nat.min_eq_left hk, Nat.min_eq_left (by omega : k ≤ m+1)]
  · intro i hi hi'
    have him : i < m := by
      simp only [List.length_take, List.length_ofFn] at hi'
      omega
    simp only [List.getElem_take, List.getElem_ofFn]
    simp [Fin.snoc, him]

/-- A causal Boolean protocol has a transcript, independently of any recovery property. -/
private lemma causal_transcript (F : Nat → List Bool → Bool) (m : Nat) :
    ∃ y : Fin m → Bool, ∀ i, y i = F i.val ((List.ofFn y).take i.val) := by
  induction m with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨y, hy⟩ := ih
    let a := F m (List.ofFn y)
    refine ⟨Fin.snoc y a, ?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
      change a = F m ((List.ofFn (Fin.snoc y a)).take m)
      rw [ofFn_snoc_take y a le_rfl]
      have ht : (List.ofFn y).take m = List.ofFn y := by
        simpa only [List.length_ofFn] using (List.take_length (l := List.ofFn y))
      rw [ht]
    · rw [Fin.snoc_castSucc]
      change y j = F j.val ((List.ofFn (Fin.snoc y a)).take j.val)
      rw [ofFn_snoc_take y a (Nat.le_of_lt j.isLt)]
      exact hy j

private lemma protocol_transcript {n : Nat} (r m : Nat) (b : Bool)
    (ask : Nat → List Bool → Finset (Fin n × Fin n))
    (X : Finset (Fin n × Fin n)) :
    ∃ y : Fin m → Bool, ∀ i : Fin m,
      y i = @decide (PM (ask i.val
        (if b then (if i.val < r-1 then [] else (List.ofFn y).take (r-1))
          else (List.ofFn y).take i.val) \ X)) (Classical.propDecidable _) := by
  classical
  obtain ⟨y, hy⟩ := causal_transcript
    (fun i pref => decide (PM (ask i
      (if b then (if i < r-1 then [] else pref.take (r-1)) else pref) \ X))) m
  refine ⟨y, fun i => ?_⟩
  have h := hy i
  cases b with
  | false => simpa using h
  | true =>
    by_cases hi : i.val < r-1
    · simpa [hi] using h
    · simpa [hi, List.take_take, Nat.min_eq_left (by omega : r-1 ≤ i.val)] using h

/-- Every edge whose deletion destroys a matching belongs to each intact matching. -/
private lemma essential_mem {n : Nat} (A : Finset (Fin n × Fin n))
    (p : Equiv.Perm (Fin n)) (hp : ∀ i, (i,p i) ∈ A)
    (e : Fin n × Fin n) (he : ¬ PM (A \ {e})) : e = (e.1,p e.1) := by
  classical
  by_contra hne
  apply he
  refine ⟨p, fun i => Finset.mem_sdiff.mpr ⟨hp i, ?_⟩⟩
  simp only [Finset.mem_singleton]
  intro h
  apply hne
  have hi : i = e.1 := congrArg Prod.fst h
  exact h.symm.trans (congrArg (fun j => (j,p j)) hi)

private lemma bool_other531 (a b c : Bool) (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma decide_agree531 {P Q : Prop} (dp : Decidable P) (dq : Decidable Q)
    (h : P ↔ Q) : @decide P dp = @decide Q dq := by
  cases dp <;> cases dq <;> simp_all

-- First-divergence capacity adapted from L_lib_2383.lean,
-- solveA_imp_bounds, at 6f0f29ddb48b1e7d818c22f17763701ad2978540.
-- The matching-specific replacement for the star bound is essential_mem.
set_option maxHeartbeats 2000000 in
lemma lower531_capacity {n : Nat} (r m : Nat)
    (D : Finset (Fin n × Fin n)) (b : Bool) (hrec : Recover r m D b) :
    D.card ≤ ∑ j ∈ Finset.range m, min n (2 ^ j) := by
  classical
  obtain ⟨ask, decode, hdecode⟩ := hrec
  let bits : Finset (Fin n × Fin n) → Fin m → Bool :=
    fun X => Classical.choose (protocol_transcript r m b ask X)
  have hbits : ∀ X, ∀ i : Fin m,
      bits X i = decide (PM (ask i.val
        (if b then (if i.val < r-1 then [] else (List.ofFn (bits X)).take (r-1))
          else (List.ofFn (bits X)).take i.val) \ X)) :=
    fun X => Classical.choose_spec (protocol_transcript r m b ask X)
  have hdec : ∀ X ⊆ D, X.card ≤ 1 → decode (List.ofFn (bits X)) = X := by
    intro X hX hc
    exact hdecode X hX hc (bits X) (hbits X)
  let E := {e // e ∈ D}
  have hinj : ∀ e f : E, bits {e.val} = bits {f.val} → e = f := by
    intro e f h
    have he := hdec {e.val} (Finset.singleton_subset_iff.mpr e.property) (by simp)
    have hf := hdec {f.val} (Finset.singleton_subset_iff.mpr f.property) (by simp)
    rw [h] at he
    have hef : ({e.val} : Finset (Fin n × Fin n)) = {f.val} := he.symm.trans hf
    exact Subtype.ext (Finset.singleton_injective hef)
  have hdiff : ∀ e : E, ∃ k : Fin m, bits {e.val} k ≠ bits ∅ k := by
    intro e
    by_contra hn
    push_neg at hn
    have he := hdec {e.val} (Finset.singleton_subset_iff.mpr e.property) (by simp)
    have hz := hdec ∅ (Finset.empty_subset D) (by simp)
    rw [show bits {e.val} = bits ∅ from funext hn] at he
    have hh : ({e.val} : Finset (Fin n × Fin n)) = ∅ := he.symm.trans hz
    simpa using hh
  let diffSet : E → Finset (Fin m) := fun e =>
    Finset.univ.filter (fun k => bits {e.val} k ≠ bits ∅ k)
  have hne : ∀ e, (diffSet e).Nonempty := by
    intro e
    obtain ⟨k,hk⟩ := hdiff e
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  let firstDiff : E → Fin m := fun e => (diffSet e).min' (hne e)
  have hfd_ne : ∀ e, bits {e.val} (firstDiff e) ≠ bits ∅ (firstDiff e) :=
    fun e => (Finset.mem_filter.mp (Finset.min'_mem (diffSet e) (hne e))).2
  have hfd_pre : ∀ e (k : Fin m), k < firstDiff e → bits {e.val} k = bits ∅ k := by
    intro e k hlt
    by_contra hn
    have hk : k ∈ diffSet e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
    exact not_lt_of_ge (Finset.min'_le (diffSet e) k hk) hlt
  let A0 : Fin m → Finset (Fin n × Fin n) := fun k =>
    ask k.val (if b then (if k.val < r-1 then [] else (List.ofFn (bits ∅)).take (r-1))
      else (List.ofFn (bits ∅)).take k.val)
  have hessential : ∀ e : E, PM (A0 (firstDiff e)) ∧
      ¬ PM (A0 (firstDiff e) \ {e.val}) := by
    intro e
    have hpref : (List.ofFn (bits {e.val})).take (firstDiff e).val =
        (List.ofFn (bits ∅)).take (firstDiff e).val := by
      apply List.ext_getElem
      · simp [List.length_take, List.length_ofFn]
      · intro i hi hi'
        have hil : i < (firstDiff e).val := by
          simp only [List.length_take, List.length_ofFn] at hi
          omega
        simp only [List.getElem_take, List.getElem_ofFn]
        exact hfd_pre e ⟨i, by have := (firstDiff e).isLt; omega⟩ hil
    have hhist :
        (if b then (if (firstDiff e).val < r-1 then []
          else (List.ofFn (bits {e.val})).take (r-1))
          else (List.ofFn (bits {e.val})).take (firstDiff e).val) =
        (if b then (if (firstDiff e).val < r-1 then []
          else (List.ofFn (bits ∅)).take (r-1))
          else (List.ofFn (bits ∅)).take (firstDiff e).val) := by
      cases b with
      | false => exact hpref
      | true =>
        by_cases hh : (firstDiff e).val < r-1
        · simp [hh]
        · simp only [↓reduceIte, hh, ite_eq_right]
          have ht := congrArg (List.take (r-1)) hpref
          simpa [List.take_take, Nat.min_eq_left (by omega : r-1 ≤ (firstDiff e).val)] using ht
    have h1 := hbits {e.val} (firstDiff e)
    have h0 := hbits ∅ (firstDiff e)
    rw [hhist] at h1
    have hn := hfd_ne e
    change bits {e.val} (firstDiff e) =
      decide (PM (A0 (firstDiff e) \ {e.val})) at h1
    change bits ∅ (firstDiff e) =
      decide (PM (A0 (firstDiff e) \ ∅)) at h0
    rw [Finset.sdiff_empty] at h0
    rw [h1,h0] at hn
    have hmono : PM (A0 (firstDiff e) \ {e.val}) → PM (A0 (firstDiff e)) := by
      rintro ⟨p,hp⟩
      exact ⟨p, fun i => (Finset.mem_sdiff.mp (hp i)).1⟩
    by_cases ha : PM (A0 (firstDiff e))
    · refine ⟨ha, ?_⟩
      intro he
      simp [ha, he] at hn
    · have he : ¬ PM (A0 (firstDiff e) \ {e.val}) := fun h => ha (hmono h)
      simp [ha,he] at hn
  let Dk : Fin m → Finset E := fun k => Finset.univ.filter (fun e => firstDiff e = k)
  have hDk_n : ∀ k, (Dk k).card ≤ n := by
    intro k
    by_cases hh : (Dk k).Nonempty
    · obtain ⟨e,he⟩ := hh
      have hek : firstDiff e = k := (Finset.mem_filter.mp he).2
      have ha : PM (A0 k) := by rw [← hek]; exact (hessential e).1
      obtain ⟨p,hp⟩ := ha
      have hmem : ∀ f ∈ Dk k, f.val = (f.val.1,p f.val.1) := by
        intro f hf
        apply essential_mem (A0 k) p hp f.val
        have hfk : firstDiff f = k := (Finset.mem_filter.mp hf).2
        rw [← hfk]
        exact (hessential f).2
      have hi : Set.InjOn (fun e : E => e.val.1) (Dk k : Set E) := by
        intro f hf g hg hfg
        apply Subtype.ext
        rw [hmem f hf, hmem g hg]
        exact congrArg (fun j => (j,p j)) hfg
      calc (Dk k).card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_card_of_injOn (fun e : E => e.val.1) (fun _ _ => Finset.mem_univ _) hi
        _ = n := by simp
    · rw [Finset.not_nonempty_iff_eq_empty.mp hh]
      simp
  have hDk_pow : ∀ k, (Dk k).card ≤ 2 ^ (m-1-k.val) := by
    intro k
    let suf : E → (Fin (m-1-k.val) → Bool) := fun e j =>
      bits {e.val} ⟨k.val+1+j.val, by have := j.isLt; omega⟩
    have hi : Set.InjOn suf (Dk k : Set E) := by
      intro e he f hf hs
      have hek : firstDiff e = k := (Finset.mem_filter.mp he).2
      have hfk : firstDiff f = k := (Finset.mem_filter.mp hf).2
      apply hinj e f
      funext j
      by_cases hj : j.val < k.val
      · rw [hfd_pre e j (by rw [hek]; exact hj), hfd_pre f j (by rw [hfk]; exact hj)]
      · by_cases hjk : j.val = k.val
        · have hjk' : j = k := Fin.ext hjk
          subst j
          have he' : bits {e.val} k ≠ bits ∅ k := by rw [← hek]; exact hfd_ne e
          have hf' : bits {f.val} k ≠ bits ∅ k := by rw [← hfk]; exact hfd_ne f
          exact bool_other531 _ _ _ he' hf'
        · let t : Fin (m-1-k.val) := ⟨j.val-k.val-1, by have := j.isLt; omega⟩
          have ht := congrFun hs t
          have hind : (⟨k.val+1+t.val, by have := t.isLt; omega⟩ : Fin m) = j :=
            Fin.ext (by dsimp [t]; omega)
          simpa [suf,hind] using ht
    calc (Dk k).card ≤ (Finset.univ : Finset (Fin (m-1-k.val) → Bool)).card :=
        Finset.card_le_card_of_injOn suf (fun _ _ => Finset.mem_univ _) hi
      _ = 2 ^ (m-1-k.val) := by simp
  let rev : Fin m ≃ Fin m :=
    { toFun := fun j => ⟨m-1-j.val, by have := j.isLt; omega⟩
      invFun := fun j => ⟨m-1-j.val, by have := j.isLt; omega⟩
      left_inv := fun j => Fin.ext (by dsimp; have := j.isLt; omega)
      right_inv := fun j => Fin.ext (by dsimp; have := j.isLt; omega) }
  have hpart : (Finset.univ : Finset E).card = ∑ k : Fin m, (Dk k).card :=
    Finset.card_eq_sum_card_fiberwise (fun e _ => Finset.mem_univ (firstDiff e))
  have hcard : (Finset.univ : Finset E).card = D.card := by
    simp [E]
  have hsum : (∑ j ∈ Finset.range m, min n (2^j)) =
      ∑ k : Fin m, min n (2^(m-1-k.val)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => min n (2^j)) m]
    exact Fintype.sum_equiv rev _ _ (fun j => by
      have hh : m-1-(rev j).val = j.val := by
        change m-1-(m-1-j.val) = j.val
        have := j.isLt
        omega
      rw [hh])
  rw [← hcard, hpart, hsum]
  exact Finset.sum_le_sum (fun k _ => le_min (hDk_n k) (hDk_pow k))

-- Three unit words ensure two zero-labelled rows per coordinate.
-- The zero word is reserved for the intact board.
private theorem codes531 (n : Nat) (hn : 4 ≤ n) :
    ∃ c : Fin n → Fin (Nat.log2 n + 1) → Bool,
      Function.Injective c ∧
      (∀ i, c i ≠ fun _ => false) ∧
      ∀ t, ∃ i j, i ≠ j ∧ c i t = false ∧ c j t = false := by
  classical
  let k := Nat.log2 n + 1
  have hk : 3 ≤ k := by
    have h := Nat.log_mono_right (b := 2) hn
    norm_num at h
    dsimp [k]
    rw [Nat.log2_eq_log_two]
    omega
  let z : Fin k → Bool := fun _ => false
  let unit : Fin k → (Fin k → Bool) := fun j t => decide (j = t)
  have hu : ∀ j, unit j ≠ z := by
    intro j h
    have := congrFun h j
    simp [unit, z] at this
  let j0 : Fin k := ⟨0, by omega⟩
  let j1 : Fin k := ⟨1, by omega⟩
  let j2 : Fin k := ⟨2, by omega⟩
  let B : Finset (Fin k → Bool) := {unit j0, unit j1, unit j2}
  let C : Finset (Fin k → Bool) := Finset.univ.erase z
  have hBC : B ⊆ C := by
    intro f hf
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl <;> simp [C, hu]
  have hBn : B.card ≤ n := by
    have : B.card ≤ 3 := by
      dsimp [B]
      exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le (unit j1) {unit j2}
        simp only [Finset.card_singleton] at this
        omega)
    omega
  have hnC : n ≤ C.card := by
    have hpow := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rw [← Nat.log2_eq_log_two] at hpow
    have hcard : C.card = 2 ^ k - 1 := by simp [C, z, Fintype.card_fun]
    rw [hcard]
    dsimp [k]
    omega
  obtain ⟨S, hBS, hSC, hSn⟩ := Finset.exists_subsuperset_card_eq hBC hBn hnC
  let e : Fin n ≃ S := (Finset.equivFinOfCardEq hSn).symm
  let c : Fin n → Fin k → Bool := fun i => (e i).val
  have hc : Function.Injective c := by
    intro i j hij
    apply e.injective
    exact Subtype.ext hij
  have hcz : ∀ i, c i ≠ z := by
    intro i
    exact (Finset.mem_erase.mp (hSC (e i).property)).1
  have hunit : ∀ j, unit j ∈ B → ∃ i, c i = unit j := by
    intro j hj
    refine ⟨e.symm ⟨unit j, hBS hj⟩, ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply _)
  obtain ⟨i0, hi0⟩ := hunit j0 (by simp [B])
  obtain ⟨i1, hi1⟩ := hunit j1 (by simp [B])
  obtain ⟨i2, hi2⟩ := hunit j2 (by simp [B])
  have h01 : i0 ≠ i1 := by
    intro h
    have hh := congrFun (show unit j0 = unit j1 by rw [← hi0, ← hi1, h]) j0
    simp [unit, j0, j1] at hh
  have h02 : i0 ≠ i2 := by
    intro h
    have hh := congrFun (show unit j0 = unit j2 by rw [← hi0, ← hi2, h]) j0
    simp [unit, j0, j2] at hh
  have h12 : i1 ≠ i2 := by
    intro h
    have hh := congrFun (show unit j1 = unit j2 by rw [← hi1, ← hi2, h]) j1
    simp [unit, j1, j2] at hh
  refine ⟨c, hc, hcz, ?_⟩
  intro t
  by_cases ht0 : t = j0
  · subst t
    exact ⟨i1, i2, h12, by simp [hi1, unit, j0, j1],
      by simp [hi2, unit, j0, j2]⟩
  by_cases ht1 : t = j1
  · subst t
    exact ⟨i0, i2, h02, by simp [hi0, unit, j0, j1],
      by simp [hi2, unit, j1, j2]⟩
  exact ⟨i0, i1, h01, by simp [hi0, unit, Ne.symm ht0],
    by simp [hi1, unit, Ne.symm ht1]⟩

private noncomputable def graph531 {n : Nat} (p : Equiv.Perm (Fin n)) :
    Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun e => e.2 = p e.1

private theorem graph531_single {n : Nat} (p : Equiv.Perm (Fin n))
    (e : Fin n × Fin n) :
    PM (graph531 p \ {e}) ↔ e.2 ≠ p e.1 := by
  classical
  constructor
  · rintro ⟨q, hq⟩ he
    have h := hq e.1
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at h
    have hqeq : q e.1 = p e.1 := by
      simpa [graph531] using h.1
    apply h.2
    exact Prod.ext rfl (hqeq.trans he.symm)
  · intro he
    refine ⟨p, fun i => Finset.mem_sdiff.mpr ⟨by simp [graph531], ?_⟩⟩
    intro h
    have hh := Finset.mem_singleton.mp h
    have hi := congrArg Prod.fst hh
    have hj := congrArg Prod.snd hh
    exact he (hj.symm.trans (congrArg p hi))

private noncomputable def mask531 {n k : Nat} (p : Equiv.Perm (Fin n))
    (c : Fin n → Fin k → Bool) (t : Fin k) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun e =>
    (c e.1 t = true ∧ e.2 = p e.1) ∨
    (c e.1 t = false ∧ c (p.symm e.2) t = false)

private theorem mask531_edge {n k : Nat} (p : Equiv.Perm (Fin n))
    (c : Fin n → Fin k → Bool) (t : Fin k) (i : Fin n) :
    (i, p i) ∈ mask531 p c t := by
  classical
  cases h : c i t <;> simp [mask531, h]

private theorem mask531_empty {n k : Nat} (p : Equiv.Perm (Fin n))
    (c : Fin n → Fin k → Bool) (t : Fin k) :
    PM (mask531 p c t \ ∅) := by
  classical
  exact ⟨p, fun i => by simpa using mask531_edge p c t i⟩

private theorem mask531_single {n k : Nat} (p : Equiv.Perm (Fin n))
    (c : Fin n → Fin k → Bool)
    (hc : ∀ t, ∃ i j, i ≠ j ∧ c i t = false ∧ c j t = false)
    (t : Fin k) (i : Fin n) :
    PM (mask531 p c t \ {(i, p i)}) ↔ c i t = false := by
  classical
  constructor
  · rintro ⟨q, hq⟩
    cases hi : c i t
    · rfl
    · have h := hq i
      have hm := (Finset.mem_sdiff.mp h).1
      have he : q i = p i := by simpa [mask531, hi] using hm
      have := (Finset.mem_sdiff.mp h).2
      exact False.elim (this (by simp [he]))
  · intro hi
    obtain ⟨u, v, huv, hu, hv⟩ := hc t
    obtain ⟨j, hij, hj⟩ : ∃ j, i ≠ j ∧ c j t = false := by
      by_cases h : i = u
      · exact ⟨v, h ▸ huv, hv⟩
      · exact ⟨u, h, hu⟩
    refine ⟨(Equiv.swap i j).trans p, fun x => ?_⟩
    apply Finset.mem_sdiff.mpr
    constructor
    · by_cases hxi : x = i
      · subst x
        simp [Equiv.trans_apply, Equiv.swap_apply_left, mask531, hi, hj]
      by_cases hxj : x = j
      · subst x
        simp [Equiv.trans_apply, Equiv.swap_apply_right, mask531, hi, hj]
      simpa [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hxi hxj] using
        mask531_edge p c t x
    · intro hx
      have he := Finset.mem_singleton.mp hx
      have hxi : x = i := congrArg Prod.fst he
      subst x
      have hji : p j = p i := by
        simpa [Equiv.trans_apply, Equiv.swap_apply_left] using congrArg Prod.snd he
      exact hij (p.injective hji).symm

private noncomputable def branch531 {r : Nat} (hr : 0 < r)
    (h : List Bool) : Fin r := by
  classical
  exact if H : ∃ a : Fin r, a.val < r - 1 ∧ h[a.val]? = some false
    then H.choose else ⟨r - 1, by omega⟩

private theorem branch531_eq {r : Nat} (hr : 0 < r) (h : List Bool) (a : Fin r)
    (hh : ∀ j : Fin r, j.val < r - 1 →
      h[j.val]? = some (decide (j ≠ a))) : branch531 hr h = a := by
  classical
  unfold branch531
  split_ifs with H
  · obtain ⟨hj, he⟩ := H.choose_spec
    have ht := hh H.choose hj
    rw [he] at ht
    have : H.choose = a := by simpa using ht.symm
    exact this
  · apply Fin.ext
    by_contra hne
    change r - 1 ≠ a.val at hne
    have := a.isLt
    have ha : a.val < r - 1 := by omega
    apply H
    exact ⟨a, ha, by simpa using hh a ha⟩

private def hist531 (r : Nat) (b : Bool) (w : List Bool) (i : Nat) : List Bool :=
  if b then (if i < r - 1 then [] else w.take (r - 1)) else w.take i

private theorem hist531_prefix (r : Nat) (b : Bool) (w : List Bool) (i : Nat)
    (hi : r - 1 ≤ i) :
    (hist531 r b w i).take (r - 1) = w.take (r - 1) := by
  cases b <;> simp [hist531, show ¬i < r - 1 by omega, List.take_take,
    Nat.min_eq_left hi]

private noncomputable def ask531 {n r k : Nat} (hr : 0 < r)
    (p : Fin r → Equiv.Perm (Fin n)) (c : Fin n → Fin k → Bool)
    (i : Nat) (h : List Bool) : Finset (Fin n × Fin n) := by
  classical
  exact if hi : i < r - 1 then graph531 (p ⟨i, by omega⟩)
    else if ht : i - (r - 1) < k then
      mask531 (p (branch531 hr (h.take (r - 1)))) c ⟨i - (r - 1), ht⟩
    else Finset.univ

private def consistent531 {n r m : Nat} (b : Bool)
    (ask : Nat → List Bool → Finset (Fin n × Fin n))
    (w : List Bool) (X : Finset (Fin n × Fin n)) : Prop :=
  w.length = m ∧ ∀ i : Fin m,
    w[i.val]? = some (@decide (PM (ask i.val (hist531 r b w i.val) \ X)) (Classical.propDecidable _))

private theorem recover531_of_separation {n r m : Nat}
    (D : Finset (Fin n × Fin n)) (b : Bool)
    (ask : Nat → List Bool → Finset (Fin n × Fin n))
    (hsep : ∀ w X, X ⊆ D → X.card ≤ 1 → consistent531 (r := r) (m := m) b ask w X →
      ∀ Y, Y ⊆ D → Y.card ≤ 1 → consistent531 (r := r) (m := m) b ask w Y → X = Y) :
    Recover r m D b := by
  classical
  let decode := fun w => if H : ∃ X, X ⊆ D ∧ X.card ≤ 1 ∧
      consistent531 (r := r) (m := m) b ask w X then H.choose else ∅
  refine ⟨ask, decode, ?_⟩
  intro X hXD hX y
  dsimp only
  intro hreply
  have hcons : consistent531 (r := r) (m := m) b ask (List.ofFn y) X := by
    constructor
    · simp
    · intro i
      convert congrArg some (hreply i) using 1 <;>
        simp only [hist531, List.getElem?_ofFn, dif_pos i.isLt] <;> congr
  have H : ∃ X, X ⊆ D ∧ X.card ≤ 1 ∧
      consistent531 (r := r) (m := m) b ask (List.ofFn y) X :=
    ⟨X, hXD, hX, hcons⟩
  dsimp [decode]
  rw [dif_pos H]
  exact hsep _ _ H.choose_spec.1 H.choose_spec.2.1 H.choose_spec.2.2
    X hXD hX hcons

/-- The protocol theorem is separate from regular decomposition. -/
private theorem upper531_protocol {n r k m : Nat} (hr : 0 < r)
    (D : Finset (Fin n × Fin n)) (b : Bool)
    (p : Fin r → Equiv.Perm (Fin n))
    (psupp : ∀ a i, (i, p a i) ∈ D)
    (hp : ∀ e : Fin n × Fin n, e ∈ D ↔ ∃! a : Fin r, p a e.1 = e.2)
    (c : Fin n → Fin k → Bool) (hc : Function.Injective c)
    (hcz : ∀ i, c i ≠ fun _ => false)
    (hc0 : ∀ t, ∃ i j, i ≠ j ∧ c i t = false ∧ c j t = false)
    (hm : r - 1 + k ≤ m) : Recover r m D b := by
  classical
  have hdis : ∀ a d : Fin r, ∀ i, p a i = p d i → a = d := by
    intro a d i had
    exact ((hp _).1 (psupp a i)).unique rfl had.symm
  let ask := ask531 hr p c
  have hclass : ∀ X : Finset (Fin n × Fin n), X ⊆ D → X.card ≤ 1 →
      X = ∅ ∨ ∃ a : Fin r, ∃ i : Fin n, X = {(i, p a i)} := by
    intro X hXD hX
    by_cases he : X = ∅
    · exact Or.inl he
    obtain ⟨e, heX⟩ := Finset.nonempty_iff_ne_empty.mpr he
    obtain ⟨a, ha, _⟩ := (hp e).1 (hXD heX)
    right
    refine ⟨a, e.1, ?_⟩
    have hXe : X = {e} := by
      ext f
      simp only [Finset.mem_singleton]
      constructor
      · intro hf
        exact Finset.card_le_one.mp hX f hf e heX
      · rintro rfl
        exact heX
    rw [hXe]
    congr 1
    exact Prod.ext rfl ha.symm
  have hfirst : ∀ w a i,
      consistent531 (r := r) (m := m) b ask w {(i, p a i)} →
      ∀ j : Fin r, j.val < r - 1 →
        (w.take (r - 1))[j.val]? = some (decide (j ≠ a)) := by
    intro w a i hw j hj
    have hjm : j.val < m := by omega
    have h := hw.2 ⟨j.val, hjm⟩
    have heq : ((i, p a i)).2 ≠ p j ((i, p a i)).1 ↔ j ≠ a := by
      dsimp
      constructor
      · intro h hja
        exact h (hja ▸ rfl)
      · intro h hpa
        exact h (hdis a j i hpa).symm
    rw [List.getElem?_take_of_lt hj]
    simpa [ask, ask531, hj, graph531_single, heq] using h
  have hbranch : ∀ w a i,
      consistent531 (r := r) (m := m) b ask w {(i, p a i)} →
      branch531 hr (w.take (r - 1)) = a := by
    intro w a i hw
    exact branch531_eq hr _ a (hfirst w a i hw)
  have hbit : ∀ w a i,
      consistent531 (r := r) (m := m) b ask w {(i, p a i)} →
      ∀ t : Fin k,
        w[r - 1 + t.val]? = some (decide (c i t = false)) := by
    intro w a i hw t
    have him : r - 1 + t.val < m := by omega
    have h := hw.2 ⟨r - 1 + t.val, him⟩
    have hn : ¬r - 1 + t.val < r - 1 := by omega
    have ht : r - 1 + t.val - (r - 1) = t.val := by omega
    have hpre := hist531_prefix r b w (r - 1 + t.val) (by omega)
    have hbr := hbranch w a i hw
    simpa [ask, ask531, hn, ht, hpre, hbr, mask531_single (p a) c hc0] using h
  have hempty : ∀ w,
      consistent531 (r := r) (m := m) b ask w ∅ →
      ∀ t : Fin k, w[r - 1 + t.val]? = some true := by
    intro w hw t
    have him : r - 1 + t.val < m := by omega
    have h := hw.2 ⟨r - 1 + t.val, him⟩
    have hn : ¬r - 1 + t.val < r - 1 := by omega
    have ht : r - 1 + t.val - (r - 1) = t.val := by omega
    have hmask (q : Equiv.Perm (Fin n)) : PM (mask531 q c t) :=
      ⟨q, mask531_edge q c t⟩
    simpa [ask, ask531, hn, ht, hmask] using h
  have hnonempty : ∀ w a i,
      consistent531 (r := r) (m := m) b ask w {(i, p a i)} →
      ¬consistent531 (r := r) (m := m) b ask w ∅ := by
    intro w a i hw he
    apply hcz i
    funext t
    have h := (hbit w a i hw t).symm.trans (hempty w he t)
    simpa using h
  apply recover531_of_separation D b ask
  intro w X hXD hX hwX Y hYD hY hwY
  rcases hclass X hXD hX with rfl | ⟨a, i, rfl⟩
  · rcases hclass Y hYD hY with rfl | ⟨d, j, rfl⟩
    · rfl
    · exact False.elim (hnonempty w d j hwY hwX)
  · rcases hclass Y hYD hY with rfl | ⟨d, j, rfl⟩
    · exact False.elim (hnonempty w a i hwX hwY)
    · have had : a = d := (hbranch w a i hwX).symm.trans (hbranch w d j hwY)
      have hij : i = j := by
        apply hc
        funext t
        have h := (hbit w a i hwX t).symm.trans (hbit w d j hwY t)
        cases hi : c i t <;> cases hj : c j t <;> simp_all
      simp [had, hij]

theorem upper531 (n r m : Nat) (D : Finset (Fin n × Fin n)) (b : Bool)
    (hn : 4 ≤ n) (hr : 0 < r)
    (hreg : ∀ i : Fin n, (D.filter (fun u => u.1 = i)).card = r ∧
      (D.filter (fun u => u.2 = i)).card = r)
    (hm : r + Nat.log2 n ≤ m) : Recover r m D b := by
  classical
  obtain ⟨p, psupp, hp⟩ := decompose531 (by omega : 0 < n) D hreg
  obtain ⟨c, hc, hcz, hc0⟩ := codes531 n hn
  exact upper531_protocol hr D b p psupp hp c hc hcz hc0 (by omega)

end PEqualNP.Outside.L_pcx_531

open PEqualNP.Outside.L_pcx_531 in
theorem PEqualNP.Outside.L_pcx_531 :
letI : ∀ a : Prop, Decidable a := Classical.propDecidable
∀ (n r m : Nat) (D : Finset (Fin n × Fin n)) (twoBatches : Bool),
  4 ≤ n → 0 < r →
  (∀ i : Fin n, (D.filter (fun u => u.1 = i)).card = r ∧
                (D.filter (fun u => u.2 = i)).card = r) →
  let E := Fin n × Fin n
  let pm := fun A : Finset E => ∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ A
  let recover : Prop :=
    ∃ (ask : Nat → List Bool → Finset E) (decode : List Bool → Finset E),
      ∀ X ⊆ D, X.card ≤ 1 → ∀ y : Fin m → Bool,
        let w := List.ofFn y
        (∀ i : Fin m,
          let history := if twoBatches then
            (if i.val < r-1 then [] else w.take (r-1)) else w.take i.val
          y i = decide (pm (ask i.val history \ X))) → decode w = X
  recover ↔ r + Nat.log2 n ≤ m := by
  classical
  dsimp only
  intro n r m D twoBatches hn hr hreg
  have hreg' : ∀ i : Fin n, (D.filter (fun u => u.1 = i)).card = r ∧
      (D.filter (fun u => u.2 = i)).card = r := by
    intro i
    convert hreg i using 2 <;> congr
  have hresult : Recover r m D twoBatches ↔ r + Nat.log2 n ≤ m := by
    constructor
    · intro hrec
      apply arithmetic531 hn hr
      rw [← boardCard531 D hreg']
      exact lower531_capacity r m D twoBatches hrec
    · exact upper531 n r m D twoBatches hn hr hreg'
  convert hresult using 1 <;> simp only [Recover, PM] <;> congr!
  apply decide_agree531
  congr!
