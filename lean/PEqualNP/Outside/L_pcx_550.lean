import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_550

open Finset

def IsMatching {n : Nat} (M : Finset (Fin n × Fin n)) : Prop :=
  (M.image Prod.fst).card = M.card ∧ (M.image Prod.snd).card = M.card

lemma IsMatching.fst_inj {n : Nat} {M : Finset (Fin n × Fin n)} (hM : IsMatching M)
    {e1 e2 : Fin n × Fin n} (h1 : e1 ∈ M) (h2 : e2 ∈ M) (hf : e1.1 = e2.1) : e1 = e2 := by
  have hinj := (Finset.card_image_iff (s := M) (f := Prod.fst)).mp hM.1
  exact hinj h1 h2 hf

lemma IsMatching.snd_inj {n : Nat} {M : Finset (Fin n × Fin n)} (hM : IsMatching M)
    {e1 e2 : Fin n × Fin n} (h1 : e1 ∈ M) (h2 : e2 ∈ M) (hs : e1.2 = e2.2) : e1 = e2 := by
  have hinj := (Finset.card_image_iff (s := M) (f := Prod.snd)).mp hM.2
  exact hinj h1 h2 hs

lemma IsMatching.card_le {n : Nat} {M : Finset (Fin n × Fin n)} (hM : IsMatching M) :
    M.card ≤ n := by
  calc M.card = (M.image Prod.fst).card := hM.1.symm
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := Fintype.card_fin n

lemma isMatching_of_inj {n : Nat} {M : Finset (Fin n × Fin n)}
    (hf : ∀ e1 ∈ M, ∀ e2 ∈ M, e1.1 = e2.1 → e1 = e2)
    (hs : ∀ e1 ∈ M, ∀ e2 ∈ M, e1.2 = e2.2 → e1 = e2) : IsMatching M :=
  ⟨Finset.card_image_of_injOn (fun _ h1 _ h2 h => hf _ h1 _ h2 h),
   Finset.card_image_of_injOn (fun _ h1 _ h2 h => hs _ h1 _ h2 h)⟩

lemma IsMatching.subset {n : Nat} {M M' : Finset (Fin n × Fin n)}
    (hM : IsMatching M) (hsub : M' ⊆ M) : IsMatching M' :=
  isMatching_of_inj (fun _ h1 _ h2 h => hM.fst_inj (hsub h1) (hsub h2) h)
    (fun _ h1 _ h2 h => hM.snd_inj (hsub h1) (hsub h2) h)

def graphOfPartial {n : Nat} (f : Fin n → Option (Fin n)) : Finset (Fin n × Fin n) :=
  (Finset.univ.filter (fun r => (f r).isSome)).image
    (fun r => (r, (f r).getD r))

lemma mem_graphOfPartial {n : Nat} (f : Fin n → Option (Fin n)) (r c : Fin n) :
    (r, c) ∈ graphOfPartial f ↔ f r = some c := by
  simp only [graphOfPartial, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.mk.injEq]
  constructor
  · rintro ⟨r', hr', rfl, hc⟩
    cases h : f r' with
    | none => simp [h] at hr'
    | some c' => simp [h] at hc; subst hc; rfl
  · intro h
    exact ⟨r, by simp [h], rfl, by simp [h]⟩

lemma graphOfPartial_isMatching {n : Nat} (f : Fin n → Option (Fin n))
    (hinj : ∀ r1 r2 c, f r1 = some c → f r2 = some c → r1 = r2) :
    IsMatching (graphOfPartial f) := by
  apply isMatching_of_inj
  · intro e1 h1 e2 h2 hf
    rcases e1 with ⟨r1, c1⟩; rcases e2 with ⟨r2, c2⟩
    simp only at hf; subst hf
    rw [mem_graphOfPartial] at h1 h2
    rw [h1] at h2; cases h2; rfl
  · intro e1 h1 e2 h2 hs
    rcases e1 with ⟨r1, c1⟩; rcases e2 with ⟨r2, c2⟩
    simp only at hs; subst hs
    rw [mem_graphOfPartial] at h1 h2
    have := hinj r1 r2 c1 h1 h2
    subst this; rfl

lemma graphOfPartial_card {n : Nat} (f : Fin n → Option (Fin n)) :
    (graphOfPartial f).card = (Finset.univ.filter (fun r => (f r).isSome)).card := by
  apply Finset.card_image_of_injOn
  intro r1 _ r2 _ h
  exact (Prod.mk.inj h).1

noncomputable def matchRow {n : Nat} (M : Finset (Fin n × Fin n)) (r : Fin n) : Option (Fin n) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if h : ∃ c : Fin n, (r, c) ∈ M then some (Classical.choose h) else none

lemma matchRow_eq_some_iff {n : Nat} {M : Finset (Fin n × Fin n)} (hM : IsMatching M)
    (r c : Fin n) : matchRow M r = some c ↔ (r, c) ∈ M := by
  classical
  simp only [matchRow]
  split_ifs with h
  · constructor
    · intro heq
      have hc := Option.some.inj heq
      rw [← hc]
      exact Classical.choose_spec h
    · intro hrc
      have hspec := Classical.choose_spec h
      have heq := hM.fst_inj hspec hrc rfl
      exact congrArg some (Prod.mk.inj heq).2
  · constructor
    · intro hc; cases hc
    · intro hrc; exact (h ⟨c, hrc⟩).elim

lemma matchRow_isSome_iff {n : Nat} {M : Finset (Fin n × Fin n)} (hM : IsMatching M) (r : Fin n) :
    (matchRow M r).isSome ↔ r ∈ M.image Prod.fst := by
  constructor
  · intro h
    cases hc : matchRow M r with
    | none => simp [hc] at h
    | some c =>
      have hrc := (matchRow_eq_some_iff hM r c).mp hc
      exact Finset.mem_image.mpr ⟨(r, c), hrc, rfl⟩
  · intro h
    rcases Finset.mem_image.mp h with ⟨⟨r', c⟩, hrc, hr⟩
    simp only at hr; rw [hr] at hrc
    rw [(matchRow_eq_some_iff hM r c).mpr hrc]
    rfl

lemma matchRow_eq_none_iff {n : Nat} {M : Finset (Fin n × Fin n)} (hM : IsMatching M) (r : Fin n) :
    matchRow M r = none ↔ r ∉ M.image Prod.fst := by
  rw [← matchRow_isSome_iff hM]
  cases matchRow M r <;> simp

noncomputable def matchCol {n : Nat} (M : Finset (Fin n × Fin n)) (c : Fin n) : Option (Fin n) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if h : ∃ r : Fin n, (r, c) ∈ M then some (Classical.choose h) else none

lemma matchCol_eq_some_iff {n : Nat} {M : Finset (Fin n × Fin n)} (hM : IsMatching M)
    (c r : Fin n) : matchCol M c = some r ↔ (r, c) ∈ M := by
  classical
  simp only [matchCol]
  split_ifs with h
  · constructor
    · intro heq
      have hr := Option.some.inj heq
      rw [← hr]
      exact Classical.choose_spec h
    · intro hrc
      have hspec := Classical.choose_spec h
      have heq := hM.snd_inj hspec hrc rfl
      exact congrArg some (Prod.mk.inj heq).1
  · constructor
    · intro hr; cases hr
    · intro hrc; exact (h ⟨r, hrc⟩).elim

lemma matchCol_eq_none_iff {n : Nat} {M : Finset (Fin n × Fin n)} (hM : IsMatching M) (c : Fin n) :
    matchCol M c = none ↔ c ∉ M.image Prod.snd := by
  constructor
  · intro h hc
    rcases Finset.mem_image.mp hc with ⟨⟨r, c'⟩, hrc, hceq⟩
    simp only at hceq; rw [hceq] at hrc
    have := (matchCol_eq_some_iff hM c r).mpr hrc
    rw [h] at this; cases this
  · intro h
    cases hr : matchCol M c with
    | none => rfl
    | some r =>
      have hrc := (matchCol_eq_some_iff hM c r).mp hr
      exact (h (Finset.mem_image.mpr ⟨(r, c), hrc, rfl⟩)).elim

lemma perm_of_matching_full {n : Nat} {M : Finset (Fin n × Fin n)}
    (hM : IsMatching M) (hcard : M.card = n) :
    ∃ p : Equiv.Perm (Fin n), ∀ r, (r, p r) ∈ M := by
  have hfst_univ : M.image Prod.fst = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hM.1, hcard, Fintype.card_fin]
  have hall : ∀ r : Fin n, ∃ c : Fin n, (r, c) ∈ M := by
    intro r
    have hr : r ∈ M.image Prod.fst := by rw [hfst_univ]; exact Finset.mem_univ r
    rcases Finset.mem_image.mp hr with ⟨⟨r', c⟩, hrc, hreq⟩
    simp only at hreq; subst hreq; exact ⟨c, hrc⟩
  let f : Fin n → Fin n := fun r => Classical.choose (hall r)
  have hf_mem : ∀ r, (r, f r) ∈ M := fun r => Classical.choose_spec (hall r)
  have hf_inj : Function.Injective f := by
    intro r1 r2 heq
    have := hM.snd_inj (hf_mem r1) (hf_mem r2) heq
    exact (Prod.mk.inj this).1
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), hf_mem⟩

lemma exists_nodup_chain_of_reflTransGen {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {a b : α} (h : Relation.ReflTransGen R a b) :
    ∃ L : List α, L.Nodup ∧ L.head? = some a ∧ L.getLast? = some b ∧
      L.IsChain R := by
  induction h with
  | refl =>
    exact ⟨[a], List.nodup_singleton a, rfl, rfl, List.isChain_singleton a⟩
  | @tail y z _ hyz ih =>
    rcases ih with ⟨L, hnd, hhd, hlt, hch⟩
    by_cases hz : z ∈ L
    ·
      rcases List.append_of_mem hz with ⟨L1, L2, rfl⟩
      refine ⟨L1 ++ [z], ?_, ?_, ?_, ?_⟩
      · have hnd' := hnd
        rw [List.nodup_append] at hnd' ⊢
        rcases hnd' with ⟨h1, h2, hdisj⟩
        refine ⟨h1, List.nodup_singleton z, ?_⟩
        intro x hx1 y hy
        rw [List.mem_singleton] at hy; rw [hy]
        exact hdisj x hx1 z List.mem_cons_self
      · cases L1 with
        | nil => simpa using hhd
        | cons u us => simpa using hhd
      · simp
      ·
        have hsplit : (L1 ++ [z]) ++ L2 = L1 ++ z :: L2 := by simp [List.append_assoc]
        rw [← hsplit] at hch
        exact (List.isChain_append.mp hch).1
    · refine ⟨L ++ [z], ?_, ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        exact ⟨hnd, List.nodup_singleton z, fun x hx y hy => by
          rw [List.mem_singleton] at hy; subst hy
          intro hxz; subst hxz; exact hz hx⟩
      · cases L with
        | nil => simp at hhd
        | cons u us => simpa using hhd
      · simp
      · have hne : L ≠ [] := by intro h; simp [h] at hlt
        have hlast : L.getLast hne = y := by
          rw [List.getLast?_eq_some_getLast hne] at hlt
          exact Option.some.inj hlt
        rw [List.isChain_append]
        refine ⟨hch, List.isChain_singleton z, ?_⟩
        intro x hx w hw
        rw [List.getLast?_eq_some_getLast hne] at hx
        simp only [Option.mem_def, Option.some.injEq] at hx
        have hxy : x = y := by rw [← hlast]; exact hx.symm
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw
        subst hxy; rw [← hw]; exact hyz

lemma map_some_filterMap_id {α : Type*} :
    ∀ (P : List (Option α)), none ∉ P → P = (P.filterMap id).map some
  | [], _ => rfl
  | none :: _, h => (h List.mem_cons_self).elim
  | some r :: xs, h => by
    simp only [List.filterMap_cons, id_eq, List.map_cons]
    exact congrArg (some r :: ·) (map_some_filterMap_id xs (fun hx => h (List.mem_cons_of_mem _ hx)))

def altStep {n : Nat} (M E : Finset (Fin n × Fin n)) (u v : Option (Fin n)) : Prop :=
  match u, v with
  | some r, some r' => ∃ c : Fin n, (r, c) ∈ E ∧ (r', c) ∈ M
  | some r, none => ∃ c : Fin n, (r, c) ∈ E ∧ c ∉ M.image Prod.snd
  | none, _ => False

lemma augment_matching_of_altReach {n : Nat} {M E : Finset (Fin n × Fin n)}
    (hM : IsMatching M) {r0 : Fin n} (hr0 : r0 ∉ M.image Prod.fst)
    (hreach : Relation.ReflTransGen (altStep M E) (some r0) none) :
    ∃ M' : Finset (Fin n × Fin n), M' ⊆ M ∪ E ∧ IsMatching M' ∧ M'.card = M.card + 1 := by
  classical
  rcases exists_nodup_chain_of_reflTransGen hreach with ⟨L, hnd, hhd, hlt, hch⟩

  have hne : L ≠ [] := by intro h; simp [h] at hhd
  have hlast_eq : L.getLast hne = none := by
    rw [List.getLast?_eq_some_getLast hne] at hlt
    exact Option.some.inj hlt
  have hL_split : L = L.dropLast ++ [none] := by
    conv_lhs => rw [← List.dropLast_append_getLast hne, hlast_eq]
  set P := L.dropLast with hP_def
  have hP_ne : P ≠ [] := by
    intro hP0
    rw [hP0, List.nil_append] at hL_split
    rw [hL_split] at hhd
    simp at hhd
  have hnone_not_P : none ∉ P := by
    intro hmem
    have hnd' := hnd
    rw [hL_split, List.nodup_append] at hnd'
    exact hnd'.2.2 none hmem none (List.mem_singleton_self none) rfl
  let rows : List (Fin n) := P.filterMap id
  have hP_eq_map : P = rows.map some := map_some_filterMap_id P hnone_not_P
  have hrows_ne : rows ≠ [] := by
    intro h; rw [h] at hP_eq_map; exact hP_ne hP_eq_map
  have hrows_nd : rows.Nodup := by
    have hP_nd : P.Nodup := by
      rw [hL_split, List.nodup_append] at hnd; exact hnd.1
    rw [hP_eq_map] at hP_nd
    exact List.Nodup.of_map some hP_nd
  have hrows_head : rows[0]'(List.length_pos_of_ne_nil hrows_ne) = r0 := by
    have hhd' : (rows.map some).head? = some (some r0) := by
      rw [← hP_eq_map]
      rw [hL_split, List.head?_append_of_ne_nil _ hP_ne] at hhd
      exact hhd
    rw [List.head?_map, List.head?_eq_getElem?,
      List.getElem?_eq_getElem (List.length_pos_of_ne_nil hrows_ne)] at hhd'
    simpa using hhd'

  have hget_eq : ∀ {i j : Nat} (hi : i < rows.length) (hj : j < rows.length), i = j → rows[i] = rows[j] := by
    intro i j hi hj hij; subst hij; rfl

  have hch' : (rows.map some ++ [none]).IsChain (altStep M E) := by
    rwa [← hP_eq_map, ← hL_split]
  have hstep_mid : ∀ (k : Nat) (hk : k + 1 < rows.length),
      ∃ c : Fin n, (rows[k], c) ∈ E ∧ (rows[k + 1], c) ∈ M := by
    intro k hk
    have hrel := List.isChain_iff_getElem.mp hch' k (by simp; omega)
    have h1 : (rows.map some ++ [none])[k]'(by simp; omega) = some rows[k] := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_map]
    have h2 : (rows.map some ++ [none])[k + 1]'(by simp; omega) = some rows[k + 1] := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_map]
    rw [h1, h2] at hrel
    exact hrel
  have hstep_last : ∃ c : Fin n, (rows[rows.length - 1]'(by have := List.length_pos_of_ne_nil hrows_ne; omega), c) ∈ E ∧
      c ∉ M.image Prod.snd := by
    have hpos := List.length_pos_of_ne_nil hrows_ne
    have hrel := List.isChain_iff_getElem.mp hch' (rows.length - 1) (by simp; omega)
    have h1 : (rows.map some ++ [none])[rows.length - 1]'(by simp) = some rows[rows.length - 1] := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_map]
    have h2 : (rows.map some ++ [none])[rows.length - 1 + 1]'(by simp; omega) = none := by
      have heq : rows.length - 1 + 1 = (rows.map some).length := by rw [List.length_map]; omega
      rw [List.getElem_append_right (by rw [List.length_map]; omega)]
      simp [heq]
    rw [h1, h2] at hrel
    exact hrel

  have hrows_matched : ∀ (k : Nat) (hk : k < rows.length), 0 < k →
      ∃ c : Fin n, (rows[k], c) ∈ M := by
    intro k hk hpos
    rcases hstep_mid (k - 1) (by omega) with ⟨c, _, hcm⟩
    have hreq : rows[k - 1 + 1]'(by omega) = rows[k] := hget_eq (by omega) hk (by omega)
    rw [hreq] at hcm
    exact ⟨c, hcm⟩

  rcases hstep_last with ⟨cLast, hcLast_E, hcLast_unm⟩

  let f : Fin n → Option (Fin n) := fun r =>
    if hr : r ∈ rows then
      let k := rows.idxOf r
      if hk : k + 1 < rows.length then
        matchRow M rows[k + 1]
      else
        some cLast
    else
      matchRow M r
  have hidx_get : ∀ (r : Fin n) (hr : r ∈ rows), rows[rows.idxOf r]'(List.idxOf_lt_length_of_mem hr) = r :=
    fun r hr => List.getElem_idxOf (List.idxOf_lt_length_of_mem hr)

  have hf_mid : ∀ (r : Fin n) (hr : r ∈ rows) (hk : rows.idxOf r + 1 < rows.length),
      ∃ c : Fin n, f r = some c ∧ (r, c) ∈ E ∧ (rows[rows.idxOf r + 1], c) ∈ M := by
    intro r hr hk
    rcases hstep_mid (rows.idxOf r) hk with ⟨c, hE, hMc⟩
    rw [hidx_get r hr] at hE
    refine ⟨c, ?_, hE, hMc⟩
    simp only [f, hr, ↓reduceDIte, hk]
    exact (matchRow_eq_some_iff hM rows[rows.idxOf r + 1] c).mpr hMc
  have hf_last : ∀ (r : Fin n) (hr : r ∈ rows), ¬(rows.idxOf r + 1 < rows.length) →
      f r = some cLast ∧ (r, cLast) ∈ E := by
    intro r hr hnk
    have hlt := List.idxOf_lt_length_of_mem hr
    have hkeq : rows.idxOf r = rows.length - 1 := by omega
    refine ⟨by simp only [f, hr, ↓reduceDIte, hnk], ?_⟩
    have hr_eq : r = rows[rows.length - 1]'(by omega) :=
      (hidx_get r hr).symm.trans (hget_eq hlt (by omega) hkeq)
    rw [hr_eq]; exact hcLast_E

  have hsub : graphOfPartial f ⊆ M ∪ E := by
    intro ⟨r, c⟩ hrc
    rw [mem_graphOfPartial] at hrc
    by_cases hr : r ∈ rows
    · by_cases hk : rows.idxOf r + 1 < rows.length
      · rcases hf_mid r hr hk with ⟨c', hfc', hE, _⟩
        rw [hrc] at hfc'; cases hfc'
        exact Finset.mem_union_right _ hE
      · rcases hf_last r hr hk with ⟨hfc', hE⟩
        rw [hrc] at hfc'; cases hfc'
        exact Finset.mem_union_right _ hE
    · simp only [f, hr, ↓reduceDIte] at hrc
      exact Finset.mem_union_left _ ((matchRow_eq_some_iff hM r c).mp hrc)

  have hinj : ∀ r1 r2 c, f r1 = some c → f r2 = some c → r1 = r2 := by
    intro r1 r2 c h1 h2

    have hchar : ∀ r, f r = some c →
        (c = cLast ∧ r ∈ rows ∧ ¬(rows.idxOf r + 1 < rows.length)) ∨
        (∃ r', (r', c) ∈ M ∧ ((r ∈ rows ∧ ∃ hk : rows.idxOf r + 1 < rows.length, r' = rows[rows.idxOf r + 1]) ∨
                              (r ∉ rows ∧ r' = r))) := by
      intro r hfr
      by_cases hr : r ∈ rows
      · by_cases hk : rows.idxOf r + 1 < rows.length
        · rcases hf_mid r hr hk with ⟨c', hfc', _, hMc'⟩
          rw [hfr] at hfc'; cases hfc'
          exact Or.inr ⟨rows[rows.idxOf r + 1], hMc', Or.inl ⟨hr, hk, rfl⟩⟩
        · rcases hf_last r hr hk with ⟨hfc', _⟩
          rw [hfr] at hfc'; cases hfc'
          exact Or.inl ⟨rfl, hr, hk⟩
      · simp only [f, hr, ↓reduceDIte] at hfr
        exact Or.inr ⟨r, (matchRow_eq_some_iff hM r c).mp hfr, Or.inr ⟨hr, rfl⟩⟩
    rcases hchar r1 h1 with ⟨hceq1, hr1, hnk1⟩ | ⟨r1', hM1, hc1⟩
    · rcases hchar r2 h2 with ⟨_, hr2, hnk2⟩ | ⟨r2', hM2, _⟩
      · have hlt1 := List.idxOf_lt_length_of_mem hr1
        have hlt2 := List.idxOf_lt_length_of_mem hr2
        exact (hidx_get r1 hr1).symm.trans ((hget_eq hlt1 hlt2 (by omega)).trans (hidx_get r2 hr2))
      · rw [hceq1] at hM2
        exact (hcLast_unm (Finset.mem_image.mpr ⟨(r2', cLast), hM2, rfl⟩)).elim
    · rcases hchar r2 h2 with ⟨hceq2, _, _⟩ | ⟨r2', hM2, hc2⟩
      · rw [hceq2] at hM1
        exact (hcLast_unm (Finset.mem_image.mpr ⟨(r1', cLast), hM1, rfl⟩)).elim
      · have hr12' : r1' = r2' := (Prod.mk.inj (hM.snd_inj hM1 hM2 rfl)).1
        subst hr12'
        rcases hc1 with ⟨hr1, hk1, hr1'⟩ | ⟨hnr1, hr1'⟩
        · rcases hc2 with ⟨hr2, hk2, hr2'⟩ | ⟨hnr2, hr2'⟩
          · rw [hr1'] at hr2'
            have hidx_eq : rows.idxOf r1 + 1 = rows.idxOf r2 + 1 :=
              (List.Nodup.getElem_inj_iff hrows_nd).mp hr2'
            exact (hidx_get r1 hr1).symm.trans ((hget_eq (List.idxOf_lt_length_of_mem hr1) (List.idxOf_lt_length_of_mem hr2) (by omega)).trans (hidx_get r2 hr2))
          · subst hr2'
            exact (hnr2 (hr1' ▸ List.getElem_mem hk1)).elim
        · rcases hc2 with ⟨hr2, hk2, hr2'⟩ | ⟨hnr2, hr2'⟩
          · subst hr1'
            exact (hnr1 (hr2' ▸ List.getElem_mem hk2)).elim
          · rw [← hr1', hr2']

  have hdom : Finset.univ.filter (fun r => (f r).isSome) = insert r0 (M.image Prod.fst) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hsome
      by_cases hr : r ∈ rows
      · by_cases h0 : rows.idxOf r = 0
        · left
          exact (hidx_get r hr).symm.trans ((hget_eq (List.idxOf_lt_length_of_mem hr) (List.length_pos_of_ne_nil hrows_ne) h0).trans hrows_head)
        · right
          have hpos : 0 < rows.idxOf r := by omega
          rcases hrows_matched (rows.idxOf r) (List.idxOf_lt_length_of_mem hr) hpos with ⟨c, hMc⟩
          rw [hidx_get r hr] at hMc
          exact Finset.mem_image.mpr ⟨(r, c), hMc, rfl⟩
      · right
        simp only [f, hr, ↓reduceDIte] at hsome
        exact (matchRow_isSome_iff hM r).mp hsome
    · rintro (hr_eq | hmem)
      · rw [hr_eq]
        have hr0_mem : r0 ∈ rows := by
          rw [← hrows_head]; exact List.getElem_mem (List.length_pos_of_ne_nil hrows_ne)
        by_cases hk : rows.idxOf r0 + 1 < rows.length
        · rcases hf_mid r0 hr0_mem hk with ⟨c, hfc, _, _⟩
          simp [hfc]
        · rcases hf_last r0 hr0_mem hk with ⟨hfc, _⟩
          simp [hfc]
      · by_cases hr : r ∈ rows
        · by_cases hk : rows.idxOf r + 1 < rows.length
          · rcases hf_mid r hr hk with ⟨c, hfc, _, _⟩
            simp [hfc]
          · rcases hf_last r hr hk with ⟨hfc, _⟩
            simp [hfc]
        · simp only [f, hr, ↓reduceDIte]
          exact (matchRow_isSome_iff hM r).mpr hmem
  refine ⟨graphOfPartial f, hsub, graphOfPartial_isMatching f hinj, ?_⟩
  rw [graphOfPartial_card, hdom, Finset.card_insert_of_notMem hr0, hM.1]

lemma konig_bipartite {n : Nat} {E M : Finset (Fin n × Fin n)}
    (hME : M ⊆ E) (hM : IsMatching M)
    (hmax : ∀ M' : Finset (Fin n × Fin n), M' ⊆ E → IsMatching M' → M'.card ≤ M.card) :
    ∃ A B : Finset (Fin n), A.card + B.card = M.card ∧
      ∀ e ∈ E, e.1 ∈ A ∨ e.2 ∈ B := by
  classical

  let Zrow : Fin n → Prop := fun r =>
    ∃ r0 : Fin n, r0 ∉ M.image Prod.fst ∧ Relation.ReflTransGen (altStep M E) (some r0) (some r)
  let A : Finset (Fin n) := Finset.univ.filter (fun r => ¬ Zrow r)
  let B : Finset (Fin n) := Finset.univ.filter (fun c => ∃ r : Fin n, Zrow r ∧ (r, c) ∈ E)

  have hB_matched : ∀ c ∈ B, c ∈ M.image Prod.snd := by
    intro c hc
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rcases hc with ⟨r, ⟨r0, hr0, hreach⟩, hrc⟩
    by_contra hnot
    have hreach_none : Relation.ReflTransGen (altStep M E) (some r0) none :=
      hreach.tail ⟨c, hrc, hnot⟩
    rcases augment_matching_of_altReach hM hr0 hreach_none with ⟨M', hsub', hM', hcard'⟩
    have hM'E : M' ⊆ E := hsub'.trans (Finset.union_subset hME (Finset.Subset.refl E))
    have := hmax M' hM'E hM'
    omega

  have hM_part : ∀ e ∈ M, e.1 ∈ A ↔ e.2 ∉ B := by
    intro ⟨r, c⟩ hrc
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
    constructor
    · intro hnotZ r' hr'Z hr'c

      rcases hr'Z with ⟨r0, hr0, hreach⟩
      exact hnotZ ⟨r0, hr0, hreach.tail ⟨c, hr'c, hrc⟩⟩
    · intro hnoZ hZ

      rcases hZ with ⟨r0, hr0, hreach⟩
      cases hreach with
      | refl =>
        exact hr0 (Finset.mem_image.mpr ⟨(r, c), hrc, rfl⟩)
      | @tail y _ hreach' hyr =>
        cases y with
        | none => exact hyr.elim
        | some r' =>
          rcases hyr with ⟨c', hr'c', hrc'⟩
          have hc_eq : c' = c := (Prod.mk.inj (hM.fst_inj hrc' hrc rfl)).2
          subst hc_eq
          exact hnoZ r' ⟨r0, hr0, hreach'⟩ hr'c'

  have hA_sub : A ⊆ M.image Prod.fst := by
    intro r hr
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    by_contra hnot
    exact hr ⟨r, hnot, Relation.ReflTransGen.refl⟩

  have hcard : A.card + B.card = M.card := by
    let MA := M.filter (fun e => e.1 ∈ A)
    let MB := M.filter (fun e => e.2 ∈ B)
    have hMA_eq : MA.image Prod.fst = A := by
      ext r
      simp only [MA, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨e, ⟨_, heA⟩, rfl⟩; exact heA
      · intro hrA
        rcases Finset.mem_image.mp (hA_sub hrA) with ⟨e, heM, rfl⟩
        exact ⟨e, ⟨heM, hrA⟩, rfl⟩
    have hMB_eq : MB.image Prod.snd = B := by
      ext c
      simp only [MB, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨e, ⟨_, heB⟩, rfl⟩; exact heB
      · intro hcB
        rcases Finset.mem_image.mp (hB_matched c hcB) with ⟨e, heM, rfl⟩
        exact ⟨e, ⟨heM, hcB⟩, rfl⟩
    have hMA_card : A.card = MA.card := by
      rw [← hMA_eq, (hM.subset (Finset.filter_subset _ M)).1]
    have hMB_card : B.card = MB.card := by
      rw [← hMB_eq, (hM.subset (Finset.filter_subset _ M)).2]
    have hdisj : Disjoint MA MB := by
      rw [Finset.disjoint_left]
      intro e heA heB
      simp only [MA, MB, Finset.mem_filter] at heA heB
      exact ((hM_part e heA.1).mp heA.2) heB.2
    have hunion : MA ∪ MB = M := by
      ext e
      simp only [MA, MB, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro heM
        by_cases hA : e.1 ∈ A
        · exact Or.inl ⟨heM, hA⟩
        · right; refine ⟨heM, ?_⟩
          by_contra hnotB
          exact hA ((hM_part e heM).mpr hnotB)
    rw [hMA_card, hMB_card, ← Finset.card_union_of_disjoint hdisj, hunion]
  refine ⟨A, B, hcard, ?_⟩
  intro ⟨r, c⟩ hrc
  by_cases hA : r ∈ A
  · exact Or.inl hA
  · right
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hA
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨r, hA, hrc⟩

lemma exists_max_matching {n : Nat} (E : Finset (Fin n × Fin n)) :
    ∃ M : Finset (Fin n × Fin n), M ⊆ E ∧ IsMatching M ∧
      ∀ M' : Finset (Fin n × Fin n), M' ⊆ E → IsMatching M' → M'.card ≤ M.card := by
  classical
  let S := E.powerset.filter IsMatching
  have hSne : S.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp [IsMatching]⟩⟩
  rcases Finset.exists_max_image S Finset.card hSne with ⟨M, hMS, hmax⟩
  simp only [S, Finset.mem_filter, Finset.mem_powerset] at hMS
  exact ⟨M, hMS.1, hMS.2, fun M' hsub hM' =>
    hmax M' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hM'⟩)⟩

end PEqualNP.Outside.L_pcx_550

namespace PEqualNP.Outside.L_pcx_550

open Finset

lemma iterate_escape_domain {α : Type*} [DecidableEq α]
    (D : Finset α) (step : α → α)
    (hinj : ∀ x ∈ D, ∀ y ∈ D, step x = step y → x = y)
    (start : α) (hstart_not_img : ∀ x ∈ D, step x ≠ start) :
    ∃ k ≤ D.card, (step^[k] start) ∉ D ∧ ∀ t < k, (step^[t] start) ∈ D := by

  have hnot_all : ¬ (∀ k ≤ D.card, step^[k] start ∈ D) := by
    intro hall
    let seq : Fin (D.card + 1) → α := fun k => step^[k.val] start
    have hmem : ∀ k : Fin (D.card + 1), seq k ∈ D := fun k => hall k.val (Nat.le_of_lt_succ k.isLt)
    have hseq_inj : Function.Injective seq := by
      intro i j hij

      suffices hle : ∀ a b : Nat, a ≤ b → b ≤ D.card → step^[a] start = step^[b] start → a = b by
        rcases le_total i.val j.val with h1 | h2
        · exact Fin.ext (hle i.val j.val h1 (Nat.le_of_lt_succ j.isLt) hij)
        · exact Fin.ext (hle j.val i.val h2 (Nat.le_of_lt_succ i.isLt) hij.symm).symm
      intro a
      induction a with
      | zero =>
        intro b _ hb heq
        cases b with
        | zero => rfl
        | succ b' =>
          simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply'] at heq
          exact (hstart_not_img (step^[b'] start) (hall b' (by omega)) heq.symm).elim
      | succ a' ih =>
        intro b hab hb heq
        cases b with
        | zero => omega
        | succ b' =>
          simp only [Function.iterate_succ_apply'] at heq
          have ha'b' := hinj (step^[a'] start) (hall a' (by omega)) (step^[b'] start) (hall b' (by omega)) heq
          exact congrArg Nat.succ (ih b' (by omega) (by omega) ha'b')
    have hcard_le : (Finset.univ.image seq).card ≤ D.card :=
      Finset.card_le_card (fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        exact hmem k)
    rw [Finset.card_image_of_injective _ hseq_inj, Finset.card_univ, Fintype.card_fin] at hcard_le
    omega
  push_neg at hnot_all

  classical
  let k := Nat.find hnot_all
  have hk_spec := Nat.find_spec hnot_all
  refine ⟨k, hk_spec.1, hk_spec.2, fun t ht => ?_⟩
  have hlt := Nat.find_min hnot_all ht
  push_neg at hlt
  exact hlt (le_trans (le_of_lt ht) hk_spec.1)

def GoodPair {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (V : Finset β) (R : α → β → Prop) (x y : α) : Prop :=
  x ∈ U ∧ y ∈ U ∧ x ≠ y ∧
    ∃ f : α → β, (∀ u ∈ (U.erase x).erase y, f u ∈ V ∧ R u (f u)) ∧
      Set.InjOn f ((U.erase x).erase y : Set α) ∧
      ((U.erase x).erase y).image f = V

lemma goodPair_symm {α β : Type*} [DecidableEq α] [DecidableEq β]
    {U : Finset α} {V : Finset β} {R : α → β → Prop} {x y : α}
    (h : GoodPair U V R x y) : GoodPair U V R y x := by
  rcases h with ⟨hx, hy, hne, f, hf1, hf2, hf3⟩
  have heq : (U.erase y).erase x = (U.erase x).erase y := Finset.erase_right_comm
  rw [← heq] at hf1 hf2 hf3
  exact ⟨hy, hx, hne.symm, f, hf1, hf2, hf3⟩

lemma goodPair_exchange {α β : Type*} [DecidableEq α] [DecidableEq β]
    {U : Finset α} {V : Finset β} {R : α → β → Prop}
    {a b c d : α}
    (hac : GoodPair U V R a c) (hbd : GoodPair U V R b d) :
    GoodPair U V R b c ∨ GoodPair U V R a b := by
  classical
  by_cases hba : b = a
  · subst hba; exact Or.inl hac
  by_cases hbc : b = c
  · subst hbc; exact Or.inr hac
  rcases hac with ⟨haU, hcU, hne_ac, fac, hfac_mem, hfac_inj, hfac_img⟩
  rcases hbd with ⟨hbU, hdU, hne_bd, fbd, hfbd_mem, hfbd_inj, hfbd_img⟩
  let Dac := (U.erase a).erase c
  let Dbd := (U.erase b).erase d

  have hinv_ex : ∀ v ∈ V, ∃ u ∈ Dbd, fbd u = v := by
    intro v hv
    rw [← hfbd_img] at hv
    exact Finset.mem_image.mp hv
  let g : β → α := fun v => if hv : v ∈ V then Classical.choose (hinv_ex v hv) else b
  have hg_mem : ∀ v ∈ V, g v ∈ Dbd ∧ fbd (g v) = v := by
    intro v hv
    simp only [g, hv, ↓reduceDIte]
    exact Classical.choose_spec (hinv_ex v hv)
  have hg_inj : ∀ v1 ∈ V, ∀ v2 ∈ V, g v1 = g v2 → v1 = v2 := by
    intro v1 hv1 v2 hv2 heq
    have h1 := (hg_mem v1 hv1).2
    have h2 := (hg_mem v2 hv2).2
    rw [← h1, ← h2, heq]

  let step : α → α := fun u => g (fac u)
  have hstep_inj : ∀ x ∈ Dac, ∀ y ∈ Dac, step x = step y → x = y := by
    intro x hx y hy heq
    have hfx := (hfac_mem x hx).1
    have hfy := (hfac_mem y hy).1
    have hfxy : fac x = fac y := hg_inj (fac x) hfx (fac y) hfy heq
    exact hfac_inj hx hy hfxy
  have hb_not_img : ∀ x ∈ Dac, step x ≠ b := by
    intro x hx hxb
    have hmem := (hg_mem (fac x) (hfac_mem x hx).1).1
    dsimp only [step] at hxb
    rw [hxb] at hmem
    simp [Dbd] at hmem
  have hb_Dac : b ∈ Dac := by simp [Dac, hbU, hba, hbc]

  rcases iterate_escape_domain Dac step hstep_inj b hb_not_img with ⟨k, _, hk_out, hk_in⟩
  have hk_pos : 0 < k := by
    cases k with
    | zero => simp at hk_out; exact (hk_out hb_Dac).elim
    | succ _ => exact Nat.succ_pos _

  let z := step^[k] b
  have hz_Dbd : z ∈ Dbd := by
    have hprev : step^[k - 1] b ∈ Dac := hk_in (k - 1) (by omega)
    have hzeq : z = step (step^[k - 1] b) := by
      conv_lhs =>
        dsimp only [z]
        rw [show k = (k - 1) + 1 by omega, Function.iterate_succ_apply']
    rw [hzeq]
    exact (hg_mem _ (hfac_mem _ hprev).1).1
  have hz_U : z ∈ U := by
    have : Dbd ⊆ U := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    exact this hz_Dbd

  have hz_ac : z = a ∨ z = c := by
    by_contra hneither
    push Not at hneither
    exact hk_out (by show z ∈ Dac; simp [Dac, hz_U, hneither.1, hneither.2])

  let ChainSucc : Finset α := (Finset.range k).image (fun t => step^[t + 1] b)

  have hfbd_step : ∀ t < k, fbd (step^[t + 1] b) = fac (step^[t] b) := by
    intro t ht
    rw [Function.iterate_succ_apply']
    exact (hg_mem (fac (step^[t] b)) (hfac_mem _ (hk_in t ht)).1).2

  let h : α → β := fun u => if u ∈ ChainSucc then fbd u else fac u

  have hCS_sub_Dbd : ChainSucc ⊆ Dbd := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
    rw [Finset.mem_range] at ht
    rw [Function.iterate_succ_apply']
    exact (hg_mem _ (hfac_mem _ (hk_in t ht)).1).1
  have hz_CS : z ∈ ChainSucc := by
    refine Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩
    show step^[k - 1 + 1] b = step^[k] b
    congr 1; omega
  have hb_not_CS : b ∉ ChainSucc := fun hb => by
    have := hCS_sub_Dbd hb; simp [Dbd] at this

  let Dnew : Finset α := (insert z Dac).erase b

  have hh_mem : ∀ u ∈ Dnew, h u ∈ V ∧ R u (h u) := by
    intro u hu
    simp only [Dnew, Finset.mem_erase, Finset.mem_insert] at hu
    by_cases hcs : u ∈ ChainSucc
    · simp only [h, hcs, ↓reduceIte]
      exact hfbd_mem u (hCS_sub_Dbd hcs)
    · simp only [h, hcs, ↓reduceIte]
      rcases hu.2 with rfl | huDac
      · exact (hcs hz_CS).elim
      · exact hfac_mem u huDac

  have hDnew_card : Dnew.card = V.card := by
    have h1 : Dac.card = V.card := by
      rw [← hfac_img, Finset.card_image_of_injOn hfac_inj]
    have h2 : (insert z Dac).card = Dac.card + 1 := Finset.card_insert_of_notMem hk_out
    have h3 : b ∈ insert z Dac := Finset.mem_insert_of_mem hb_Dac
    rw [Finset.card_erase_of_mem h3, h2, h1]; omega

  have hh_surj : V ⊆ Dnew.image h := by
    intro v hv
    rw [← hfac_img] at hv
    rcases Finset.mem_image.mp hv with ⟨u, huDac, rfl⟩
    by_cases hu_cp : ∃ t < k, u = step^[t] b
    · rcases hu_cp with ⟨t, ht, rfl⟩
      let w := step^[t + 1] b
      have hw_CS : w ∈ ChainSucc := Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩
      have hw_ne_b : w ≠ b := fun hwb => hb_not_CS (hwb ▸ hw_CS)
      have hw_Dnew : w ∈ Dnew := by
        simp only [Dnew, Finset.mem_erase, Finset.mem_insert]
        refine ⟨hw_ne_b, ?_⟩
        by_cases htk : t + 1 = k
        · left; show step^[t + 1] b = step^[k] b; rw [htk]
        · right; exact hk_in (t + 1) (by omega)
      refine Finset.mem_image.mpr ⟨w, hw_Dnew, ?_⟩
      simp only [h, hw_CS, ↓reduceIte]
      exact hfbd_step t ht
    ·

      have hu_ne_b : u ≠ b := fun hub => hu_cp ⟨0, hk_pos, hub⟩
      have hu_not_CS : u ∉ ChainSucc := by
        intro hucs
        rcases Finset.mem_image.mp hucs with ⟨t, ht, htu⟩
        rw [Finset.mem_range] at ht
        by_cases htk : t + 1 = k
        · have : u = step^[k] b := by rw [← htu, htk]
          exact hk_out (this ▸ huDac)
        · exact hu_cp ⟨t + 1, by omega, htu.symm⟩
      have hu_Dnew : u ∈ Dnew := by
        simp only [Dnew, Finset.mem_erase, Finset.mem_insert]
        exact ⟨hu_ne_b, Or.inr huDac⟩
      refine Finset.mem_image.mpr ⟨u, hu_Dnew, ?_⟩
      simp only [h, hu_not_CS, ↓reduceIte]
  have hh_img : Dnew.image h = V :=
    Finset.Subset.antisymm (fun v hv => by
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩; exact (hh_mem u hu).1) hh_surj
  have hh_inj : Set.InjOn h (Dnew : Set α) := by
    rw [← Finset.card_image_iff, hh_img, hDnew_card]
  rcases hz_ac with hza | hzc
  · left
    have hDeq : Dnew = (U.erase b).erase c := by
      ext u
      simp only [Dnew, Dac, hza, Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hub, rfl | ⟨huc, _, huU⟩⟩
        · exact ⟨hne_ac, hub, haU⟩
        · exact ⟨huc, hub, huU⟩
      · rintro ⟨huc, hub, huU⟩
        refine ⟨hub, ?_⟩
        by_cases hua : u = a
        · exact Or.inl hua
        · exact Or.inr ⟨huc, hua, huU⟩
    rw [hDeq] at hh_mem hh_inj hh_img
    exact ⟨hbU, hcU, hbc, h, hh_mem, hh_inj, hh_img⟩
  · right
    have hDeq : Dnew = (U.erase a).erase b := by
      ext u
      simp only [Dnew, Dac, hzc, Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hub, rfl | ⟨_, hua, huU⟩⟩
        · exact ⟨hub, hne_ac.symm, hcU⟩
        · exact ⟨hub, hua, huU⟩
      · rintro ⟨hub, hua, huU⟩
        refine ⟨hub, ?_⟩
        by_cases huc : u = c
        · exact Or.inl huc
        · exact Or.inr ⟨huc, hua, huU⟩
    rw [hDeq] at hh_mem hh_inj hh_img
    exact ⟨haU, hbU, Ne.symm hba, h, hh_mem, hh_inj, hh_img⟩

lemma exists_deficit1_matching
    {m n : Nat} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (hm : 6 < m)
    (hdeg : ∀ i : Fin m, 2 ≤ (Finset.univ.filter (fun j => G.Adj i j)).card)
    (htri : ∀ i j k : Fin m, G.Adj i j → G.Adj j k → ¬ G.Adj k i)
    (hc4 : ∀ i j : Fin m, i ≠ j → (Finset.univ.filter (fun k => G.Adj i k ∧ G.Adj j k)).card ≤ 1)
    (pos : Fin m → Fin n × Fin n) (F : Finset (Fin n × Fin n))
    (hiff : ∀ X : Finset (Fin m), X.card ≤ 2 →
      ((∃ p : Equiv.Perm (Fin n), ∀ r, (r, p r) ∈ F ∪ X.image pos) ↔
       ∃ i ∈ X, ∃ j ∈ X, G.Adj i j)) :
    ∃ M : Finset (Fin n × Fin n), M ⊆ F ∧ IsMatching M ∧ M.card + 1 = n := by
  classical

  have h0_deg := hdeg ⟨0, by omega⟩
  have h0_ne : (Finset.univ.filter (fun j => G.Adj ⟨0, by omega⟩ j)).Nonempty :=
    Finset.card_pos.mp (by omega)
  rcases h0_ne with ⟨j0, hj0⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj0

  have hF_no_pm : ¬ ∃ p : Equiv.Perm (Fin n), ∀ r, (r, p r) ∈ F := by
    have h0 := (hiff ∅ (by simp)).mp
    intro ⟨p, hp⟩
    rcases h0 ⟨p, fun r => by simpa using hp r⟩ with ⟨i, hi, _⟩
    exact Finset.notMem_empty i hi

  rcases exists_max_matching F with ⟨M, hMF, hM, hMmax⟩

  have hM_lt : M.card < n := by
    have hle := hM.card_le
    by_contra hge
    have heq : M.card = n := by omega
    rcases perm_of_matching_full hM heq with ⟨p, hp⟩
    exact hF_no_pm ⟨p, fun r => hMF (hp r)⟩

  have hM_ge : n ≤ M.card + 2 := by
    have hX : ({⟨0, by omega⟩, j0} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
    have hpm := (hiff {⟨0, by omega⟩, j0} hX).mpr
      ⟨⟨0, by omega⟩, Finset.mem_insert_self _ _, j0, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hj0⟩
    rcases hpm with ⟨p, hp⟩
    let Mp : Finset (Fin n × Fin n) := Finset.univ.image (fun r => (r, p r))
    let M0 : Finset (Fin n × Fin n) := Mp.filter (fun e => e ∈ F)
    have hMp_match : IsMatching Mp := by
      apply isMatching_of_inj
      · intro e1 h1 e2 h2 hf
        rcases Finset.mem_image.mp h1 with ⟨r1, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨r2, _, rfl⟩
        simp only at hf; subst hf; rfl
      · intro e1 h1 e2 h2 hs
        rcases Finset.mem_image.mp h1 with ⟨r1, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨r2, _, rfl⟩
        simp only at hs
        have := p.injective hs; subst this; rfl
    have hMp_card : Mp.card = n := by
      rw [Finset.card_image_of_injective _ (fun r1 r2 h => (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    have hM0_sub : M0 ⊆ F := fun e he => (Finset.mem_filter.mp he).2
    have hM0_match : IsMatching M0 := hMp_match.subset (Finset.filter_subset _ _)
    have hM0_le : M0.card ≤ M.card := hMmax M0 hM0_sub hM0_match

    have hdiff_sub : Mp \ M0 ⊆ ({⟨0, by omega⟩, j0} : Finset (Fin m)).image pos := by
      intro e he
      rw [Finset.mem_sdiff] at he
      rcases Finset.mem_image.mp he.1 with ⟨r, _, rfl⟩
      have hnotF : (r, p r) ∉ F := fun hF => he.2 (Finset.mem_filter.mpr ⟨he.1, hF⟩)
      rcases Finset.mem_union.mp (hp r) with hF | hXimg
      · exact (hnotF hF).elim
      · exact hXimg
    have hdiff_card : (Mp \ M0).card ≤ 2 :=
      (Finset.card_le_card hdiff_sub).trans (Finset.card_image_le.trans hX)
    have hsub_Mp : M0 ⊆ Mp := Finset.filter_subset _ _
    have hsplit := Finset.card_sdiff_add_card_eq_card hsub_Mp
    omega

  by_cases hdef1 : M.card + 1 = n
  · exact ⟨M, hMF, hM, hdef1⟩
  exfalso
  have hdef2 : M.card + 2 = n := by omega

  rcases konig_bipartite hMF hM hMmax with ⟨A, B, hAB_card, hAB_cov⟩
  let Ac : Finset (Fin n) := Finset.univ \ A
  let Bc : Finset (Fin n) := Finset.univ \ B

  let Rrow : Fin n → Fin n → Prop := fun r c => (r, c) ∈ F
  let Rcol : Fin n → Fin n → Prop := fun c r => (r, c) ∈ F

  have hadj_iff : ∀ i j : Fin m,
      G.Adj i j ↔
        GoodPair Ac B Rrow (pos i).1 (pos j).1 ∧ GoodPair Bc A Rcol (pos i).2 (pos j).2 := by
    intro i j
    constructor
    · intro hij
      have hne_ij : i ≠ j := G.ne_of_adj hij
      have hpm := (hiff {i, j} Finset.card_le_two).mpr
        ⟨i, Finset.mem_insert_self _ _, j, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hij⟩
      rcases hpm with ⟨p, hp⟩

      let Bad : Finset (Fin n) := Finset.univ.filter (fun r => r ∉ A ∧ p r ∉ B)

      have hBad_img : Bad.image (fun r => (r, p r)) ⊆ {pos i, pos j} := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨r, hr, rfl⟩
        simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        have hnotF : (r, p r) ∉ F := fun hF => by
          rcases hAB_cov (r, p r) hF with hA | hB
          · exact hr.1 hA
          · exact hr.2 hB
        rcases Finset.mem_union.mp (hp r) with hF | hX
        · exact (hnotF hF).elim
        · simpa using hX
      have hBad_le : Bad.card ≤ 2 := by
        calc Bad.card = (Bad.image (fun r => (r, p r))).card :=
              (Finset.card_image_of_injective _ (fun r1 r2 h => (Prod.mk.inj h).1)).symm
          _ ≤ ({pos i, pos j} : Finset _).card := Finset.card_le_card hBad_img
          _ ≤ 2 := Finset.card_le_two

      let Bp : Finset (Fin n) := Finset.univ.filter (fun r => p r ∈ B)
      have hBp_card : Bp.card = B.card := by
        have himg : Bp.image p = B := by
          ext c
          simp only [Bp, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨r, hr, rfl⟩; exact hr
          · intro hc; exact ⟨p.symm c, by simpa using hc, p.apply_symm_apply c⟩
        rw [← himg, Finset.card_image_of_injective _ p.injective]
      have huniv_sub : (Finset.univ : Finset (Fin n)) ⊆ Bad ∪ (A ∪ Bp) := by
        intro r _
        by_cases hA : r ∈ A
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ hA)
        · by_cases hB : p r ∈ B
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩))
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, hB⟩)
      have hcard_ge : n ≤ Bad.card + (A ∪ Bp).card := by
        calc n = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
          _ ≤ (Bad ∪ (A ∪ Bp)).card := Finset.card_le_card huniv_sub
          _ ≤ Bad.card + (A ∪ Bp).card := Finset.card_union_le _ _
      have hABp_le : (A ∪ Bp).card ≤ A.card + Bp.card := Finset.card_union_le _ _
      have hBad_eq : Bad.card = 2 := by omega
      have hABp_eq : (A ∪ Bp).card = A.card + Bp.card := by omega

      have hA_Bp_disj : Disjoint A Bp := by
        rw [Finset.disjoint_iff_inter_eq_empty]
        have h := Finset.card_union_add_card_inter A Bp
        have h0 : (A ∩ Bp).card = 0 := by omega
        exact Finset.card_eq_zero.mp h0

      have hBad_img_card : (Bad.image (fun r => (r, p r))).card = 2 := by
        rw [Finset.card_image_of_injective _ (fun r1 r2 h => (Prod.mk.inj h).1), hBad_eq]
      have hBad_img_eq : Bad.image (fun r => (r, p r)) = {pos i, pos j} := by
        apply Finset.eq_of_subset_of_card_le hBad_img
        rw [hBad_img_card]; exact Finset.card_le_two
      have hpi_mem : pos i ∈ Bad.image (fun r => (r, p r)) := by
        rw [hBad_img_eq]; exact Finset.mem_insert_self _ _
      have hpj_mem : pos j ∈ Bad.image (fun r => (r, p r)) := by
        rw [hBad_img_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_image.mp hpi_mem with ⟨ri, hriBad, hri_eq⟩
      rcases Finset.mem_image.mp hpj_mem with ⟨rj, hrjBad, hrj_eq⟩
      have hri1 : ri = (pos i).1 := congrArg Prod.fst hri_eq
      have hri2 : p ri = (pos i).2 := congrArg Prod.snd hri_eq
      have hrj1 : rj = (pos j).1 := congrArg Prod.fst hrj_eq
      have hrj2 : p rj = (pos j).2 := congrArg Prod.snd hrj_eq
      subst hri1; subst hrj1

      have hne_r : (pos i).1 ≠ (pos j).1 := by
        intro heq
        have hpos_eq : pos i = pos j := Prod.ext heq (by rw [← hri2, ← hrj2, heq])
        rw [hpos_eq, Finset.pair_eq_singleton] at hBad_img_eq
        rw [hBad_img_eq] at hBad_img_card
        simp at hBad_img_card
      have hne_c : (pos i).2 ≠ (pos j).2 := by
        intro heq
        rw [← hri2, ← hrj2] at heq
        exact hne_r (p.injective heq)
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hriBad hrjBad
      have hBad_eq_pair : Bad = {(pos i).1, (pos j).1} := by
        apply Finset.eq_of_subset_of_card_le
        · intro r hr
          have hmem : (r, p r) ∈ ({pos i, pos j} : Finset _) := by
            rw [← hBad_img_eq]; exact Finset.mem_image.mpr ⟨r, hr, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          rcases hmem with h1 | h2
          · exact Or.inl (congrArg Prod.fst h1)
          · exact Or.inr (congrArg Prod.fst h2)
        · rw [hBad_eq, Finset.card_pair hne_r]

      have hDrow_eq : (Ac.erase (pos i).1).erase (pos j).1 = Bp := by
        ext r
        simp only [Ac, Bp, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_filter]
        constructor
        · rintro ⟨hrj, hri, hrA⟩
          by_contra hnotB
          have hrBad : r ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrA, hnotB⟩
          rw [hBad_eq_pair] at hrBad
          simp [hri, hrj] at hrBad
        · intro hpB
          have hrA : r ∉ A := fun hA => Finset.disjoint_left.mp hA_Bp_disj hA
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpB⟩)
          have hri : r ≠ (pos i).1 := fun h => by subst h; exact hriBad.2 hpB
          have hrj : r ≠ (pos j).1 := fun h => by subst h; exact hrjBad.2 hpB
          exact ⟨hrj, hri, hrA⟩

      have hp_F_of_not_Bad : ∀ r, r ∉ Bad → (r, p r) ∈ F := by
        intro r hr
        rcases Finset.mem_union.mp (hp r) with hF | hX
        · exact hF
        · simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hX
          rcases hX with ⟨k, hki | hkj, hk⟩
          · rw [hki] at hk
            have : r = (pos i).1 := (Prod.mk.inj hk).1.symm
            exact (hr (by rw [hBad_eq_pair, this]; exact Finset.mem_insert_self _ _)).elim
          · rw [hkj] at hk
            have : r = (pos j).1 := (Prod.mk.inj hk).1.symm
            exact (hr (by rw [hBad_eq_pair, this]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).elim

      have hGrow : GoodPair Ac B Rrow (pos i).1 (pos j).1 := by
        refine ⟨by simp [Ac, hriBad.1], by simp [Ac, hrjBad.1], hne_r, p, ?_, ?_, ?_⟩
        · intro r hr
          rw [hDrow_eq] at hr
          have hrnotBad : r ∉ Bad := fun hB => (Finset.mem_filter.mp hB).2.2 (Finset.mem_filter.mp hr).2
          exact ⟨(Finset.mem_filter.mp hr).2, hp_F_of_not_Bad r hrnotBad⟩
        · intro r1 _ r2 _ h; exact p.injective h
        · rw [hDrow_eq]
          ext c
          simp only [Bp, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨r, hr, rfl⟩; exact hr
          · intro hc; exact ⟨p.symm c, by simpa using hc, p.apply_symm_apply c⟩

      have hDcol_eq : (Bc.erase (pos i).2).erase (pos j).2 = A.image p := by
        ext c
        simp only [Bc, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_image]
        constructor
        · rintro ⟨hcj, hci, hcB⟩
          refine ⟨p.symm c, ?_, p.apply_symm_apply c⟩
          by_contra hnotA
          have hBad : p.symm c ∈ Bad :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotA, by simpa using hcB⟩
          rw [hBad_eq_pair] at hBad
          simp only [Finset.mem_insert, Finset.mem_singleton] at hBad
          rcases hBad with h1 | h2
          · exact hci (by rw [← hri2, ← h1, p.apply_symm_apply])
          · exact hcj (by rw [← hrj2, ← h2, p.apply_symm_apply])
        · rintro ⟨r, hrA, rfl⟩
          have hcB : p r ∉ B := fun hB =>
            Finset.disjoint_left.mp hA_Bp_disj hrA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩)
          have hci : p r ≠ (pos i).2 := fun h => by
            rw [← hri2] at h; have := p.injective h; subst this; exact hriBad.1 hrA
          have hcj : p r ≠ (pos j).2 := fun h => by
            rw [← hrj2] at h; have := p.injective h; subst this; exact hrjBad.1 hrA
          exact ⟨hcj, hci, hcB⟩
      have hGcol : GoodPair Bc A Rcol (pos i).2 (pos j).2 := by
        refine ⟨by simp [Bc, hri2 ▸ hriBad.2], by simp [Bc, hrj2 ▸ hrjBad.2], hne_c, p.symm, ?_, ?_, ?_⟩
        · intro c hc
          rw [hDcol_eq] at hc
          rcases Finset.mem_image.mp hc with ⟨r, hrA, rfl⟩
          rw [p.symm_apply_apply]
          have hrnotBad : r ∉ Bad := fun hB => (Finset.mem_filter.mp hB).2.1 hrA
          exact ⟨hrA, hp_F_of_not_Bad r hrnotBad⟩
        · intro c1 _ c2 _ h; exact p.symm.injective h
        · rw [hDcol_eq]
          ext r
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨c, ⟨r', hr'A, rfl⟩, rfl⟩; simpa using hr'A
          · intro hrA; exact ⟨p r, ⟨r, hrA, rfl⟩, p.symm_apply_apply r⟩
      exact ⟨hGrow, hGcol⟩
    ·
      rintro ⟨⟨hriAc, hrjAc, hne_r, frow, hfrow_mem, hfrow_inj, hfrow_img⟩,
              ⟨hciBc, hcjBc, hne_c, fcol, hfcol_mem, hfcol_inj, hfcol_img⟩⟩
      let Drow := (Ac.erase (pos i).1).erase (pos j).1
      let Dcol := (Bc.erase (pos i).2).erase (pos j).2

      have hinvA : ∀ r ∈ A, ∃ c ∈ Dcol, fcol c = r := by
        intro r hr; rw [← hfcol_img] at hr; exact Finset.mem_image.mp hr
      let gA : Fin n → Fin n := fun r =>
        if hrA : r ∈ A then Classical.choose (hinvA r hrA)
        else if r = (pos i).1 then (pos i).2
        else if r = (pos j).1 then (pos j).2
        else frow r
      have hri_notA : (pos i).1 ∉ A := (Finset.mem_sdiff.mp hriAc).2
      have hrj_notA : (pos j).1 ∉ A := (Finset.mem_sdiff.mp hrjAc).2
      have hci_notB : (pos i).2 ∉ B := (Finset.mem_sdiff.mp hciBc).2
      have hcj_notB : (pos j).2 ∉ B := (Finset.mem_sdiff.mp hcjBc).2
      have hgA_i : gA (pos i).1 = (pos i).2 := by
        simp only [gA, hri_notA, ↓reduceDIte, ↓reduceIte]
      have hgA_j : gA (pos j).1 = (pos j).2 := by
        simp only [gA, hrj_notA, ↓reduceDIte, hne_r.symm, ↓reduceIte]
      have hgA_mem : ∀ r : Fin n, (r, gA r) ∈ F ∪ ({i, j} : Finset (Fin m)).image pos := by
        intro r
        by_cases hrA : r ∈ A
        · simp only [gA, hrA, ↓reduceDIte]
          have hspec := Classical.choose_spec (hinvA r hrA)
          have hF := (hfcol_mem _ hspec.1).2
          rw [hspec.2] at hF
          exact Finset.mem_union_left _ hF
        · by_cases hri : r = (pos i).1
          · rw [hri, hgA_i]
            exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_insert_self _ _, rfl⟩)
          · by_cases hrj : r = (pos j).1
            · rw [hrj, hgA_j]
              exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩)
            · simp only [gA, hrA, ↓reduceDIte, hri, hrj, ↓reduceIte]
              have hrD : r ∈ Drow := by simp [Drow, Ac, hrA, hri, hrj]
              exact Finset.mem_union_left _ (hfrow_mem r hrD).2

      have hgA_inj : Function.Injective gA := by
        have hdisj_pieces : ∀ r : Fin n,
            (r ∈ A → gA r ∈ Dcol) ∧
            (r ∉ A → r ≠ (pos i).1 → r ≠ (pos j).1 → gA r ∈ B) := by
          intro r
          constructor
          · intro hrA
            simp only [gA, hrA, ↓reduceDIte]
            exact (Classical.choose_spec (hinvA r hrA)).1
          · intro hrA hri hrj
            simp only [gA, hrA, ↓reduceDIte, hri, hrj, ↓reduceIte]
            exact (hfrow_mem r (by simp [Drow, Ac, hrA, hri, hrj])).1
        intro r1 r2 heq
        by_cases h1A : r1 ∈ A <;> by_cases h2A : r2 ∈ A
        · have hs1 := Classical.choose_spec (hinvA r1 h1A)
          have hs2 := Classical.choose_spec (hinvA r2 h2A)
          simp only [gA, h1A, h2A, ↓reduceDIte] at heq
          rw [← hs1.2, ← hs2.2, heq]
        · have h1D := (hdisj_pieces r1).1 h1A
          rw [heq] at h1D
          by_cases h2i : r2 = (pos i).1
          · rw [h2i, hgA_i] at h1D; simp [Dcol] at h1D
          · by_cases h2j : r2 = (pos j).1
            · rw [h2j, hgA_j] at h1D; simp [Dcol] at h1D
            · have h2B := (hdisj_pieces r2).2 h2A h2i h2j
              simp [Dcol, Bc] at h1D; exact (h1D.2.2 h2B).elim
        · have h2D := (hdisj_pieces r2).1 h2A
          rw [← heq] at h2D
          by_cases h1i : r1 = (pos i).1
          · rw [h1i, hgA_i] at h2D; simp [Dcol] at h2D
          · by_cases h1j : r1 = (pos j).1
            · rw [h1j, hgA_j] at h2D; simp [Dcol] at h2D
            · have h1B := (hdisj_pieces r1).2 h1A h1i h1j
              simp [Dcol, Bc] at h2D; exact (h2D.2.2 h1B).elim
        · by_cases h1i : r1 = (pos i).1 <;> by_cases h2i : r2 = (pos i).1
          · rw [h1i, h2i]
          · by_cases h2j : r2 = (pos j).1
            · rw [h1i, h2j, hgA_i, hgA_j] at heq
              exact (hne_c heq).elim
            · have h2B := (hdisj_pieces r2).2 h2A h2i h2j
              rw [← heq, h1i, hgA_i] at h2B
              exact (hci_notB h2B).elim
          · by_cases h1j : r1 = (pos j).1
            · rw [h1j, h2i, hgA_j, hgA_i] at heq
              exact (hne_c heq.symm).elim
            · have h1B := (hdisj_pieces r1).2 h1A h1i h1j
              rw [heq, h2i, hgA_i] at h1B
              exact (hci_notB h1B).elim
          · by_cases h1j : r1 = (pos j).1 <;> by_cases h2j : r2 = (pos j).1
            · rw [h1j, h2j]
            · have h2B := (hdisj_pieces r2).2 h2A h2i h2j
              rw [← heq, h1j, hgA_j] at h2B
              exact (hcj_notB h2B).elim
            · have h1B := (hdisj_pieces r1).2 h1A h1i h1j
              rw [heq, h2j, hgA_j] at h1B
              exact (hcj_notB h1B).elim
            · simp only [gA, h1A, h2A, ↓reduceDIte, h1i, h2i, h1j, h2j, ↓reduceIte] at heq
              exact hfrow_inj (by simp [Drow, Ac, h1A, h1i, h1j]) (by simp [Drow, Ac, h2A, h2i, h2j]) heq
      have hpm : ∃ p : Equiv.Perm (Fin n), ∀ r, (r, p r) ∈ F ∪ ({i, j} : Finset (Fin m)).image pos :=
        ⟨Equiv.ofBijective gA (Finite.injective_iff_bijective.mp hgA_inj), hgA_mem⟩
      rcases (hiff {i, j} Finset.card_le_two).mp hpm with ⟨a, ha, b, hb, hab⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (G.loopless.irrefl _ hab).elim
      · exact hab
      · exact hab.symm
      · exact (G.loopless.irrefl _ hab).elim

  have hactive : ∀ i : Fin m, ∃ j : Fin m,
      GoodPair Ac B Rrow (pos i).1 (pos j).1 ∧ GoodPair Bc A Rcol (pos i).2 (pos j).2 := by
    intro i
    have hne : (Finset.univ.filter (fun j => G.Adj i j)).Nonempty :=
      Finset.card_pos.mp (by have := hdeg i; omega)
    rcases hne with ⟨j, hj⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨j, (hadj_iff i j).mp hj⟩

  have hrow_trans : ∀ a b c : Fin m,
      ¬GoodPair Ac B Rrow (pos a).1 (pos b).1 →
      ¬GoodPair Ac B Rrow (pos b).1 (pos c).1 →
      ¬GoodPair Ac B Rrow (pos a).1 (pos c).1 := by
    intro a b c hab hbc hac
    rcases hactive b with ⟨d, hbd, _⟩
    rcases goodPair_exchange hac hbd with hbc' | hab'
    · exact hbc hbc'
    · exact hab hab'
  have hcol_trans : ∀ a b c : Fin m,
      ¬GoodPair Bc A Rcol (pos a).2 (pos b).2 →
      ¬GoodPair Bc A Rcol (pos b).2 (pos c).2 →
      ¬GoodPair Bc A Rcol (pos a).2 (pos c).2 := by
    intro a b c hab hbc hac
    rcases hactive b with ⟨d, _, hbd⟩
    rcases goodPair_exchange hac hbd with hbc' | hab'
    · exact hbc hbc'
    · exact hab hab'
  have hrow_refl : ∀ a : Fin m, ¬GoodPair Ac B Rrow (pos a).1 (pos a).1 :=
    fun a h => h.2.2.1 rfl
  have hcol_refl : ∀ a : Fin m, ¬GoodPair Bc A Rcol (pos a).2 (pos a).2 :=
    fun a h => h.2.2.1 rfl

  let ρ : Fin m → Fin m := fun i =>
    (Finset.univ.filter (fun k => ¬GoodPair Ac B Rrow (pos i).1 (pos k).1)).min'
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hrow_refl i⟩⟩
  let γ : Fin m → Fin m := fun i =>
    (Finset.univ.filter (fun k => ¬GoodPair Bc A Rcol (pos i).2 (pos k).2)).min'
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcol_refl i⟩⟩
  have hρ_eq_iff : ∀ i j : Fin m, ρ i = ρ j ↔ ¬GoodPair Ac B Rrow (pos i).1 (pos j).1 := by
    intro i j
    constructor
    · intro heq
      have h1 : ¬GoodPair Ac B Rrow (pos i).1 (pos (ρ i)).1 :=
        (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun k => ¬GoodPair Ac B Rrow (pos i).1 (pos k).1)) _)).2
      have h2 : ¬GoodPair Ac B Rrow (pos j).1 (pos (ρ j)).1 :=
        (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun k => ¬GoodPair Ac B Rrow (pos j).1 (pos k).1)) _)).2
      rw [← heq] at h2
      exact hrow_trans i (ρ i) j h1 (fun h => h2 (goodPair_symm h))
    · intro hij
      have hset : Finset.univ.filter (fun k => ¬GoodPair Ac B Rrow (pos i).1 (pos k).1) =
                  Finset.univ.filter (fun k => ¬GoodPair Ac B Rrow (pos j).1 (pos k).1) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hik => hrow_trans j i k (fun h => hij (goodPair_symm h)) hik,
               fun hjk => hrow_trans i j k hij hjk⟩
      simp only [ρ, hset]
  have hγ_eq_iff : ∀ i j : Fin m, γ i = γ j ↔ ¬GoodPair Bc A Rcol (pos i).2 (pos j).2 := by
    intro i j
    constructor
    · intro heq
      have h1 : ¬GoodPair Bc A Rcol (pos i).2 (pos (γ i)).2 :=
        (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun k => ¬GoodPair Bc A Rcol (pos i).2 (pos k).2)) _)).2
      have h2 : ¬GoodPair Bc A Rcol (pos j).2 (pos (γ j)).2 :=
        (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun k => ¬GoodPair Bc A Rcol (pos j).2 (pos k).2)) _)).2
      rw [← heq] at h2
      exact hcol_trans i (γ i) j h1 (fun h => h2 (goodPair_symm h))
    · intro hij
      have hset : Finset.univ.filter (fun k => ¬GoodPair Bc A Rcol (pos i).2 (pos k).2) =
                  Finset.univ.filter (fun k => ¬GoodPair Bc A Rcol (pos j).2 (pos k).2) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hik => hcol_trans j i k (fun h => hij (goodPair_symm h)) hik,
               fun hjk => hcol_trans i j k hij hjk⟩
      simp only [γ, hset]
  have hadj_lab : ∀ i j : Fin m, G.Adj i j ↔ ρ i ≠ ρ j ∧ γ i ≠ γ j := by
    intro i j
    rw [hadj_iff, ne_eq, ne_eq, hρ_eq_iff, hγ_eq_iff, not_not, not_not]

  have hlab_inj : Function.Injective (fun i : Fin m => (ρ i, γ i)) := by
    intro i j heq
    by_contra hne
    have hρeq : ρ i = ρ j := congrArg Prod.fst heq
    have hγeq : γ i = γ j := congrArg Prod.snd heq
    have hcomm : Finset.univ.filter (fun k => G.Adj i k ∧ G.Adj j k) =
                 Finset.univ.filter (fun k => G.Adj i k) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hadj_lab, hρeq, hγeq, and_self]
    have h1 := hc4 i j hne
    have h2 := hdeg i
    rw [hcomm] at h1; omega

  let LabEdges : Finset (Fin m × Fin m) := Finset.univ.image (fun i : Fin m => (ρ i, γ i))
  have hLabEdges_card : LabEdges.card = m := by
    rw [Finset.card_image_of_injective _ hlab_inj, Finset.card_univ, Fintype.card_fin]
  rcases exists_max_matching LabEdges with ⟨ML, hMLsub, hML, hMLmax⟩
  have hML_le2 : ML.card ≤ 2 := by
    by_contra hge
    have h3 : 3 ≤ ML.card := by omega
    rcases Finset.exists_subset_card_eq h3 with ⟨T, hTsub, hTcard⟩
    rcases Finset.card_eq_three.mp hTcard with ⟨e1, e2, e3, h12, h13, h23, rfl⟩
    have he1 : e1 ∈ ML := hTsub (by simp)
    have he2 : e2 ∈ ML := hTsub (by simp)
    have he3 : e3 ∈ ML := hTsub (by simp)
    rcases Finset.mem_image.mp (hMLsub he1) with ⟨i1, _, hi1⟩
    rcases Finset.mem_image.mp (hMLsub he2) with ⟨i2, _, hi2⟩
    rcases Finset.mem_image.mp (hMLsub he3) with ⟨i3, _, hi3⟩
    have hadj12 : G.Adj i1 i2 := (hadj_lab i1 i2).mpr
      ⟨fun h => h12 (hML.fst_inj he1 he2 (by rw [← hi1, ← hi2]; exact h)),
       fun h => h12 (hML.snd_inj he1 he2 (by rw [← hi1, ← hi2]; exact h))⟩
    have hadj23 : G.Adj i2 i3 := (hadj_lab i2 i3).mpr
      ⟨fun h => h23 (hML.fst_inj he2 he3 (by rw [← hi2, ← hi3]; exact h)),
       fun h => h23 (hML.snd_inj he2 he3 (by rw [← hi2, ← hi3]; exact h))⟩
    have hadj31 : G.Adj i3 i1 := (hadj_lab i3 i1).mpr
      ⟨fun h => h13 (hML.fst_inj he1 he3 (by rw [← hi1, ← hi3]; exact h.symm)),
       fun h => h13 (hML.snd_inj he1 he3 (by rw [← hi1, ← hi3]; exact h.symm))⟩
    exact htri i1 i2 i3 hadj12 hadj23 hadj31

  rcases konig_bipartite hMLsub hML hMLmax with ⟨U1, U2, hUcard, hUcov⟩
  have hUsum : U1.card + U2.card ≤ 2 := by omega

  have htwo_side : ∀ (f1 f2 : Fin m → Fin m),
      (∀ i j, G.Adj i j ↔ f1 i ≠ f1 j ∧ f2 i ≠ f2 j) →
      Function.Injective (fun i => (f1 i, f2 i)) →
      ∀ (U : Finset (Fin m)), U.card ≤ 2 → (∀ i : Fin m, f1 i ∈ U) → False := by
    intro f1 f2 hadj_f hfinj U hU2 hcov

    by_cases hU1 : U.card ≤ 1
    · rcases hactive ⟨0, by omega⟩ with ⟨_, _⟩
      have hne : (Finset.univ.filter (fun j => G.Adj ⟨0, by omega⟩ j)).Nonempty :=
        Finset.card_pos.mp (by have := hdeg ⟨0, by omega⟩; omega)
      rcases hne with ⟨j, hj⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hneq : f1 ⟨0, by omega⟩ ≠ f1 j := ((hadj_f _ _).mp hj).1
      have hpair : ({f1 ⟨0, by omega⟩, f1 j} : Finset (Fin m)) ⊆ U := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact hcov _
      have := (Finset.card_pair hneq).symm.le.trans (Finset.card_le_card hpair)
      omega
    · have hUeq2 : U.card = 2 := by omega
      rcases Finset.card_eq_two.mp hUeq2 with ⟨u1, u2, hu12, rfl⟩
      let S1 := Finset.univ.filter (fun i : Fin m => f1 i = u1)
      let S2 := Finset.univ.filter (fun i : Fin m => f1 i = u2)
      have hS12_disj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        simp only [S1, S2, Finset.mem_filter] at h1 h2
        exact hu12 (h1.2.symm.trans h2.2)
      have hS12_univ : S1 ∪ S2 = Finset.univ := by
        ext i; simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        simpa using hcov i
      have hsum : S1.card + S2.card = m := by
        rw [← Finset.card_union_of_disjoint hS12_disj, hS12_univ, Finset.card_univ, Fintype.card_fin]

      have hcase : ∀ (ua ub : Fin m), ua ≠ ub →
          let Big := Finset.univ.filter (fun i : Fin m => f1 i = ua)
          let Small := Finset.univ.filter (fun i : Fin m => f1 i = ub)
          4 ≤ Big.card → (∀ i, f1 i = ua ∨ f1 i = ub) → False := by
        intro ua ub huab Big Small hBig4 hall

        rcases Finset.card_pos.mp (by omega : 0 < Big.card) with ⟨i0, hi0⟩
        have hN_sub : Finset.univ.filter (fun j => G.Adj i0 j) ⊆ Small := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hadj_f] at hj
          have hi0a : f1 i0 = ua := (Finset.mem_filter.mp hi0).2
          simp only [Small, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hall j with hja | hjb
          · exact (hj.1 (hi0a.trans hja.symm)).elim
          · exact hjb
        have hSmall2 : 2 ≤ Small.card := (hdeg i0).trans (Finset.card_le_card hN_sub)
        rcases Finset.exists_subset_card_eq hSmall2 with ⟨P2, hP2sub, hP2card⟩
        rcases Finset.card_eq_two.mp hP2card with ⟨b1, b2, hb12, rfl⟩
        have hb1S : b1 ∈ Small := hP2sub (by simp)
        have hb2S : b2 ∈ Small := hP2sub (by simp)
        have hb1u : f1 b1 = ub := (Finset.mem_filter.mp hb1S).2
        have hb2u : f1 b2 = ub := (Finset.mem_filter.mp hb2S).2

        let BadBig := Big.filter (fun x => f2 x = f2 b1 ∨ f2 x = f2 b2)
        have hf2_inj_Big : Set.InjOn f2 (Big : Set (Fin m)) := by
          intro x hx y hy hxy
          have h1x : f1 x = ua := (Finset.mem_filter.mp hx).2
          have h1y : f1 y = ua := (Finset.mem_filter.mp hy).2
          exact hfinj (Prod.ext (h1x.trans h1y.symm) hxy)
        have hBadBig_le : BadBig.card ≤ 2 := by
          calc BadBig.card = (BadBig.image f2).card :=
                (Finset.card_image_of_injOn (hf2_inj_Big.mono (Finset.filter_subset _ _))).symm
            _ ≤ ({f2 b1, f2 b2} : Finset (Fin m)).card :=
                Finset.card_le_card (fun c hc => by
                  rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
                  simpa using (Finset.mem_filter.mp hx).2)
            _ ≤ 2 := Finset.card_le_two
        have hGoodBig_ge : 2 ≤ (Big \ BadBig).card := by
          have hsplit : (Big \ BadBig).card + BadBig.card = Big.card :=
            Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ Big)
          omega

        have hcomm_sub : Big \ BadBig ⊆ Finset.univ.filter (fun k => G.Adj b1 k ∧ G.Adj b2 k) := by
          intro x hx
          rw [Finset.mem_sdiff] at hx
          have hxBig := hx.1
          have hxua : f1 x = ua := (Finset.mem_filter.mp hxBig).2
          have hxnot : f2 x ≠ f2 b1 ∧ f2 x ≠ f2 b2 := by
            by_contra hc; push_neg at hc
            exact hx.2 (Finset.mem_filter.mpr ⟨hxBig, by
              by_cases h1 : f2 x = f2 b1
              · exact Or.inl h1
              · exact Or.inr (hc h1)⟩)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hadj_f]
          exact ⟨⟨by rw [hb1u, hxua]; exact huab.symm, hxnot.1.symm⟩,
                 ⟨by rw [hb2u, hxua]; exact huab.symm, hxnot.2.symm⟩⟩
        have hle1 := hc4 b1 b2 hb12
        have hge2 := hGoodBig_ge.trans (Finset.card_le_card hcomm_sub)
        omega
      by_cases h4 : 4 ≤ S1.card
      · exact hcase u1 u2 hu12 h4 (fun i => by simpa using hcov i)
      · exact hcase u2 u1 hu12.symm (by change 4 ≤ S2.card; omega) (fun i => by
          rcases (by simpa using hcov i : f1 i = u1 ∨ f1 i = u2) with h | h
          · exact Or.inr h
          · exact Or.inl h)

  by_cases hU20 : U2.card = 0
  · have hU2e : U2 = ∅ := Finset.card_eq_zero.mp hU20
    exact htwo_side ρ γ hadj_lab hlab_inj U1 (by omega) (fun i => by
      rcases hUcov (ρ i, γ i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩) with h1 | h2
      · exact h1
      · rw [hU2e] at h2; exact (Finset.notMem_empty _ h2).elim)
  · by_cases hU10 : U1.card = 0
    · have hU1e : U1 = ∅ := Finset.card_eq_zero.mp hU10
      exact htwo_side γ ρ (fun i j => by rw [hadj_lab, and_comm])
        (fun i j h => hlab_inj (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1))
        U2 (by omega) (fun i => by
          rcases hUcov (ρ i, γ i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩) with h1 | h2
          · rw [hU1e] at h1; exact (Finset.notMem_empty _ h1).elim
          · exact h2)
    ·
      have hU11 : U1.card = 1 := by omega
      have hU21 : U2.card = 1 := by omega
      rcases Finset.card_eq_one.mp hU11 with ⟨u1, rfl⟩
      rcases Finset.card_eq_one.mp hU21 with ⟨u2, rfl⟩

      have hnot_both : ∀ i : Fin m, ¬(ρ i = u1 ∧ γ i = u2) := by
        intro i ⟨h1, h2⟩
        rcases Finset.card_pos.mp (by have := hdeg i; omega : 0 < (Finset.univ.filter (fun j => G.Adj i j)).card) with ⟨j, hj⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hadj_lab] at hj
        rcases hUcov (ρ j, γ j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩) with hj1 | hj2
        · simp only [Finset.mem_singleton] at hj1; exact hj.1 (h1.trans hj1.symm)
        · simp only [Finset.mem_singleton] at hj2; exact hj.2 (h2.trans hj2.symm)

      let L1 := Finset.univ.filter (fun i : Fin m => ρ i = u1)
      let L2 := Finset.univ.filter (fun i : Fin m => γ i = u2)
      have hall_adj : ∀ i ∈ L1, ∀ j ∈ L2, G.Adj i j := by
        intro i hi j hj
        have hi1 : ρ i = u1 := (Finset.mem_filter.mp hi).2
        have hj2 : γ j = u2 := (Finset.mem_filter.mp hj).2
        have hi2 : γ i ≠ u2 := fun h => hnot_both i ⟨hi1, h⟩
        have hj1 : ρ j ≠ u1 := fun h => hnot_both j ⟨h, hj2⟩
        exact (hadj_lab i j).mpr ⟨by rw [hi1]; exact hj1.symm, by rw [hj2]; exact hi2⟩

      have hL12_univ : ∀ i : Fin m, i ∈ L1 ∨ i ∈ L2 := by
        intro i
        rcases hUcov (ρ i, γ i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩) with h1 | h2
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton.mp h1⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton.mp h2⟩)
      have hL1_ne_L2 : ∀ i ∈ L1, ∀ j ∈ L1, ¬G.Adj i j := by
        intro i hi j hj hadj
        exact ((hadj_lab i j).mp hadj).1 ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
      have hL2_ne_L2 : ∀ i ∈ L2, ∀ j ∈ L2, ¬G.Adj i j := by
        intro i hi j hj hadj
        exact ((hadj_lab i j).mp hadj).2 ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)

      have hboth2 : 2 ≤ L1.card ∧ 2 ≤ L2.card := by
        have hstep1 : ∀ i ∈ L1, 2 ≤ L2.card := fun i hi =>
          (hdeg i).trans (Finset.card_le_card (fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rcases hL12_univ j with hj1 | hj2
            · exact (hL1_ne_L2 i hi j hj1 hj).elim
            · exact hj2))
        have hstep2 : ∀ j ∈ L2, 2 ≤ L1.card := fun j hj =>
          (hdeg j).trans (Finset.card_le_card (fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            rcases hL12_univ i with hi1 | hi2
            · exact hi1
            · exact (hL2_ne_L2 j hj i hi2 hi).elim))
        rcases hL12_univ ⟨0, by omega⟩ with h01 | h02
        · have hL2ge := hstep1 _ h01
          rcases Finset.card_pos.mp (by omega : 0 < L2.card) with ⟨j, hj⟩
          exact ⟨hstep2 j hj, hL2ge⟩
        · have hL1ge := hstep2 _ h02
          rcases Finset.card_pos.mp (by omega : 0 < L1.card) with ⟨i, hi⟩
          exact ⟨hL1ge, hstep1 i hi⟩
      rcases Finset.exists_subset_card_eq hboth2.1 with ⟨P1, hP1sub, hP1card⟩
      rcases Finset.card_eq_two.mp hP1card with ⟨a1, a2, ha12, hP1eq⟩
      have hcomm : L2 ⊆ Finset.univ.filter (fun k => G.Adj a1 k ∧ G.Adj a2 k) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hall_adj a1 (hP1sub (hP1eq ▸ Finset.mem_insert_self _ _)) k hk,
               hall_adj a2 (hP1sub (hP1eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) k hk⟩
      have hle1 := hc4 a1 a2 ha12
      have hge2 := hboth2.2.trans (Finset.card_le_card hcomm)
      omega

end PEqualNP.Outside.L_pcx_550

namespace PEqualNP.Outside.L_pcx_550

open Finset

lemma pm_iff_altReach {n : Nat} {M E : Finset (Fin n × Fin n)}
    (hME : M ⊆ E) (hM : IsMatching M) (hcard : M.card + 1 = n)
    {r0 c0 : Fin n} (hr0 : r0 ∉ M.image Prod.fst) (hc0 : c0 ∉ M.image Prod.snd) :
    (∃ p : Equiv.Perm (Fin n), ∀ r, (r, p r) ∈ E) ↔
      Relation.ReflTransGen (altStep M E) (some r0) none := by
  classical

  have hc_other : ∀ c : Fin n, c ≠ c0 → c ∈ M.image Prod.snd := by
    intro c hne
    have hsub : insert c0 (M.image Prod.snd) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem hc0, hM.2, Fintype.card_fin]
      exact hcard
    have hmem : c ∈ insert c0 (M.image Prod.snd) := by rw [hsub]; exact Finset.mem_univ c
    rcases Finset.mem_insert.mp hmem with rfl | h
    · exact (hne rfl).elim
    · exact h
  constructor
  · rintro ⟨p, hp⟩

    let D : Finset (Fin n) := Finset.univ.filter (fun r => p r ≠ c0)
    let step : Fin n → Fin n := fun r => (matchCol M (p r)).getD r0
    have hstep_mem : ∀ r ∈ D, (step r, p r) ∈ M := by
      intro r hr
      have hne : p r ≠ c0 := (Finset.mem_filter.mp hr).2
      have hms := hc_other (p r) hne
      rcases Finset.mem_image.mp hms with ⟨⟨r', c'⟩, hrc, hceq⟩
      simp only at hceq; rw [hceq] at hrc
      have hmc := (matchCol_eq_some_iff hM (p r) r').mpr hrc
      simp only [step, hmc, Option.getD_some]
      exact hrc
    have hstep_inj : ∀ r1 ∈ D, ∀ r2 ∈ D, step r1 = step r2 → r1 = r2 := by
      intro r1 h1 r2 h2 heq
      have hm1 := hstep_mem r1 h1
      have hm2 := hstep_mem r2 h2
      rw [heq] at hm1
      have hp_eq : p r1 = p r2 := (Prod.mk.inj (hM.fst_inj hm1 hm2 rfl)).2
      exact p.injective hp_eq
    have hr0_not_img : ∀ r ∈ D, step r ≠ r0 := by
      intro r hr hEq
      have hm := hstep_mem r hr
      rw [hEq] at hm
      exact hr0 (Finset.mem_image.mpr ⟨(r0, p r), hm, rfl⟩)
    rcases iterate_escape_domain D step hstep_inj r0 hr0_not_img with ⟨k, _, hk_out, hk_in⟩

    have hreach_t : ∀ t ≤ k, Relation.ReflTransGen (altStep M E) (some r0) (some (step^[t] r0)) := by
      intro t
      induction t with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        have htin : step^[t] r0 ∈ D := hk_in t (by omega)
        have hm := hstep_mem _ htin
        have hedge : altStep M E (some (step^[t] r0)) (some (step^[t + 1] r0)) := by
          rw [Function.iterate_succ_apply']
          exact ⟨p (step^[t] r0), hp _, hm⟩
        exact hprev.tail hedge
    have hlast_eq : p (step^[k] r0) = c0 := by
      by_contra hne
      exact hk_out (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    have hreach_k := hreach_t k (le_refl k)
    exact hreach_k.tail ⟨c0, hlast_eq ▸ hp (step^[k] r0), hc0⟩
  · intro hreach
    rcases augment_matching_of_altReach hM hr0 hreach with ⟨M', hsub', hM', hcard'⟩
    have hM'E : M' ⊆ E := hsub'.trans (Finset.union_subset hME (Finset.Subset.refl E))
    rcases perm_of_matching_full hM' (by omega) with ⟨p, hp⟩
    exact ⟨p, fun r => hM'E (hp r)⟩

lemma rtg_mono {α : Type*} {R S : α → α → Prop} (h : ∀ x y, R x y → S x y) {a b : α}
    (hab : Relation.ReflTransGen R a b) : Relation.ReflTransGen S a b :=
  Relation.ReflTransGen.mono h a b hab

lemma split_two_extra_edges {α : Type*} {R : α → α → Prop} {a b u1 v1 u2 v2 : α}
    (h0 : ¬ Relation.ReflTransGen R a b)
    (h1 : ¬ Relation.ReflTransGen (fun x y => R x y ∨ (x = u1 ∧ y = v1)) a b)
    (h2 : ¬ Relation.ReflTransGen (fun x y => R x y ∨ (x = u2 ∧ y = v2)) a b)
    (h12 : Relation.ReflTransGen (fun x y => R x y ∨ (x = u1 ∧ y = v1) ∨ (x = u2 ∧ y = v2)) a b) :
    (Relation.ReflTransGen R a u1 ∧ Relation.ReflTransGen R v1 u2 ∧ Relation.ReflTransGen R v2 b) ∨
    (Relation.ReflTransGen R a u2 ∧ Relation.ReflTransGen R v2 u1 ∧ Relation.ReflTransGen R v1 b) := by

  have h1_split : ∀ (u v x y : α),
      Relation.ReflTransGen (fun p q => R p q ∨ (p = u ∧ q = v)) x y →
      Relation.ReflTransGen R x y ∨ (Relation.ReflTransGen R x u ∧ Relation.ReflTransGen R v y) := by
    intro u v x y hxy
    induction hxy with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | @tail p q _ hpq ih =>
      rcases hpq with hR | ⟨rfl, rfl⟩
      · rcases ih with h | ⟨h1', h2'⟩
        · exact Or.inl (h.tail hR)
        · exact Or.inr ⟨h1', h2'.tail hR⟩
      · rcases ih with h | ⟨h1', _⟩
        · exact Or.inr ⟨h, Relation.ReflTransGen.refl⟩
        · exact Or.inr ⟨h1', Relation.ReflTransGen.refl⟩

  have hmain : ∀ y : α,
      Relation.ReflTransGen (fun x z => R x z ∨ (x = u1 ∧ z = v1) ∨ (x = u2 ∧ z = v2)) a y →
      Relation.ReflTransGen R a y ∨
      (Relation.ReflTransGen R a u1 ∧ Relation.ReflTransGen R v1 y) ∨
      (Relation.ReflTransGen R a u2 ∧ Relation.ReflTransGen R v2 y) ∨
      (Relation.ReflTransGen R a u1 ∧ Relation.ReflTransGen R v1 u2 ∧ Relation.ReflTransGen R v2 y) ∨
      (Relation.ReflTransGen R a u2 ∧ Relation.ReflTransGen R v2 u1 ∧ Relation.ReflTransGen R v1 y) := by
    intro y hay
    induction hay with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | @tail p q _ hpq ih =>
      rcases hpq with hR | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with hA | ⟨hB1, hB2⟩ | ⟨hC1, hC2⟩ | ⟨hD1, hD2, hD3⟩ | ⟨hE1, hE2, hE3⟩
        · exact Or.inl (hA.tail hR)
        · exact Or.inr (Or.inl ⟨hB1, hB2.tail hR⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hC1, hC2.tail hR⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hD1, hD2, hD3.tail hR⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hE1, hE2, hE3.tail hR⟩)))
      · rcases ih with hA | ⟨hB1, _⟩ | ⟨hC1, hC2⟩ | ⟨hD1, _, _⟩ | ⟨hE1, hE2, _⟩
        · exact Or.inr (Or.inl ⟨hA, Relation.ReflTransGen.refl⟩)
        · exact Or.inr (Or.inl ⟨hB1, Relation.ReflTransGen.refl⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hC1, hC2, Relation.ReflTransGen.refl⟩)))
        · exact Or.inr (Or.inl ⟨hD1, Relation.ReflTransGen.refl⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hE1, hE2, Relation.ReflTransGen.refl⟩)))
      · rcases ih with hA | ⟨hB1, hB2⟩ | ⟨hC1, _⟩ | ⟨hD1, hD2, _⟩ | ⟨hE1, _, _⟩
        · exact Or.inr (Or.inr (Or.inl ⟨hA, Relation.ReflTransGen.refl⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hB1, hB2, Relation.ReflTransGen.refl⟩)))
        · exact Or.inr (Or.inr (Or.inl ⟨hC1, Relation.ReflTransGen.refl⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hD1, hD2, Relation.ReflTransGen.refl⟩)))
        · exact Or.inr (Or.inr (Or.inl ⟨hE1, Relation.ReflTransGen.refl⟩))
  rcases hmain b h12 with hA | ⟨hB1, hB2⟩ | ⟨hC1, hC2⟩ | hD | hE
  · exact (h0 hA).elim
  · exfalso
    let R1 : α → α → Prop := fun x y => R x y ∨ (x = u1 ∧ y = v1)
    have h1' : Relation.ReflTransGen R1 a u1 := rtg_mono (fun _ _ h => Or.inl h) hB1
    have h2' : Relation.ReflTransGen R1 u1 v1 := Relation.ReflTransGen.single (Or.inr ⟨rfl, rfl⟩)
    have h3' : Relation.ReflTransGen R1 v1 b := rtg_mono (fun _ _ h => Or.inl h) hB2
    exact h1 (h1'.trans (h2'.trans h3'))
  · exfalso
    let R2 : α → α → Prop := fun x y => R x y ∨ (x = u2 ∧ y = v2)
    have h1' : Relation.ReflTransGen R2 a u2 := rtg_mono (fun _ _ h => Or.inl h) hC1
    have h2' : Relation.ReflTransGen R2 u2 v2 := Relation.ReflTransGen.single (Or.inr ⟨rfl, rfl⟩)
    have h3' : Relation.ReflTransGen R2 v2 b := rtg_mono (fun _ _ h => Or.inl h) hC2
    exact h2 (h1'.trans (h2'.trans h3'))
  · exact Or.inl hD
  · exact Or.inr hE

lemma lift_chain_in_pred {α β : Type*} {R : α → α → Prop} {P : α → Prop} {Rel : β → β → Prop}
    {f : α → β} (hstep : ∀ u v, P u → P v → R u v → Rel (f u) (f v))
    (hclosed : ∀ u v, P u → R u v → P v) :
    ∀ {x y : α}, P x → Relation.ReflTransGen R x y → Relation.ReflTransGen Rel (f x) (f y) := by
  intro x y hx hxy
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v hxu huv ih =>
    have hu : P u := by
      clear ih huv
      induction hxu with
      | refl => exact hx
      | @tail p q _ hpq ihp => exact hclosed p q ihp hpq
    have hv : P v := hclosed u v hu huv
    exact ih.tail (hstep u v hu hv huv)

theorem main_549_core
    (m n : Nat) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (hm : 6 < m)
    (hdeg : ∀ i : Fin m, 2 ≤ (Finset.univ.filter (fun j => G.Adj i j)).card)
    (htri : ∀ i j k : Fin m, G.Adj i j → G.Adj j k → ¬ G.Adj k i)
    (hc4 : ∀ i j : Fin m, i ≠ j → (Finset.univ.filter (fun k => G.Adj i k ∧ G.Adj j k)).card ≤ 1)
    (pos : Fin m → Fin n × Fin n) (F : Finset (Fin n × Fin n))
    (hiff : ∀ X : Finset (Fin m), X.card ≤ 2 →
      ((∃ p : Equiv.Perm (Fin n), ∀ r, (r, p r) ∈ F ∪ X.image pos) ↔
       ∃ i ∈ X, ∃ j ∈ X, G.Adj i j)) :
    let V := Bool × Fin n
    let adj := fun (x y : V) =>
      (x.1 = false ∧ y.1 = true ∧ (x.2, y.2) ∈ F) ∨
      (x.1 = true ∧ y.1 = false ∧ (y.2, x.2) ∈ F)
    ∃ M : Finset (Fin n × Fin n), M ⊆ F ∧ M.card + 1 = n ∧
      (M.image Prod.fst).card = M.card ∧ (M.image Prod.snd).card = M.card ∧
      let branch := fun T : Finset V =>
        T.Nonempty ∧ (∀ e ∈ M, ((false, e.1) ∈ T ↔ (true, e.2) ∈ T)) ∧
        ∀ x ∈ T, ∀ y ∈ T, Relation.ReflTransGen
          (fun u v : V => u ∈ T ∧ v ∈ T ∧ adj u v) x y
      ∃ (side : Fin m → Bool) (P S : Finset V) (B : Fin m → Finset V),
        branch P ∧ branch S ∧ Disjoint P S ∧
        (∃ r : Fin n, r ∉ M.image Prod.fst ∧ (false, r) ∈ P) ∧
        (∃ c : Fin n, c ∉ M.image Prod.snd ∧ (true, c) ∈ S) ∧
        (∀ i, branch (B i) ∧ Disjoint P (B i) ∧ Disjoint S (B i)) ∧
        (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
        (∀ i, if side i = true then (false, (pos i).1) ∈ P ∧ (true, (pos i).2) ∈ B i
              else (false, (pos i).1) ∈ B i ∧ (true, (pos i).2) ∈ S) ∧
        (∀ i j, G.Adj i j → side i ≠ side j ∧
          ∃ x ∈ B i, ∃ y ∈ B j, adj x y) := by
  classical

  rcases exists_deficit1_matching G hm hdeg htri hc4 pos F hiff with ⟨M, hMF, hM, hMcard⟩

  have hr0_ex : ∃ r0 : Fin n, r0 ∉ M.image Prod.fst := by
    by_contra h
    push_neg at h
    have huniv : M.image Prod.fst = Finset.univ := Finset.eq_univ_iff_forall.mpr h
    have h1 := hM.1
    rw [huniv, Finset.card_univ, Fintype.card_fin] at h1
    omega
  have hc0_ex : ∃ c0 : Fin n, c0 ∉ M.image Prod.snd := by
    by_contra h
    push_neg at h
    have huniv : M.image Prod.snd = Finset.univ := Finset.eq_univ_iff_forall.mpr h
    have h2 := hM.2
    rw [huniv, Finset.card_univ, Fintype.card_fin] at h2
    omega
  rcases hr0_ex with ⟨r0, hr0⟩
  rcases hc0_ex with ⟨c0, hc0⟩

  have hr_other : ∀ r : Fin n, r ≠ r0 → r ∈ M.image Prod.fst := by
    intro r hne
    have huniv : insert r0 (M.image Prod.fst) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem hr0, hM.1, Fintype.card_fin]; exact hMcard
    have hm : r ∈ insert r0 (M.image Prod.fst) := by rw [huniv]; exact Finset.mem_univ r
    rcases Finset.mem_insert.mp hm with rfl | h
    · exact (hne rfl).elim
    · exact h
  have hc_other : ∀ c : Fin n, c ≠ c0 → c ∈ M.image Prod.snd := by
    intro c hne
    have huniv : insert c0 (M.image Prod.snd) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem hc0, hM.2, Fintype.card_fin]; exact hMcard
    have hm : c ∈ insert c0 (M.image Prod.snd) := by rw [huniv]; exact Finset.mem_univ c
    rcases Finset.mem_insert.mp hm with rfl | h
    · exact (hne rfl).elim
    · exact h

  let rowNode : Fin n → Option (Fin n) := some
  let colNode : Fin n → Option (Fin n) := matchCol M
  have hcolNode_c0 : colNode c0 = none := (matchCol_eq_none_iff hM c0).mpr hc0
  have hcolNode_none_iff : ∀ c, colNode c = none ↔ c = c0 := by
    intro c; constructor
    · intro h
      by_contra hne
      exact ((matchCol_eq_none_iff hM c).mp h) (hc_other c hne)
    · intro h; subst h; exact hcolNode_c0
  have hcolNode_some_iff : ∀ c r, colNode c = some r ↔ (r, c) ∈ M :=
    fun c r => matchCol_eq_some_iff hM c r

  have haltStep_iff : ∀ (E : Finset (Fin n × Fin n)) (u v : Option (Fin n)),
      altStep M E u v ↔ ∃ r c : Fin n, (r, c) ∈ E ∧ u = rowNode r ∧ v = colNode c := by
    intro E u v
    cases u with
    | none =>
      simp only [altStep, rowNode, false_iff, not_exists, not_and]
      intro r c _ h; cases h
    | some r =>
      cases v with
      | none =>
        simp only [altStep, rowNode, Option.some.injEq]
        constructor
        · rintro ⟨c, hE, hc⟩
          exact ⟨r, c, hE, rfl, ((matchCol_eq_none_iff hM c).mpr hc).symm⟩
        · rintro ⟨r', c, hE, hrr', hc⟩
          subst hrr'
          exact ⟨c, hE, (matchCol_eq_none_iff hM c).mp hc.symm⟩
      | some r' =>
        simp only [altStep, rowNode, Option.some.injEq]
        constructor
        · rintro ⟨c, hE, hMc⟩
          exact ⟨r, c, hE, rfl, ((hcolNode_some_iff c r').mpr hMc).symm⟩
        · rintro ⟨r1, c, hE, hr1, hc⟩
          subst hr1
          exact ⟨c, hE, (hcolNode_some_iff c r').mp hc.symm⟩

  let D : Option (Fin n) → Option (Fin n) → Prop := altStep M F
  let Reach : Option (Fin n) → Option (Fin n) → Prop := Relation.ReflTransGen D
  let src : Option (Fin n) := some r0
  let snk : Option (Fin n) := none
  let uN : Fin m → Option (Fin n) := fun i => rowNode (pos i).1
  let vN : Fin m → Option (Fin n) := fun i => colNode (pos i).2

  have hno_src_snk : ¬ Reach src snk := by
    intro h
    have hpm := (pm_iff_altReach hMF hM hMcard hr0 hc0).mpr h
    have h0 := (hiff ∅ (by simp)).mp
    rcases hpm with ⟨p, hp⟩
    rcases h0 ⟨p, fun r => by simpa using hp r⟩ with ⟨i, hi, _⟩
    exact Finset.notMem_empty i hi

  have hno_single : ∀ i : Fin m, ¬ Relation.ReflTransGen (fun x y => D x y ∨ (x = uN i ∧ y = vN i)) src snk := by
    intro i h
    let Ei := F ∪ ({i} : Finset (Fin m)).image pos
    have hstep_sub : ∀ x y, (D x y ∨ (x = uN i ∧ y = vN i)) → altStep M Ei x y := by
      intro x y hxy
      rw [haltStep_iff]
      rcases hxy with hD | ⟨rfl, rfl⟩
      · rcases (haltStep_iff F x y).mp hD with ⟨r, c, hF, hx, hy⟩
        exact ⟨r, c, Finset.mem_union_left _ hF, hx, hy⟩
      · exact ⟨(pos i).1, (pos i).2, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_singleton_self _, rfl⟩), rfl, rfl⟩
    have hreachEi : Relation.ReflTransGen (altStep M Ei) src snk := rtg_mono hstep_sub h
    have hpm := (pm_iff_altReach (hMF.trans Finset.subset_union_left) hM hMcard hr0 hc0).mpr hreachEi
    rcases (hiff {i} (by simp)).mp hpm with ⟨a, ha, b, hb, hab⟩
    simp only [Finset.mem_singleton] at ha hb
    subst ha; subst hb
    exact G.loopless.irrefl _ hab
  have hno_single_pair : ∀ i : Fin m, ¬ (Reach src (uN i) ∧ Reach (vN i) snk) := by
    intro i ⟨h1, h2⟩
    let Ri : Option (Fin n) → Option (Fin n) → Prop := fun x y => D x y ∨ (x = uN i ∧ y = vN i)
    have ha : Relation.ReflTransGen Ri src (uN i) := rtg_mono (fun _ _ h => Or.inl h) h1
    have hb : Relation.ReflTransGen Ri (uN i) (vN i) := Relation.ReflTransGen.single (Or.inr ⟨rfl, rfl⟩)
    have hc : Relation.ReflTransGen Ri (vN i) snk := rtg_mono (fun _ _ h => Or.inl h) h2
    exact hno_single i (ha.trans (hb.trans hc))

  have hadj_reach : ∀ i j : Fin m,
      G.Adj i j ↔
        (Reach src (uN i) ∧ Reach (vN i) (uN j) ∧ Reach (vN j) snk) ∨
        (Reach src (uN j) ∧ Reach (vN j) (uN i) ∧ Reach (vN i) snk) := by
    intro i j
    let Eij := F ∪ ({i, j} : Finset (Fin m)).image pos
    have halt_eq : ∀ x y, altStep M Eij x y ↔ D x y ∨ (x = uN i ∧ y = vN i) ∨ (x = uN j ∧ y = vN j) := by
      intro x y
      dsimp only [D]
      rw [haltStep_iff, haltStep_iff]
      constructor
      · rintro ⟨r, c, hrc, rfl, rfl⟩
        rcases Finset.mem_union.mp hrc with hF | hX
        · exact Or.inl ⟨r, c, hF, rfl, rfl⟩
        · simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hX
          rcases hX with ⟨k, rfl | rfl, hk⟩
          · have h1 := congrArg Prod.fst hk; have h2 := congrArg Prod.snd hk
            exact Or.inr (Or.inl ⟨congrArg rowNode h1.symm, congrArg colNode h2.symm⟩)
          · have h1 := congrArg Prod.fst hk; have h2 := congrArg Prod.snd hk
            exact Or.inr (Or.inr ⟨congrArg rowNode h1.symm, congrArg colNode h2.symm⟩)
      · rintro (⟨r, c, hF, hx, hy⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨r, c, Finset.mem_union_left _ hF, hx, hy⟩
        · exact ⟨(pos i).1, (pos i).2, Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨i, Finset.mem_insert_self _ _, rfl⟩), rfl, rfl⟩
        · exact ⟨(pos j).1, (pos j).2, Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩), rfl, rfl⟩
    constructor
    · intro hij
      have hpm := (hiff {i, j} Finset.card_le_two).mpr
        ⟨i, Finset.mem_insert_self _ _, j, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hij⟩
      have hreach := (pm_iff_altReach (hMF.trans Finset.subset_union_left) hM hMcard hr0 hc0).mp hpm
      have hreach' : Relation.ReflTransGen (fun x y => D x y ∨ (x = uN i ∧ y = vN i) ∨ (x = uN j ∧ y = vN j)) src snk :=
        rtg_mono (fun x y h => (halt_eq x y).mp h) hreach
      exact split_two_extra_edges hno_src_snk (hno_single i) (hno_single j) hreach'
    · intro hdisj
      let Rij : Option (Fin n) → Option (Fin n) → Prop :=
        fun x y => D x y ∨ (x = uN i ∧ y = vN i) ∨ (x = uN j ∧ y = vN j)
      have hreach' : Relation.ReflTransGen Rij src snk := by
        rcases hdisj with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · have a1 : Relation.ReflTransGen Rij src (uN i) := rtg_mono (fun _ _ h => Or.inl h) h1
          have a2 : Relation.ReflTransGen Rij (uN i) (vN i) := Relation.ReflTransGen.single (Or.inr (Or.inl ⟨rfl, rfl⟩))
          have a3 : Relation.ReflTransGen Rij (vN i) (uN j) := rtg_mono (fun _ _ h => Or.inl h) h2
          have a4 : Relation.ReflTransGen Rij (uN j) (vN j) := Relation.ReflTransGen.single (Or.inr (Or.inr ⟨rfl, rfl⟩))
          have a5 : Relation.ReflTransGen Rij (vN j) snk := rtg_mono (fun _ _ h => Or.inl h) h3
          exact a1.trans (a2.trans (a3.trans (a4.trans a5)))
        · have a1 : Relation.ReflTransGen Rij src (uN j) := rtg_mono (fun _ _ h => Or.inl h) h1
          have a2 : Relation.ReflTransGen Rij (uN j) (vN j) := Relation.ReflTransGen.single (Or.inr (Or.inr ⟨rfl, rfl⟩))
          have a3 : Relation.ReflTransGen Rij (vN j) (uN i) := rtg_mono (fun _ _ h => Or.inl h) h2
          have a4 : Relation.ReflTransGen Rij (uN i) (vN i) := Relation.ReflTransGen.single (Or.inr (Or.inl ⟨rfl, rfl⟩))
          have a5 : Relation.ReflTransGen Rij (vN i) snk := rtg_mono (fun _ _ h => Or.inl h) h3
          exact a1.trans (a2.trans (a3.trans (a4.trans a5)))
      have hreach : Relation.ReflTransGen (altStep M Eij) src snk :=
        rtg_mono (fun x y h => (halt_eq x y).mpr h) hreach'
      have hpm := (pm_iff_altReach (hMF.trans Finset.subset_union_left) hM hMcard hr0 hc0).mpr hreach
      rcases (hiff {i, j} Finset.card_le_two).mp hpm with ⟨a, ha, b, hb, hab⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (G.loopless.irrefl _ hab).elim
      · exact hab
      · exact hab.symm
      · exact (G.loopless.irrefl _ hab).elim

  let P_nodes : Finset (Option (Fin n)) := Finset.univ.filter (fun x => Reach src x)
  let S_nodes : Finset (Option (Fin n)) := Finset.univ.filter (fun x => Reach x snk)
  let side : Fin m → Bool := fun i => decide (uN i ∈ P_nodes)
  have hPS_disj : Disjoint P_nodes S_nodes := by
    rw [Finset.disjoint_left]
    intro x hxP hxS
    simp only [P_nodes, S_nodes, Finset.mem_filter, Finset.mem_univ, true_and] at hxP hxS
    exact hno_src_snk (hxP.trans hxS)

  have hside_props : ∀ i : Fin m,
      (side i = true → uN i ∈ P_nodes ∧ vN i ∉ P_nodes ∧ vN i ∉ S_nodes) ∧
      (side i = false → vN i ∈ S_nodes ∧ uN i ∉ P_nodes ∧ uN i ∉ S_nodes) := by
    intro i
    have hne : (Finset.univ.filter (fun j => G.Adj i j)).Nonempty :=
      Finset.card_pos.mp (by have := hdeg i; omega)
    rcases hne with ⟨j, hj⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hr := (hadj_reach i j).mp hj
    constructor
    · intro hs
      have huP : Reach src (uN i) := by
        have := of_decide_eq_true hs
        exact (Finset.mem_filter.mp this).2
      have hvnotS : ¬ Reach (vN i) snk := fun hvS => hno_single_pair i ⟨huP, hvS⟩

      rcases hr with ⟨_, hvij, hvjS⟩ | ⟨_, _, hviS⟩
      · have hvnotP : ¬ Reach src (vN i) := fun hvP =>
          hno_single_pair j ⟨hvP.trans hvij, hvjS⟩
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huP⟩,
               fun h => hvnotP (Finset.mem_filter.mp h).2,
               fun h => hvnotS (Finset.mem_filter.mp h).2⟩
      · exact (hvnotS hviS).elim
    · intro hs
      have hunotP : ¬ Reach src (uN i) := by
        have := of_decide_eq_false hs
        intro hu; exact this (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      rcases hr with ⟨huP, _, _⟩ | ⟨hujP, hvji, hviS⟩
      · exact (hunotP huP).elim
      · have hunotS : ¬ Reach (uN i) snk := fun huS =>
          hno_single_pair j ⟨hujP, hvji.trans huS⟩
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hviS⟩,
               fun h => hunotP (Finset.mem_filter.mp h).2,
               fun h => hunotS (Finset.mem_filter.mp h).2⟩
  have hadj_side : ∀ i j : Fin m, G.Adj i j → side i ≠ side j := by
    intro i j hij hEq
    rcases (hadj_reach i j).mp hij with ⟨hui, _, hvj⟩ | ⟨huj, _, hvi⟩
    · have hsi : side i = true := decide_eq_true (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hui⟩)
      have hsj : side j = true := hEq.symm.trans hsi
      exact ((hside_props j).1 hsj).2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩)
    · have hsj : side j = true := decide_eq_true (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huj⟩)
      have hsi : side i = true := hEq.trans hsj
      exact ((hside_props i).1 hsi).2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩)
  have hadj_tf_iff : ∀ i j : Fin m, side i = true → side j = false →
      (G.Adj i j ↔ Reach (vN i) (uN j)) := by
    intro i j hsi hsj
    rw [hadj_reach]
    have huiP : Reach src (uN i) := (Finset.mem_filter.mp ((hside_props i).1 hsi).1).2
    have hvjS : Reach (vN j) snk := (Finset.mem_filter.mp ((hside_props j).2 hsj).1).2
    have hujnotP : ¬ Reach src (uN j) := fun h => ((hside_props j).2 hsj).2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    constructor
    · rintro (⟨_, h, _⟩ | ⟨huj, _, _⟩)
      · exact h
      · exact (hujnotP huj).elim
    · intro h
      exact Or.inl ⟨huiP, h, hvjS⟩

  let Lset : Option (Fin n) → Finset (Fin m) := fun x =>
    Finset.univ.filter (fun i => side i = true ∧ Reach (vN i) x)
  let Rset : Option (Fin n) → Finset (Fin m) := fun x =>
    Finset.univ.filter (fun j => side j = false ∧ Reach x (uN j))

  have hmid_outside : ∀ x, (Lset x).Nonempty → (Rset x).Nonempty → x ∉ P_nodes ∧ x ∉ S_nodes := by
    intro x ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Lset, Rset, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    constructor
    · intro hxP
      have hxP' : Reach src x := (Finset.mem_filter.mp hxP).2
      exact ((hside_props j).2 hj.1).2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxP'.trans hj.2⟩)
    · intro hxS
      have hxS' : Reach x snk := (Finset.mem_filter.mp hxS).2
      exact ((hside_props i).1 hi.1).2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2.trans hxS'⟩)

  have hbiclique : ∀ x i j, i ∈ Lset x → j ∈ Rset x → G.Adj i j := by
    intro x i j hi hj
    simp only [Lset, Rset, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact (hadj_tf_iff i j hi.1 hj.1).mpr (hi.2.trans hj.2)

  have hLR_le1 : ∀ x, (Lset x).card ≤ 1 ∨ (Rset x).card ≤ 1 := by
    intro x
    by_contra hboth
    push_neg at hboth
    rcases Finset.exists_subset_card_eq (show 2 ≤ (Lset x).card by omega) with ⟨P2, hP2sub, hP2card⟩
    rcases Finset.card_eq_two.mp hP2card with ⟨i1, i2, hi12, rfl⟩
    have hRsub : Rset x ⊆ Finset.univ.filter (fun k => G.Adj i1 k ∧ G.Adj i2 k) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hbiclique x i1 k (hP2sub (by simp)) hk, hbiclique x i2 k (hP2sub (by simp)) hk⟩
    have hle1 := hc4 i1 i2 hi12
    have hge2 : 2 ≤ (Finset.univ.filter (fun k => G.Adj i1 k ∧ G.Adj i2 k)).card :=
      (show 2 ≤ (Rset x).card by omega).trans (Finset.card_le_card hRsub)
    omega

  have hL_mono : ∀ {x y}, Reach x y → Lset x ⊆ Lset y := by
    intro x y hxy i hi
    simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi.1, hi.2.trans hxy⟩
  have hR_anti : ∀ {x y}, Reach x y → Rset y ⊆ Rset x := by
    intro x y hxy j hj
    simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨hj.1, hxy.trans hj.2⟩

  have hvi_LR : ∀ i : Fin m, side i = true → Lset (vN i) = {i} ∧ 2 ≤ (Rset (vN i)).card := by
    intro i hsi
    have hN_eq : Finset.univ.filter (fun j => G.Adj i j) ⊆ Rset (vN i) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hsj : side j = false := by
        have hne := hadj_side i j hj
        rw [hsi] at hne; cases h : side j <;> simp_all
      simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hsj, (hadj_tf_iff i j hsi hsj).mp hj⟩
    have hRge2 : 2 ≤ (Rset (vN i)).card := (hdeg i).trans (Finset.card_le_card hN_eq)
    have hLle1 : (Lset (vN i)).card ≤ 1 := by
      rcases hLR_le1 (vN i) with h | h
      · exact h
      · omega
    have hiL : i ∈ Lset (vN i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi, Relation.ReflTransGen.refl⟩
    have hLeq1 : (Lset (vN i)).card = 1 := le_antisymm hLle1 (Finset.card_pos.mpr ⟨i, hiL⟩)
    rcases Finset.card_eq_one.mp hLeq1 with ⟨i', hi'⟩
    have hi_eq : i = i' := by rw [hi'] at hiL; exact Finset.mem_singleton.mp hiL
    subst hi_eq
    exact ⟨hi', hRge2⟩

  have huj_LR : ∀ j : Fin m, side j = false → Rset (uN j) = {j} ∧ 2 ≤ (Lset (uN j)).card := by
    intro j hsj
    have hN_eq : Finset.univ.filter (fun i => G.Adj j i) ⊆ Lset (uN j) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hsi : side i = true := by
        have hne := hadj_side j i hi
        rw [hsj] at hne; cases h : side i <;> simp_all
      simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hsi, (hadj_tf_iff i j hsi hsj).mp hi.symm⟩
    have hLge2 : 2 ≤ (Lset (uN j)).card := (hdeg j).trans (Finset.card_le_card hN_eq)
    have hRle1 : (Rset (uN j)).card ≤ 1 := by
      rcases hLR_le1 (uN j) with h | h
      · omega
      · exact h
    have hjR : j ∈ Rset (uN j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsj, Relation.ReflTransGen.refl⟩
    have hReq1 : (Rset (uN j)).card = 1 := le_antisymm hRle1 (Finset.card_pos.mpr ⟨j, hjR⟩)
    rcases Finset.card_eq_one.mp hReq1 with ⟨j', hj'⟩
    have hj_eq : j = j' := by rw [hj'] at hjR; exact Finset.mem_singleton.mp hjR
    subst hj_eq
    exact ⟨hj', hLge2⟩

  let B_nodes : Fin m → Finset (Option (Fin n)) := fun k =>
    if side k = true then
      Finset.univ.filter (fun x => Lset x = {k} ∧ (Rset x).Nonempty)
    else
      Finset.univ.filter (fun x => 2 ≤ (Lset x).card ∧ Rset x = {k})
  have hmem_Bt : ∀ k x, side k = true → (x ∈ B_nodes k ↔ Lset x = {k} ∧ (Rset x).Nonempty) := by
    intro k x h; simp [B_nodes, h]
  have hmem_Bf : ∀ k x, side k = false → (x ∈ B_nodes k ↔ 2 ≤ (Lset x).card ∧ Rset x = {k}) := by
    intro k x h; simp [B_nodes, h]

  have hB_disj_PS : ∀ k, Disjoint P_nodes (B_nodes k) ∧ Disjoint S_nodes (B_nodes k) := by
    intro k
    have hne_both : ∀ x ∈ B_nodes k, (Lset x).Nonempty ∧ (Rset x).Nonempty := by
      intro x hx
      cases hsk : side k with
      | true =>
        rw [hmem_Bt k x hsk] at hx
        exact ⟨by rw [hx.1]; exact Finset.singleton_nonempty k, hx.2⟩
      | false =>
        rw [hmem_Bf k x hsk] at hx
        exact ⟨Finset.card_pos.mp (by omega), by rw [hx.2]; exact Finset.singleton_nonempty k⟩
    exact ⟨Finset.disjoint_left.mpr (fun x hxP hxB => (hmid_outside x (hne_both x hxB).1 (hne_both x hxB).2).1 hxP),
           Finset.disjoint_left.mpr (fun x hxS hxB => (hmid_outside x (hne_both x hxB).1 (hne_both x hxB).2).2 hxS)⟩
  have hB_disj : ∀ i j : Fin m, i ≠ j → Disjoint (B_nodes i) (B_nodes j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    cases hsi : side i <;> cases hsj : side j
    · rw [hmem_Bf i x hsi] at hxi; rw [hmem_Bf j x hsj] at hxj
      exact hij (Finset.singleton_injective (hxi.2.symm.trans hxj.2))
    · rw [hmem_Bf i x hsi] at hxi; rw [hmem_Bt j x hsj] at hxj
      rw [hxj.1, Finset.card_singleton] at hxi; omega
    · rw [hmem_Bt i x hsi] at hxi; rw [hmem_Bf j x hsj] at hxj
      rw [hxi.1, Finset.card_singleton] at hxj; omega
    · rw [hmem_Bt i x hsi] at hxi; rw [hmem_Bt j x hsj] at hxj
      exact hij (Finset.singleton_injective (hxi.1.symm.trans hxj.1))

  have hattach_nodes : ∀ i : Fin m,
      if side i = true then uN i ∈ P_nodes ∧ vN i ∈ B_nodes i
      else uN i ∈ B_nodes i ∧ vN i ∈ S_nodes := by
    intro i
    cases hsi : side i with
    | true =>
      simp only [↓reduceIte]
      have hp := (hside_props i).1 hsi
      have hlr := hvi_LR i hsi
      exact ⟨hp.1, (hmem_Bt i (vN i) hsi).mpr ⟨hlr.1, Finset.card_pos.mp (by omega)⟩⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hp := (hside_props i).2 hsi
      have hlr := huj_LR i hsi
      exact ⟨(hmem_Bf i (uN i) hsi).mpr ⟨hlr.2, hlr.1⟩, hp.1⟩

  let V := Bool × Fin n
  let adj : V → V → Prop := fun x y =>
    (x.1 = false ∧ y.1 = true ∧ (x.2, y.2) ∈ F) ∨
    (x.1 = true ∧ y.1 = false ∧ (y.2, x.2) ∈ F)
  have hadj_symm : ∀ x y, adj x y → adj y x := by
    intro x y h
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h2, h1, h3⟩
    · exact Or.inl ⟨h2, h1, h3⟩
  let expandNode : Option (Fin n) → Finset V := fun u =>
    match u with
    | none => {(true, c0)}
    | some r =>
      match matchRow M r with
      | none => {(false, r)}
      | some c => {(false, r), (true, c)}
  let expandSet : Finset (Option (Fin n)) → Finset V := fun U => U.biUnion expandNode

  have hmem_expand_false : ∀ (u : Option (Fin n)) (r : Fin n),
      (false, r) ∈ expandNode u ↔ u = some r := by
    intro u r
    cases u with
    | none => simp [expandNode]
    | some r' =>
      simp only [expandNode]
      cases matchRow M r' with
      | none => simp [eq_comm]
      | some c => simp [eq_comm]
  have hmem_expand_true : ∀ (u : Option (Fin n)) (c : Fin n),
      (true, c) ∈ expandNode u ↔ u = colNode c := by
    intro u c
    cases u with
    | none =>
      simp only [expandNode, Finset.mem_singleton, Prod.mk.injEq, true_and]
      constructor
      · intro h; subst h; exact hcolNode_c0.symm
      · intro h; exact (hcolNode_none_iff c).mp h.symm
    | some r =>
      simp only [expandNode]
      cases hm : matchRow M r with
      | none =>
        simp only [Finset.mem_singleton, Prod.mk.injEq, Bool.true_eq_false, false_and, false_iff]
        intro h
        have hMc := (hcolNode_some_iff c r).mp h.symm
        have hmr := (matchRow_eq_some_iff hM r c).mpr hMc
        rw [hm] at hmr; cases hmr
      | some c' =>
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Bool.true_eq_false,
          false_and, true_and, false_or]
        have hMc' := (matchRow_eq_some_iff hM r c').mp hm
        constructor
        · intro h; rw [h]; exact ((hcolNode_some_iff c' r).mpr hMc').symm
        · intro h
          have hMc := (hcolNode_some_iff c r).mp h.symm
          exact (Prod.mk.inj (hM.fst_inj hMc hMc' rfl)).2
  have hmem_expandSet_false : ∀ (U : Finset (Option (Fin n))) (r : Fin n),
      (false, r) ∈ expandSet U ↔ rowNode r ∈ U := by
    intro U r
    simp only [expandSet, Finset.mem_biUnion, hmem_expand_false, rowNode]
    exact ⟨fun ⟨u, hu, heq⟩ => heq ▸ hu, fun h => ⟨some r, h, rfl⟩⟩
  have hmem_expandSet_true : ∀ (U : Finset (Option (Fin n))) (c : Fin n),
      (true, c) ∈ expandSet U ↔ colNode c ∈ U := by
    intro U c
    simp only [expandSet, Finset.mem_biUnion, hmem_expand_true]
    exact ⟨fun ⟨u, hu, heq⟩ => heq ▸ hu, fun h => ⟨colNode c, h, rfl⟩⟩

  have hexpand_disj : ∀ {U1 U2 : Finset (Option (Fin n))},
      Disjoint U1 U2 → Disjoint (expandSet U1) (expandSet U2) := by
    intro U1 U2 hdisj
    rw [Finset.disjoint_left]
    intro ⟨b, idx⟩ h1 h2
    cases b with
    | false =>
      rw [hmem_expandSet_false] at h1 h2
      exact Finset.disjoint_left.mp hdisj h1 h2
    | true =>
      rw [hmem_expandSet_true] at h1 h2
      exact Finset.disjoint_left.mp hdisj h1 h2

  have hexpand_match_closed : ∀ (U : Finset (Option (Fin n))) (e : Fin n × Fin n),
      e ∈ M → ((false, e.1) ∈ expandSet U ↔ (true, e.2) ∈ expandSet U) := by
    intro U ⟨r, c⟩ hrc
    rw [hmem_expandSet_false, hmem_expandSet_true, (hcolNode_some_iff c r).mpr hrc]

  have hD_to_adj : ∀ {U : Finset (Option (Fin n))} {u v : Option (Fin n)},
      u ∈ U → v ∈ U → D u v →
      ∀ x ∈ expandNode u, ∀ y ∈ expandNode v,
        Relation.ReflTransGen (fun a b => a ∈ expandSet U ∧ b ∈ expandSet U ∧ adj a b) x y := by
    intro U u v huU hvU huv x hx y hy

    have hintra : ∀ w ∈ U, ∀ a ∈ expandNode w, ∀ b ∈ expandNode w,
        Relation.ReflTransGen (fun p q => p ∈ expandSet U ∧ q ∈ expandSet U ∧ adj p q) a b := by
      intro w hwU a ha b hb
      cases w with
      | none =>
        simp only [expandNode, Finset.mem_singleton] at ha hb
        rw [ha, hb]
      | some r =>
        simp only [expandNode] at ha hb
        cases hm : matchRow M r with
        | none =>
          rw [hm] at ha hb
          simp only [Finset.mem_singleton] at ha hb
          rw [ha, hb]
        | some c =>
          rw [hm] at ha hb
          have hMc : (r, c) ∈ M := (matchRow_eq_some_iff hM r c).mp hm
          have hFc : (r, c) ∈ F := hMF hMc
          have hfa : (false, r) ∈ expandSet U := (hmem_expandSet_false U r).mpr hwU
          have htc : (true, c) ∈ expandSet U := (hmem_expandSet_true U c).mpr (by rw [(hcolNode_some_iff c r).mpr hMc]; exact hwU)
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.single ⟨hfa, htc, Or.inl ⟨rfl, rfl, hFc⟩⟩
          · exact Relation.ReflTransGen.single ⟨htc, hfa, Or.inr ⟨rfl, rfl, hFc⟩⟩
          · exact Relation.ReflTransGen.refl
    rcases (haltStep_iff F u v).mp huv with ⟨r, c, hFrc, rfl, rfl⟩
    have hr_in_u : (false, r) ∈ expandNode (rowNode r) := (hmem_expand_false (rowNode r) r).mpr rfl
    have hc_in_v : (true, c) ∈ expandNode (colNode c) := (hmem_expand_true (colNode c) c).mpr rfl
    have hr_in_U : (false, r) ∈ expandSet U := (hmem_expandSet_false U r).mpr huU
    have hc_in_U : (true, c) ∈ expandSet U := (hmem_expandSet_true U c).mpr hvU
    exact (hintra _ huU x hx (false, r) hr_in_u).trans
      ((Relation.ReflTransGen.single ⟨hr_in_U, hc_in_U, Or.inl ⟨rfl, rfl, hFrc⟩⟩).trans
        (hintra _ hvU (true, c) hc_in_v y hy))

  have hconn_symm : ∀ {U : Finset (Option (Fin n))} {a b : V},
      Relation.ReflTransGen (fun p q => p ∈ expandSet U ∧ q ∈ expandSet U ∧ adj p q) a b →
      Relation.ReflTransGen (fun p q => p ∈ expandSet U ∧ q ∈ expandSet U ∧ adj p q) b a := by
    intro U a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | @tail p q _ hpq ih =>
      exact (Relation.ReflTransGen.single ⟨hpq.2.1, hpq.1, hadj_symm p q hpq.2.2⟩).trans ih

  have hexpand_nonempty : ∀ u : Option (Fin n), (expandNode u).Nonempty := by
    intro u; cases u with
    | none => exact Finset.singleton_nonempty _
    | some r =>
      simp only [expandNode]
      cases matchRow M r with
      | none => exact Finset.singleton_nonempty _
      | some c => exact Finset.insert_nonempty _ _
  have hbranch_of_in_walks : ∀ (U : Finset (Option (Fin n))) (root : Option (Fin n)),
      root ∈ U →
      (∀ u ∈ U, Relation.ReflTransGen (fun a b => a ∈ U ∧ b ∈ U ∧ D a b) root u ∨
                Relation.ReflTransGen (fun a b => a ∈ U ∧ b ∈ U ∧ D a b) u root) →
      (expandSet U).Nonempty ∧
      (∀ e ∈ M, ((false, e.1) ∈ expandSet U ↔ (true, e.2) ∈ expandSet U)) ∧
      ∀ x ∈ expandSet U, ∀ y ∈ expandSet U,
        Relation.ReflTransGen (fun a b => a ∈ expandSet U ∧ b ∈ expandSet U ∧ adj a b) x y := by
    intro U root hrootU hwalks
    rcases hexpand_nonempty root with ⟨rV, hrV⟩
    have hrVU : rV ∈ expandSet U := Finset.mem_biUnion.mpr ⟨root, hrootU, hrV⟩

    have hwalk_conn : ∀ {u v : Option (Fin n)}, u ∈ U →
        Relation.ReflTransGen (fun a b => a ∈ U ∧ b ∈ U ∧ D a b) u v →
        ∀ x ∈ expandNode u, ∀ y ∈ expandNode v,
          Relation.ReflTransGen (fun a b => a ∈ expandSet U ∧ b ∈ expandSet U ∧ adj a b) x y := by
      intro u v huU hw
      induction hw with
      | refl =>
        intro x hx y hy

        cases u with
        | none =>
          simp only [expandNode, Finset.mem_singleton] at hx hy; rw [hx, hy]
        | some r =>
          simp only [expandNode] at hx hy
          cases hm : matchRow M r with
          | none =>
            rw [hm] at hx hy; simp only [Finset.mem_singleton] at hx hy; rw [hx, hy]
          | some c =>
            rw [hm] at hx hy
            have hMc := (matchRow_eq_some_iff hM r c).mp hm
            have hfa := (hmem_expandSet_false U r).mpr huU
            have htc := (hmem_expandSet_true U c).mpr (by rw [(hcolNode_some_iff c r).mpr hMc]; exact huU)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact Relation.ReflTransGen.refl
            · exact Relation.ReflTransGen.single ⟨hfa, htc, Or.inl ⟨rfl, rfl, hMF hMc⟩⟩
            · exact Relation.ReflTransGen.single ⟨htc, hfa, Or.inr ⟨rfl, rfl, hMF hMc⟩⟩
            · exact Relation.ReflTransGen.refl
      | @tail a b hab hstep ih =>
        intro x hx y hy
        rcases hexpand_nonempty a with ⟨z, hz⟩
        exact (ih x hx z hz).trans (hD_to_adj hstep.1 hstep.2.1 hstep.2.2 z hz y hy)
    refine ⟨⟨rV, hrVU⟩, hexpand_match_closed U, fun x hx y hy => ?_⟩
    rcases Finset.mem_biUnion.mp hx with ⟨ux, huxU, hxx⟩
    rcases Finset.mem_biUnion.mp hy with ⟨uy, huyU, hyy⟩
    have hrx : Relation.ReflTransGen (fun a b => a ∈ expandSet U ∧ b ∈ expandSet U ∧ adj a b) rV x := by
      rcases hwalks ux huxU with h1 | h2
      · exact hwalk_conn hrootU h1 rV hrV x hxx
      · exact hconn_symm (hwalk_conn huxU h2 x hxx rV hrV)
    have hry : Relation.ReflTransGen (fun a b => a ∈ expandSet U ∧ b ∈ expandSet U ∧ adj a b) rV y := by
      rcases hwalks uy huyU with h1 | h2
      · exact hwalk_conn hrootU h1 rV hrV y hyy
      · exact hconn_symm (hwalk_conn huyU h2 y hyy rV hrV)
    exact (hconn_symm hrx).trans hry

  have hinU_of_reach : ∀ (U : Finset (Option (Fin n))) (a b : Option (Fin n)),
      (∀ w, Reach a w → Reach w b → w ∈ U) → Reach a b →
      Relation.ReflTransGen (fun p q => p ∈ U ∧ q ∈ U ∧ D p q) a b := by
    intro U a b hmid hab

    have hgen : ∀ {x : Option (Fin n)}, Reach a x → Reach x b →
        Relation.ReflTransGen (fun p q => p ∈ U ∧ q ∈ U ∧ D p q) a x := by
      intro x hax hxb
      induction hax with
      | refl => exact Relation.ReflTransGen.refl
      | @tail p q hap hpq ih =>
        have hpb : Reach p b := (Relation.ReflTransGen.single hpq).trans hxb
        have hpU : p ∈ U := hmid p hap hpb
        have hqU : q ∈ U := hmid q (hap.tail hpq) hxb
        exact (ih hpb).tail ⟨hpU, hqU, hpq⟩
    exact hgen hab Relation.ReflTransGen.refl

  let P : Finset V := expandSet P_nodes
  let S : Finset V := expandSet S_nodes
  let B : Fin m → Finset V := fun k => expandSet (B_nodes k)
  have hbranchP : P.Nonempty ∧ (∀ e ∈ M, ((false, e.1) ∈ P ↔ (true, e.2) ∈ P)) ∧
      ∀ x ∈ P, ∀ y ∈ P, Relation.ReflTransGen (fun a b => a ∈ P ∧ b ∈ P ∧ adj a b) x y := by
    apply hbranch_of_in_walks P_nodes src (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩)
    intro u hu
    left
    have hsu : Reach src u := (Finset.mem_filter.mp hu).2
    exact hinU_of_reach P_nodes src u (fun w hsw _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsw⟩) hsu
  have hbranchS : S.Nonempty ∧ (∀ e ∈ M, ((false, e.1) ∈ S ↔ (true, e.2) ∈ S)) ∧
      ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ adj a b) x y := by
    apply hbranch_of_in_walks S_nodes snk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩)
    intro u hu
    right
    have hus : Reach u snk := (Finset.mem_filter.mp hu).2
    exact hinU_of_reach S_nodes u snk (fun w _ hws => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hws⟩) hus
  have hbranchB : ∀ k : Fin m, (B k).Nonempty ∧ (∀ e ∈ M, ((false, e.1) ∈ B k ↔ (true, e.2) ∈ B k)) ∧
      ∀ x ∈ B k, ∀ y ∈ B k, Relation.ReflTransGen (fun a b => a ∈ B k ∧ b ∈ B k ∧ adj a b) x y := by
    intro k
    cases hsk : side k with
    | true =>
      have hvB : vN k ∈ B_nodes k := by
        have := hattach_nodes k; simp only [hsk, ↓reduceIte] at this; exact this.2
      apply hbranch_of_in_walks (B_nodes k) (vN k) hvB
      intro u hu
      left
      rw [hmem_Bt k u hsk] at hu
      have hk_in_Lu : k ∈ Lset u := by rw [hu.1]; exact Finset.mem_singleton_self k
      have hvu : Reach (vN k) u := (Finset.mem_filter.mp hk_in_Lu).2.2
      exact hinU_of_reach (B_nodes k) (vN k) u (fun w hvw hwu => by
        rw [hmem_Bt k w hsk]
        have hLw_sub : Lset w ⊆ {k} := by rw [← hu.1]; exact hL_mono hwu
        have hk_Lw : k ∈ Lset w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsk, hvw⟩
        have hLw_eq : Lset w = {k} := Finset.Subset.antisymm hLw_sub (Finset.singleton_subset_iff.mpr hk_Lw)
        have hRw_ne : (Rset w).Nonempty := hu.2.mono (hR_anti hwu)
        exact ⟨hLw_eq, hRw_ne⟩) hvu
    | false =>
      have huB : uN k ∈ B_nodes k := by
        have := hattach_nodes k; simp only [hsk, Bool.false_eq_true, ↓reduceIte] at this; exact this.1
      apply hbranch_of_in_walks (B_nodes k) (uN k) huB
      intro u hu
      right
      rw [hmem_Bf k u hsk] at hu
      have hk_in_Ru : k ∈ Rset u := by rw [hu.2]; exact Finset.mem_singleton_self k
      have huu : Reach u (uN k) := (Finset.mem_filter.mp hk_in_Ru).2.2
      exact hinU_of_reach (B_nodes k) u (uN k) (fun w huw hwk => by
        rw [hmem_Bf k w hsk]
        have hLw_ge2 : 2 ≤ (Lset w).card := hu.1.trans (Finset.card_le_card (hL_mono huw))
        have hRw_le1 : (Rset w).card ≤ 1 := by
          rcases hLR_le1 w with h | h
          · omega
          · exact h
        have hk_Rw : k ∈ Rset w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsk, hwk⟩
        have hRw_eq1 : (Rset w).card = 1 := le_antisymm hRw_le1 (Finset.card_pos.mpr ⟨k, hk_Rw⟩)
        rcases Finset.card_eq_one.mp hRw_eq1 with ⟨k', hk'⟩
        have hkk' : k = k' := by rw [hk'] at hk_Rw; exact Finset.mem_singleton.mp hk_Rw
        subst hkk'
        exact ⟨hLw_ge2, hk'⟩) huu

  have hB_adj : ∀ i j : Fin m, G.Adj i j → side i ≠ side j ∧ ∃ x ∈ B i, ∃ y ∈ B j, adj x y := by
    intro i j hij
    have hne := hadj_side i j hij
    refine ⟨hne, ?_⟩

    have hdir : ∀ a b : Fin m, side a = true → side b = false → G.Adj a b →
        ∃ x ∈ B a, ∃ y ∈ B b, adj x y := by
      intro a b hsa hsb hab
      have hreach : Reach (vN a) (uN b) := (hadj_tf_iff a b hsa hsb).mp hab

      have hex_step : ∀ {z : Option (Fin n)}, Reach (vN a) z → Reach z (uN b) → 2 ≤ (Lset z).card →
          ∃ w1 w2 : Option (Fin n), w1 ∈ B_nodes a ∧ w2 ∈ B_nodes b ∧ D w1 w2 := by
        intro z h1
        induction h1 with
        | refl =>
          intro _ h2
          have h1 := (hvi_LR a hsa).1
          rw [h1, Finset.card_singleton] at h2; omega
        | @tail p q hp hpq ih =>
          intro hqb hq2
          have hpb : Reach p (uN b) := (Relation.ReflTransGen.single hpq).trans hqb
          by_cases hp2 : 2 ≤ (Lset p).card
          · exact ih hpb hp2
          ·

            have ha_Lp : a ∈ Lset p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsa, hp⟩
            have hb_Rp : b ∈ Rset p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsb, hpb⟩
            have hLp1 : (Lset p).card = 1 := le_antisymm (by omega) (Finset.card_pos.mpr ⟨a, ha_Lp⟩)
            rcases Finset.card_eq_one.mp hLp1 with ⟨a', ha'⟩
            have ha_eq : a = a' := by rw [ha'] at ha_Lp; exact Finset.mem_singleton.mp ha_Lp
            subst ha_eq
            have hp_Ba : p ∈ B_nodes a := by
              simp only [B_nodes, hsa, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨ha', ⟨b, hb_Rp⟩⟩
            have hb_Rq : b ∈ Rset q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsb, hqb⟩
            have hRq_le1 : (Rset q).card ≤ 1 := by
              rcases hLR_le1 q with h | h
              · omega
              · exact h
            have hRq1 : (Rset q).card = 1 := le_antisymm hRq_le1 (Finset.card_pos.mpr ⟨b, hb_Rq⟩)
            rcases Finset.card_eq_one.mp hRq1 with ⟨b', hb'⟩
            have hb_eq : b = b' := by rw [hb'] at hb_Rq; exact Finset.mem_singleton.mp hb_Rq
            subst hb_eq
            have hq_Bb : q ∈ B_nodes b := by
              simp only [B_nodes, hsb, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hq2, hb'⟩
            exact ⟨p, q, hp_Ba, hq_Bb, hpq⟩
      rcases hex_step hreach Relation.ReflTransGen.refl (huj_LR b hsb).2 with ⟨w1, w2, hw1, hw2, hD12⟩
      rcases (haltStep_iff F w1 w2).mp hD12 with ⟨r, c, hFrc, rfl, rfl⟩
      exact ⟨(false, r), (hmem_expandSet_false _ r).mpr hw1,
             (true, c), (hmem_expandSet_true _ c).mpr hw2, Or.inl ⟨rfl, rfl, hFrc⟩⟩
    cases hsi : side i <;> cases hsj : side j
    · rw [hsi, hsj] at hne; exact (hne rfl).elim
    · rcases hdir j i hsj hsi hij.symm with ⟨x, hx, y, hy, hxy⟩
      exact ⟨y, hy, x, hx, hadj_symm x y hxy⟩
    · exact hdir i j hsi hsj hij
    · rw [hsi, hsj] at hne; exact (hne rfl).elim

  refine ⟨M, hMF, hMcard, hM.1, hM.2, side, P, S, B,
    hbranchP, hbranchS, hexpand_disj hPS_disj,
    ⟨r0, hr0, (hmem_expandSet_false P_nodes r0).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩)⟩,
    ⟨c0, hc0, (hmem_expandSet_true S_nodes c0).mpr (by rw [hcolNode_c0]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩)⟩,
    fun k => ⟨hbranchB k, hexpand_disj (hB_disj_PS k).1, hexpand_disj (hB_disj_PS k).2⟩,
    fun i j hij => hexpand_disj (hB_disj i j hij),
    fun i => ?_,
    hB_adj⟩
  have ha := hattach_nodes i
  cases hsi : side i with
  | true =>
    simp only [hsi, ↓reduceIte] at ha ⊢
    exact ⟨(hmem_expandSet_false P_nodes _).mpr ha.1, (hmem_expandSet_true (B_nodes i) _).mpr ha.2⟩
  | false =>
    simp only [hsi, Bool.false_eq_true, ↓reduceIte] at ha ⊢
    exact ⟨(hmem_expandSet_false (B_nodes i) _).mpr ha.1, (hmem_expandSet_true S_nodes _).mpr ha.2⟩

lemma bridge_549 (d : ∀ P : Prop, Decidable P) :
    letI : ∀ P : Prop, Decidable P := d
    ∀ (m n : Nat) (G : SimpleGraph (Fin m)), 6 < m →
      (∀ i, 2 ≤ (Finset.univ.filter (fun j => G.Adj i j)).card) →
      (∀ i j k, G.Adj i j → G.Adj j k → ¬ G.Adj k i) →
      (∀ i j, i ≠ j → (Finset.univ.filter (fun k => G.Adj i k ∧ G.Adj j k)).card ≤ 1) →
      ∀ (pos : Fin m → Fin n × Fin n) (F : Finset (Fin n × Fin n)),
        Function.Injective pos → Disjoint F (Finset.univ.image pos) →
        (∀ X : Finset (Fin m), X.card ≤ 2 →
          ((∃ p : Equiv.Perm (Fin n), ∀ r, (r, p r) ∈ F ∪ X.image pos) ↔
           ∃ i ∈ X, ∃ j ∈ X, G.Adj i j)) →
        let V := Bool × Fin n
        let adj := fun (x y : V) =>
          (x.1 = false ∧ y.1 = true ∧ (x.2, y.2) ∈ F) ∨
          (x.1 = true ∧ y.1 = false ∧ (y.2, x.2) ∈ F)
        ∃ M : Finset (Fin n × Fin n), M ⊆ F ∧ M.card + 1 = n ∧
          (M.image Prod.fst).card = M.card ∧ (M.image Prod.snd).card = M.card ∧
          let branch := fun T : Finset V =>
            T.Nonempty ∧ (∀ e ∈ M, ((false, e.1) ∈ T ↔ (true, e.2) ∈ T)) ∧
            ∀ x ∈ T, ∀ y ∈ T, Relation.ReflTransGen
              (fun u v : V => u ∈ T ∧ v ∈ T ∧ adj u v) x y
          ∃ (side : Fin m → Bool) (P S : Finset V) (B : Fin m → Finset V),
            branch P ∧ branch S ∧ Disjoint P S ∧
            (∃ r : Fin n, r ∉ M.image Prod.fst ∧ (false, r) ∈ P) ∧
            (∃ c : Fin n, c ∉ M.image Prod.snd ∧ (true, c) ∈ S) ∧
            (∀ i, branch (B i) ∧ Disjoint P (B i) ∧ Disjoint S (B i)) ∧
            (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
            (∀ i, if side i = true then (false, (pos i).1) ∈ P ∧ (true, (pos i).2) ∈ B i
                  else (false, (pos i).1) ∈ B i ∧ (true, (pos i).2) ∈ S) ∧
            (∀ i j, G.Adj i j → side i ≠ side j ∧
              ∃ x ∈ B i, ∃ y ∈ B j, adj x y) := by
  intro m n G hm hdeg htri hc4 pos F _ _ hiff
  have hdeg' : ∀ i : Fin m, 2 ≤ (@Finset.filter (Fin m) (fun j => G.Adj i j) (fun j => d (G.Adj i j)) Finset.univ).card :=
    fun i => by
      have : (@Finset.filter (Fin m) (fun j => G.Adj i j) (fun j => d (G.Adj i j)) Finset.univ) =
             (@Finset.filter (Fin m) (fun j => G.Adj i j) (fun j => d (G.Adj i j)) Finset.univ) := rfl
      exact hdeg i
  have hc4' : ∀ i j : Fin m, i ≠ j →
      (@Finset.filter (Fin m) (fun k => G.Adj i k ∧ G.Adj j k)
        (fun k => @instDecidableAnd _ _ (d (G.Adj i k)) (d (G.Adj j k))) Finset.univ).card ≤ 1 := by
    intro i j hij
    have heq : (@Finset.filter (Fin m) (fun k => G.Adj i k ∧ G.Adj j k)
        (fun k => @instDecidableAnd _ _ (d (G.Adj i k)) (d (G.Adj j k))) Finset.univ) =
        (@Finset.filter (Fin m) (fun k => G.Adj i k ∧ G.Adj j k) (fun k => d _) Finset.univ) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [heq]; exact hc4 i j hij
  have hiff' : ∀ X : Finset (Fin m), X.card ≤ 2 →
      ((∃ p : Equiv.Perm (Fin n), ∀ r, (r, p r) ∈
        (letI : DecidableEq (Fin n × Fin n) :=
          fun a b => @instDecidableEqProd (Fin n) (Fin n) (instDecidableEqFin n) (instDecidableEqFin n) a b
         F ∪ X.image pos)) ↔
       ∃ i ∈ X, ∃ j ∈ X, G.Adj i j) := by
    intro X hX
    have heq : (letI : DecidableEq (Fin n × Fin n) :=
                  fun a b => @instDecidableEqProd (Fin n) (Fin n) (instDecidableEqFin n) (instDecidableEqFin n) a b
                F ∪ X.image pos) =
               (letI : DecidableEq (Fin n × Fin n) := fun x y => d (x = y); F ∪ X.image pos) := by
      ext e; simp only [Finset.mem_union, Finset.mem_image]
    simpa only [heq] using hiff X hX
  rcases @main_549_core m n G (fun i j => d (G.Adj i j)) hm hdeg' htri hc4' pos F hiff' with
    ⟨M, hMF, hMcard, hM1, hM2, side, P, S, B, hP, hS, hPS, hr0, hc0, hB, hBB, hAtt, hAdj⟩
  have himg1 : (@Finset.image (Fin n × Fin n) (Fin n) (fun x y => d (x = y)) Prod.fst M) =
               (@Finset.image (Fin n × Fin n) (Fin n) (instDecidableEqFin n) Prod.fst M) := by
    ext x; simp only [Finset.mem_image]
  have himg2 : (@Finset.image (Fin n × Fin n) (Fin n) (fun x y => d (x = y)) Prod.snd M) =
               (@Finset.image (Fin n × Fin n) (Fin n) (instDecidableEqFin n) Prod.snd M) := by
    ext x; simp only [Finset.mem_image]
  refine ⟨M, hMF, hMcard, by rw [himg1]; exact hM1, by rw [himg2]; exact hM2,
    side, P, S, B, hP, hS, hPS,
    by rcases hr0 with ⟨r, hr1, hr2⟩; exact ⟨r, by rw [himg1]; exact hr1, hr2⟩,
    by rcases hc0 with ⟨c, hc1, hc2⟩; exact ⟨c, by rw [himg2]; exact hc1, hc2⟩,
    hB, hBB, ?_, hAdj⟩
  intro i
  have ha := hAtt i
  have hdec : instDecidableEqBool (side i) true = d (side i = true) := Subsingleton.elim _ _
  rwa [← hdec]

end PEqualNP.Outside.L_pcx_550

namespace PEqualNP.Outside.L_pcx_550

open Finset

lemma card_reachable_le_edges_add_one {α : Type*} [DecidableEq α] :
    ∀ (k : Nat) (E : Finset (α × α)), E.card ≤ k →
      ∀ (U : Finset α) (u0 : α), u0 ∈ U →
        (∀ x ∈ U, Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) u0 x) →
        U.card ≤ E.card + 1 := by
  intro k
  induction k with
  | zero =>
    intro E hE U u0 _ hreach
    have hE0 : E = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hE0
    have hUsub : U ⊆ {u0} := by
      intro x hx
      have hr := hreach x hx
      cases hr with
      | refl => exact Finset.mem_singleton_self u0
      | tail _ hstep => simp at hstep
    calc U.card ≤ ({u0} : Finset α).card := Finset.card_le_card hUsub
      _ = 1 := Finset.card_singleton u0
      _ = (∅ : Finset (α × α)).card + 1 := by simp
  | succ k ih =>
    intro E hE U u0 hu0 hreach
    by_cases hE0 : E = ∅
    · subst hE0
      have hUsub : U ⊆ {u0} := by
        intro x hx
        cases hreach x hx with
        | refl => exact Finset.mem_singleton_self u0
        | tail _ hstep => simp at hstep
      calc U.card ≤ ({u0} : Finset α).card := Finset.card_le_card hUsub
        _ = 1 := Finset.card_singleton u0
        _ = (∅ : Finset (α × α)).card + 1 := by simp
    · rcases Finset.nonempty_iff_ne_empty.mpr hE0 with ⟨⟨a, b⟩, habE⟩
      let E' := E.erase (a, b)
      have hE'card : E'.card + 1 = E.card := by
        have := Finset.card_erase_add_one habE; exact this
      let R' : α → α → Prop := Relation.ReflTransGen (fun p q => (p, q) ∈ E' ∨ (q, p) ∈ E')
      have hR'_symm : ∀ {x y}, R' x y → R' y x := by
        intro x y h
        induction h with
        | refl => exact Relation.ReflTransGen.refl
        | @tail p q _ hpq ihp =>
          have hstep : R' q p := Relation.ReflTransGen.single hpq.symm
          exact hstep.trans ihp
      classical
      let U1 := U.filter (fun x => R' u0 x)
      let U2 := U.filter (fun x => ¬ R' u0 x)
      have hU_disj : Disjoint U1 U2 := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hU_union : U1 ∪ U2 = U := by
        ext x; simp only [U1, U2, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hx
          by_cases hr : R' u0 x
          · exact Or.inl ⟨hx, hr⟩
          · exact Or.inr ⟨hx, hr⟩
      have hU_sum : U1.card + U2.card = U.card := by
        rw [← Finset.card_union_of_disjoint hU_disj, hU_union]

      let E1 := E'.filter (fun e => R' u0 e.1)
      let E2 := E'.filter (fun e => ¬ R' u0 e.1)
      have hE_disj : Disjoint E1 E2 := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hE_union : E1 ∪ E2 = E' := by
        ext e; simp only [E1, E2, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro he
          by_cases hr : R' u0 e.1
          · exact Or.inl ⟨he, hr⟩
          · exact Or.inr ⟨he, hr⟩
      have hE_sum : E1.card + E2.card = E'.card := by
        rw [← Finset.card_union_of_disjoint hE_disj, hE_union]

      have hR'_to_E1 : ∀ {x y}, R' u0 x → R' x y →
          Relation.ReflTransGen (fun p q => (p, q) ∈ E1 ∨ (q, p) ∈ E1) x y := by
        intro x y hx hxy
        induction hxy with
        | refl => exact Relation.ReflTransGen.refl
        | @tail p q hxp hpq ihp =>
          have hup : R' u0 p := hx.trans hxp
          have huq : R' u0 q := hup.tail hpq
          refine ihp.tail ?_
          rcases hpq with h1 | h2
          · exact Or.inl (Finset.mem_filter.mpr ⟨h1, hup⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨h2, huq⟩)
      have hR'_to_E2 : ∀ {x y}, ¬ R' u0 x → R' x y →
          Relation.ReflTransGen (fun p q => (p, q) ∈ E2 ∨ (q, p) ∈ E2) x y := by
        intro x y hnx hxy
        induction hxy with
        | refl => exact Relation.ReflTransGen.refl
        | @tail p q hxp hpq ihp =>
          have hnup : ¬ R' u0 p := fun h => hnx (h.trans (hR'_symm hxp))
          have hnuq : ¬ R' u0 q := fun h => hnup (h.trans (Relation.ReflTransGen.single hpq.symm))
          refine ihp.tail ?_
          rcases hpq with h1 | h2
          · exact Or.inl (Finset.mem_filter.mpr ⟨h1, hnup⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨h2, hnuq⟩)

      have hu0_U1 : u0 ∈ U1 := Finset.mem_filter.mpr ⟨hu0, Relation.ReflTransGen.refl⟩
      have hU1_le : U1.card ≤ E1.card + 1 :=
        ih E1 (by omega) U1 u0 hu0_U1 (fun x hx =>
          hR'_to_E1 Relation.ReflTransGen.refl (Finset.mem_filter.mp hx).2)

      by_cases hU2e : U2 = ∅
      · have hU20 : U2.card = 0 := Finset.card_eq_zero.mpr hU2e
        omega
      ·

        have hsplit : ∀ {x}, Relation.ReflTransGen (fun p q => (p, q) ∈ E ∨ (q, p) ∈ E) u0 x →
            R' u0 x ∨ (R' u0 a ∧ R' b x) ∨ (R' u0 b ∧ R' a x) := by
          intro x hx
          induction hx with
          | refl => exact Or.inl Relation.ReflTransGen.refl
          | @tail p q _ hpq ihp =>
            by_cases hpeq : (p, q) = (a, b) ∨ (q, p) = (a, b)
            · rcases hpeq with h1 | h2
              · have hp : p = a := (Prod.mk.inj h1).1
                have hq : q = b := (Prod.mk.inj h1).2
                subst hp; subst hq
                rcases ihp with hA | ⟨hB1, _⟩ | ⟨hC1, hC2⟩
                · exact Or.inr (Or.inl ⟨hA, Relation.ReflTransGen.refl⟩)
                · exact Or.inr (Or.inl ⟨hB1, Relation.ReflTransGen.refl⟩)
                · exact Or.inl hC1
              · have hq : q = a := (Prod.mk.inj h2).1
                have hp : p = b := (Prod.mk.inj h2).2
                subst hp; subst hq
                rcases ihp with hA | ⟨hB1, hB2⟩ | ⟨hC1, _⟩
                · exact Or.inr (Or.inr ⟨hA, Relation.ReflTransGen.refl⟩)
                · exact Or.inl hB1
                · exact Or.inr (Or.inr ⟨hC1, Relation.ReflTransGen.refl⟩)
            · have hpq' : (p, q) ∈ E' ∨ (q, p) ∈ E' := by
                rcases hpq with h1 | h2
                · exact Or.inl (Finset.mem_erase.mpr ⟨fun h => hpeq (Or.inl h), h1⟩)
                · exact Or.inr (Finset.mem_erase.mpr ⟨fun h => hpeq (Or.inr h), h2⟩)
              rcases ihp with hA | ⟨hB1, hB2⟩ | ⟨hC1, hC2⟩
              · exact Or.inl (hA.tail hpq')
              · exact Or.inr (Or.inl ⟨hB1, hB2.tail hpq'⟩)
              · exact Or.inr (Or.inr ⟨hC1, hC2.tail hpq'⟩)
        rcases Finset.nonempty_iff_ne_empty.mpr hU2e with ⟨v0, hv0⟩
        have hv0_not : ¬ R' u0 v0 := (Finset.mem_filter.mp hv0).2
        have hU2_conn : ∀ x ∈ U2, R' v0 x := by
          intro x hx
          have hx_not : ¬ R' u0 x := (Finset.mem_filter.mp hx).2
          rcases hsplit (hreach v0 (Finset.mem_filter.mp hv0).1) with h0 | ⟨ha1, hb1⟩ | ⟨hb1, ha1⟩
          · exact (hv0_not h0).elim
          · rcases hsplit (hreach x (Finset.mem_filter.mp hx).1) with hx0 | ⟨_, hbx⟩ | ⟨hbu, _⟩
            · exact (hx_not hx0).elim
            · exact (hR'_symm hb1).trans hbx
            · exact (hv0_not (hbu.trans hb1)).elim
          · rcases hsplit (hreach x (Finset.mem_filter.mp hx).1) with hx0 | ⟨hau, _⟩ | ⟨_, hax⟩
            · exact (hx_not hx0).elim
            · exact (hv0_not (hau.trans ha1)).elim
            · exact (hR'_symm ha1).trans hax
        have hU2_le : U2.card ≤ E2.card + 1 :=
          ih E2 (by omega) U2 v0 hv0 (fun x hx => hR'_to_E2 hv0_not (hU2_conn x hx))
        omega

lemma ceil_div_le_of_le_mul {k d c : Nat} (hd : 0 < d) (h : k ≤ d * c) :
    (k + d - 1) / d ≤ c := by
  have hlt : k + d - 1 < d * (c + 1) := by
    have : d * (c + 1) = d * c + d := Nat.mul_succ d c
    omega
  have hdiv : (k + d - 1) / d < c + 1 := Nat.div_lt_of_lt_mul hlt
  omega

theorem main_550_lb
    (m n a b w : Nat) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hm : 6 < m) (ha : 0 < a) (hb : 0 < b)
    (hdeg : ∀ i : Fin m, 2 ≤ (Finset.univ.filter (fun j => G.Adj i j)).card)
    (htri : ∀ i j k : Fin m, G.Adj i j → G.Adj j k → ¬ G.Adj k i)
    (hc4 : ∀ i j : Fin m, i ≠ j → (Finset.univ.filter (fun k => G.Adj i k ∧ G.Adj j k)).card ≤ 1) :
    let edges := (Finset.univ.filter (fun e : Fin m × Fin m => e.1 < e.2 ∧ G.Adj e.1 e.2)).card
    (∃ (pos : Fin m → Fin n × Fin n) (F : Finset (Fin n × Fin n)),
      Function.Injective pos ∧ Disjoint F (Finset.univ.image pos) ∧ F.card ≤ w ∧
      (∀ r : Fin n, (Finset.univ.filter (fun i => (pos i).1 = r)).card ≤ a ∧
        (Finset.univ.filter (fun i => (pos i).2 = r)).card ≤ b) ∧
      ∀ X : Finset (Fin m),
        ((∃ p : Equiv.Perm (Fin n), ∀ r, (r, p r) ∈ F ∪ X.image pos) ↔
         ∃ i ∈ X, ∃ j ∈ X, G.Adj i j)) →
    ∃ side : Fin m → Bool, (∀ i j, G.Adj i j → side i ≠ side j) ∧
      let l := (Finset.univ.filter (fun i => side i = true)).card
      let h := (l + a - 1) / a + (m - l + b - 1) / b - 2
      m + 1 + h ≤ n ∧ n - 1 + edges + h ≤ w := by
  classical
  dsimp only
  set edges := (Finset.univ.filter (fun e : Fin m × Fin m => e.1 < e.2 ∧ G.Adj e.1 e.2)).card
  rintro ⟨pos, F, hpos_inj, hdisj_F, hFw, hcap, hiff_all⟩
  ·
    rcases main_549_core m n G hm hdeg htri hc4 pos F (fun X _ => hiff_all X) with
      ⟨M, hMF, hMcard, hM1, hM2, side, P, S, B, hP, hS, hPS, ⟨r0, hr0_not, hr0_P⟩,
       ⟨c0, hc0_not, hc0_S⟩, hB_all, hBB, hAtt, hAdj⟩
    have hM : IsMatching M := ⟨hM1, hM2⟩
    refine ⟨side, fun i j hij => (hAdj i j hij).1, ?_⟩
    set l := (Finset.univ.filter (fun i : Fin m => side i = true)).card
    set p_cnt := (l + a - 1) / a
    set q_cnt := (m - l + b - 1) / b
    set h := p_cnt + q_cnt - 2

    have hl_bounds : 1 ≤ l ∧ l + 1 ≤ m := by
      have h0ne : (Finset.univ.filter (fun j => G.Adj ⟨0, by omega⟩ j)).Nonempty :=
        Finset.card_pos.mp (by have := hdeg ⟨0, by omega⟩; omega)
      rcases h0ne with ⟨j0, hj0⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj0
      have hne := (hAdj ⟨0, by omega⟩ j0 hj0).1
      have hl_add : l + (Finset.univ.filter (fun i : Fin m => side i = false)).card = m := by
        have hdisj : Disjoint (Finset.univ.filter (fun i : Fin m => side i = true))
                              (Finset.univ.filter (fun i : Fin m => side i = false)) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
        have hunion : Finset.univ.filter (fun i : Fin m => side i = true) ∪
                      Finset.univ.filter (fun i : Fin m => side i = false) = Finset.univ := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          cases side i <;> simp
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      cases hs0 : side ⟨0, by omega⟩ <;> cases hsj : side j0
      · rw [hs0, hsj] at hne; exact (hne rfl).elim
      · have h1 : 1 ≤ l := Finset.card_pos.mpr ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsj⟩⟩
        have h2 : 1 ≤ (Finset.univ.filter (fun i : Fin m => side i = false)).card :=
          Finset.card_pos.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0⟩⟩
        omega
      · have h1 : 1 ≤ l := Finset.card_pos.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0⟩⟩
        have h2 : 1 ≤ (Finset.univ.filter (fun i : Fin m => side i = false)).card :=
          Finset.card_pos.mpr ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsj⟩⟩
        omega
      · rw [hs0, hsj] at hne; exact (hne rfl).elim
    have hp_pos : 1 ≤ p_cnt := Nat.div_pos (by omega) ha
    have hq_pos : 1 ≤ q_cnt := Nat.div_pos (by omega) hb

    let M_P := M.filter (fun e => (false, e.1) ∈ P)
    let M_S := M.filter (fun e => (false, e.1) ∈ S)
    let M_B : Fin m → Finset (Fin n × Fin n) := fun i => M.filter (fun e => (false, e.1) ∈ B i)

    have hr_other : ∀ r : Fin n, r ≠ r0 → r ∈ M.image Prod.fst := by
      intro r hne
      have huniv : insert r0 (M.image Prod.fst) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_insert_of_notMem hr0_not, hM1, Fintype.card_fin]; exact hMcard
      have hm' : r ∈ insert r0 (M.image Prod.fst) := by rw [huniv]; exact Finset.mem_univ r
      rcases Finset.mem_insert.mp hm' with rfl | h'
      · exact (hne rfl).elim
      · exact h'
    have hc_other : ∀ c : Fin n, c ≠ c0 → c ∈ M.image Prod.snd := by
      intro c hne
      have huniv : insert c0 (M.image Prod.snd) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_insert_of_notMem hc0_not, hM2, Fintype.card_fin]; exact hMcard
      have hm' : c ∈ insert c0 (M.image Prod.snd) := by rw [huniv]; exact Finset.mem_univ c
      rcases Finset.mem_insert.mp hm' with rfl | h'
      · exact (hne rfl).elim
      · exact h'

    have hMB_ge1 : ∀ i : Fin m, 1 ≤ (M_B i).card := by
      intro i
      rcases (hB_all i).1.1 with ⟨⟨bflag, idx⟩, hmem⟩
      cases bflag with
      | false =>
        have hne : idx ≠ r0 := fun heq => by
          subst heq
          exact Finset.disjoint_left.mp (hB_all i).2.1 hr0_P hmem
        rcases Finset.mem_image.mp (hr_other idx hne) with ⟨e, heM, he1⟩
        exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heM, he1.symm ▸ hmem⟩⟩
      | true =>
        have hne : idx ≠ c0 := fun heq => by
          subst heq
          exact Finset.disjoint_left.mp (hB_all i).2.2 hc0_S hmem
        rcases Finset.mem_image.mp (hc_other idx hne) with ⟨e, heM, he2⟩
        have hfmem : (false, e.1) ∈ B i := ((hB_all i).1.2.1 e heM).mpr (he2.symm ▸ hmem)
        exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heM, hfmem⟩⟩

    have hMP_ge : p_cnt - 1 ≤ M_P.card := by
      let R_P := Finset.univ.filter (fun r : Fin n => (false, r) ∈ P)
      have hRP_eq : R_P = insert r0 (M_P.image Prod.fst) := by
        ext r
        simp only [R_P, M_P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
        constructor
        · intro hrP
          by_cases heq : r = r0
          · exact Or.inl heq
          · right
            rcases Finset.mem_image.mp (hr_other r heq) with ⟨e, heM, he1⟩
            exact ⟨e, ⟨heM, he1.symm ▸ hrP⟩, he1⟩
        · rintro (rfl | ⟨e, ⟨_, heP⟩, rfl⟩)
          · exact hr0_P
          · exact heP
      have hr0_not_MP : r0 ∉ M_P.image Prod.fst := fun h =>
        hr0_not (Finset.image_subset_image (Finset.filter_subset _ M) h)
      have hRP_card : R_P.card = M_P.card + 1 := by
        rw [hRP_eq, Finset.card_insert_of_notMem hr0_not_MP, (hM.subset (Finset.filter_subset _ M)).1]

      have hl_le : l ≤ a * R_P.card := by
        let Lside := Finset.univ.filter (fun i : Fin m => side i = true)
        have hsub : Lside ⊆ R_P.biUnion (fun r => Finset.univ.filter (fun i : Fin m => (pos i).1 = r)) := by
          intro i hi
          have hsi : side i = true := (Finset.mem_filter.mp hi).2
          have ha_i := hAtt i
          simp only [hsi, ↓reduceIte] at ha_i
          exact Finset.mem_biUnion.mpr ⟨(pos i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_i.1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        calc l = Lside.card := rfl
          _ ≤ (R_P.biUnion (fun r => Finset.univ.filter (fun i : Fin m => (pos i).1 = r))).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ r ∈ R_P, (Finset.univ.filter (fun i : Fin m => (pos i).1 = r)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _r ∈ R_P, a := Finset.sum_le_sum (fun r _ => (hcap r).1)
          _ = R_P.card * a := by simp
          _ = a * R_P.card := Nat.mul_comm _ _
      have hp_le : p_cnt ≤ R_P.card := ceil_div_le_of_le_mul ha hl_le
      omega

    have hMS_ge : q_cnt - 1 ≤ M_S.card := by
      let C_S := Finset.univ.filter (fun c : Fin n => (true, c) ∈ S)
      have hCS_eq : C_S = insert c0 (M_S.image Prod.snd) := by
        ext c
        simp only [C_S, M_S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
        constructor
        · intro hcS
          by_cases heq : c = c0
          · exact Or.inl heq
          · right
            rcases Finset.mem_image.mp (hc_other c heq) with ⟨e, heM, he2⟩
            have hfS : (false, e.1) ∈ S := (hS.2.1 e heM).mpr (he2.symm ▸ hcS)
            exact ⟨e, ⟨heM, hfS⟩, he2⟩
        · rintro (rfl | ⟨e, ⟨heM, heS⟩, rfl⟩)
          · exact hc0_S
          · exact (hS.2.1 e heM).mp heS
      have hc0_not_MS : c0 ∉ M_S.image Prod.snd := fun h =>
        hc0_not (Finset.image_subset_image (Finset.filter_subset _ M) h)
      have hCS_card : C_S.card = M_S.card + 1 := by
        rw [hCS_eq, Finset.card_insert_of_notMem hc0_not_MS, (hM.subset (Finset.filter_subset _ M)).2]
      have hml_eq : m - l = (Finset.univ.filter (fun i : Fin m => side i = false)).card := by
        have hdisj : Disjoint (Finset.univ.filter (fun i : Fin m => side i = true))
                              (Finset.univ.filter (fun i : Fin m => side i = false)) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
        have hunion : Finset.univ.filter (fun i : Fin m => side i = true) ∪
                      Finset.univ.filter (fun i : Fin m => side i = false) = Finset.univ := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          cases side i <;> simp
        have hsum : l + (Finset.univ.filter (fun i : Fin m => side i = false)).card = m := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
        omega
      have hml_le : m - l ≤ b * C_S.card := by
        rw [hml_eq]
        let Rside := Finset.univ.filter (fun i : Fin m => side i = false)
        have hsub : Rside ⊆ C_S.biUnion (fun c => Finset.univ.filter (fun i : Fin m => (pos i).2 = c)) := by
          intro i hi
          have hsi : side i = false := (Finset.mem_filter.mp hi).2
          have ha_i := hAtt i
          simp only [hsi, Bool.false_eq_true, ↓reduceIte] at ha_i
          exact Finset.mem_biUnion.mpr ⟨(pos i).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_i.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        calc Rside.card ≤ (C_S.biUnion (fun c => Finset.univ.filter (fun i : Fin m => (pos i).2 = c))).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ c ∈ C_S, (Finset.univ.filter (fun i : Fin m => (pos i).2 = c)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _c ∈ C_S, b := Finset.sum_le_sum (fun c _ => (hcap c).2)
          _ = C_S.card * b := by simp
          _ = b * C_S.card := Nat.mul_comm _ _
      have hq_le : q_cnt ≤ C_S.card := ceil_div_le_of_le_mul hb hml_le
      omega

    let M_Ball := Finset.univ.biUnion M_B
    have hMBall_card : m ≤ M_Ball.card := by
      have hpw : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint M_B := by
        intro i _ j _ hij
        change Disjoint (M_B i) (M_B j)
        rw [Finset.disjoint_left]
        intro e hi hj
        exact Finset.disjoint_left.mp (hBB i j hij) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      rw [Finset.card_biUnion hpw]
      calc m = ∑ _i : Fin m, 1 := by simp
        _ ≤ ∑ i : Fin m, (M_B i).card := Finset.sum_le_sum (fun i _ => hMB_ge1 i)
    have hMP_MS_disj : Disjoint M_P M_S := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact Finset.disjoint_left.mp hPS (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hMPS_MB_disj : Disjoint (M_P ∪ M_S) M_Ball := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases Finset.mem_biUnion.mp h2 with ⟨i, _, hi⟩
      rcases Finset.mem_union.mp h1 with hP' | hS'
      · exact Finset.disjoint_left.mp (hB_all i).2.1 (Finset.mem_filter.mp hP').2 (Finset.mem_filter.mp hi).2
      · exact Finset.disjoint_left.mp (hB_all i).2.2 (Finset.mem_filter.mp hS').2 (Finset.mem_filter.mp hi).2
    have hM_sub : (M_P ∪ M_S) ∪ M_Ball ⊆ M := by
      apply Finset.union_subset (Finset.union_subset (Finset.filter_subset _ M) (Finset.filter_subset _ M))
      intro e he; rcases Finset.mem_biUnion.mp he with ⟨i, _, hi⟩; exact (Finset.mem_filter.mp hi).1
    have hM_bound : M_P.card + M_S.card + M_Ball.card ≤ M.card := by
      rw [← Finset.card_union_of_disjoint hMP_MS_disj, ← Finset.card_union_of_disjoint hMPS_MB_disj]
      exact Finset.card_le_card hM_sub
    have hn_bound : m + 1 + h ≤ n := by omega

    let nodeOfV : Bool × Fin n → Option (Fin n) := fun x =>
      if x.1 = false then some x.2 else matchCol M x.2
    have hnodeOfV_match : ∀ e ∈ M, nodeOfV (false, e.1) = nodeOfV (true, e.2) := by
      intro ⟨r, c⟩ hrc
      simp only [nodeOfV, ↓reduceIte, Bool.true_eq_false]
      exact ((matchCol_eq_some_iff hM c r).mpr hrc).symm

    let F_P := (F \ M).filter (fun e => (false, e.1) ∈ P ∧ (true, e.2) ∈ P)
    let F_S := (F \ M).filter (fun e => (false, e.1) ∈ S ∧ (true, e.2) ∈ S)
    have hbranch_edge_lb : ∀ (T : Finset (Bool × Fin n)) (v0 : Bool × Fin n),
        v0 ∈ T →
        (∀ x ∈ T, ∀ y ∈ T, Relation.ReflTransGen
          (fun u v : Bool × Fin n => u ∈ T ∧ v ∈ T ∧
            ((u.1 = false ∧ v.1 = true ∧ (u.2, v.2) ∈ F) ∨
             (u.1 = true ∧ v.1 = false ∧ (v.2, u.2) ∈ F))) x y) →
        (T.image nodeOfV).card - 1 ≤
          ((F \ M).filter (fun e => (false, e.1) ∈ T ∧ (true, e.2) ∈ T)).card := by
      intro T v0 hv0 hconn
      let FT := (F \ M).filter (fun e => (false, e.1) ∈ T ∧ (true, e.2) ∈ T)
      let ET : Finset (Option (Fin n) × Option (Fin n)) :=
        FT.image (fun e => (nodeOfV (false, e.1), nodeOfV (true, e.2)))
      have hreach_walk : ∀ {x y : Bool × Fin n},
          Relation.ReflTransGen
            (fun u v : Bool × Fin n => u ∈ T ∧ v ∈ T ∧
              ((u.1 = false ∧ v.1 = true ∧ (u.2, v.2) ∈ F) ∨
               (u.1 = true ∧ v.1 = false ∧ (v.2, u.2) ∈ F))) x y →
          Relation.ReflTransGen (fun p q => (p, q) ∈ ET ∨ (q, p) ∈ ET) (nodeOfV x) (nodeOfV y) := by
        intro x y hw
        induction hw with
        | refl => exact Relation.ReflTransGen.refl
        | @tail a b _ hab ih =>
          rcases hab with ⟨haT, hbT, ⟨ha1, hb1, hFab⟩ | ⟨ha1, hb1, hFba⟩⟩
          · have ha_eq : a = (false, a.2) := Prod.ext ha1 rfl
            have hb_eq : b = (true, b.2) := Prod.ext hb1 rfl
            by_cases hMab : (a.2, b.2) ∈ M
            · have heq : nodeOfV a = nodeOfV b := by
                rw [ha_eq, hb_eq]; exact hnodeOfV_match (a.2, b.2) hMab
              rwa [← heq]
            · refine ih.tail (Or.inl ?_)
              rw [ha_eq, hb_eq]
              exact Finset.mem_image.mpr ⟨(a.2, b.2),
                Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hFab, hMab⟩, ha_eq ▸ haT, hb_eq ▸ hbT⟩, rfl⟩
          · have ha_eq : a = (true, a.2) := Prod.ext ha1 rfl
            have hb_eq : b = (false, b.2) := Prod.ext hb1 rfl
            by_cases hMba : (b.2, a.2) ∈ M
            · have heq : nodeOfV a = nodeOfV b := by
                rw [ha_eq, hb_eq]; exact (hnodeOfV_match (b.2, a.2) hMba).symm
              rwa [← heq]
            · refine ih.tail (Or.inr ?_)
              rw [ha_eq, hb_eq]
              exact Finset.mem_image.mpr ⟨(b.2, a.2),
                Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hFba, hMba⟩, hb_eq ▸ hbT, ha_eq ▸ haT⟩, rfl⟩
      have hreach_node : ∀ u ∈ T.image nodeOfV,
          Relation.ReflTransGen (fun x y => (x, y) ∈ ET ∨ (y, x) ∈ ET) (nodeOfV v0) u := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨y, hyT, rfl⟩
        exact hreach_walk (hconn v0 hv0 y hyT)
      have hcard := card_reachable_le_edges_add_one ET.card ET (le_refl _) (T.image nodeOfV)
        (nodeOfV v0) (Finset.mem_image.mpr ⟨v0, hv0, rfl⟩) hreach_node
      have hET_le : ET.card ≤ FT.card := Finset.card_image_le
      change (T.image nodeOfV).card - 1 ≤ FT.card
      omega

    have hFP_ge : M_P.card ≤ F_P.card := by
      have h1 := hbranch_edge_lb P (false, r0) hr0_P hP.2.2
      have hsub : (insert r0 (M_P.image Prod.fst)).image some ⊆ P.image nodeOfV := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
        rcases Finset.mem_insert.mp hr with hreq | hrM
        · rw [hreq]; exact Finset.mem_image.mpr ⟨(false, r0), hr0_P, rfl⟩
        · rcases Finset.mem_image.mp hrM with ⟨e, he, rfl⟩
          exact Finset.mem_image.mpr ⟨(false, e.1), (Finset.mem_filter.mp he).2, rfl⟩
      have hr0_not_MP : r0 ∉ M_P.image Prod.fst := fun h =>
        hr0_not (Finset.image_subset_image (Finset.filter_subset _ M) h)
      have hcard_ge : M_P.card + 1 ≤ (P.image nodeOfV).card := by
        calc M_P.card + 1 = (M_P.image Prod.fst).card + 1 := by rw [(hM.subset (Finset.filter_subset _ M)).1]
          _ = (insert r0 (M_P.image Prod.fst)).card := (Finset.card_insert_of_notMem hr0_not_MP).symm
          _ = ((insert r0 (M_P.image Prod.fst)).image some).card :=
              (Finset.card_image_of_injective _ (Option.some_injective (Fin n))).symm
          _ ≤ (P.image nodeOfV).card := Finset.card_le_card hsub
      change (P.image nodeOfV).card - 1 ≤ F_P.card at h1
      omega

    have hFS_ge : M_S.card ≤ F_S.card := by
      have h1 := hbranch_edge_lb S (true, c0) hc0_S hS.2.2
      have hsub : insert none ((M_S.image Prod.fst).image some) ⊆ S.image nodeOfV := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huM
        · exact Finset.mem_image.mpr ⟨(true, c0), hc0_S, by
            simp only [nodeOfV, Bool.true_eq_false, ↓reduceIte]
            exact (matchCol_eq_none_iff hM c0).mpr hc0_not⟩
        · rcases Finset.mem_image.mp huM with ⟨r, hr, rfl⟩
          rcases Finset.mem_image.mp hr with ⟨e, he, rfl⟩
          exact Finset.mem_image.mpr ⟨(false, e.1), (Finset.mem_filter.mp he).2, rfl⟩
      have hnone_not : (none : Option (Fin n)) ∉ (M_S.image Prod.fst).image some := by
        simp
      have hcard_ge : M_S.card + 1 ≤ (S.image nodeOfV).card := by
        calc M_S.card + 1 = (M_S.image Prod.fst).card + 1 := by rw [(hM.subset (Finset.filter_subset _ M)).1]
          _ = ((M_S.image Prod.fst).image some).card + 1 := by
              rw [Finset.card_image_of_injective _ (Option.some_injective (Fin n))]
          _ = (insert none ((M_S.image Prod.fst).image some)).card :=
              (Finset.card_insert_of_notMem hnone_not).symm
          _ ≤ (S.image nodeOfV).card := Finset.card_le_card hsub
      change (S.image nodeOfV).card - 1 ≤ F_S.card at h1
      omega

    let F_cross := (F \ M).filter (fun e => ∃ i j : Fin m, i ≠ j ∧ (false, e.1) ∈ B i ∧ (true, e.2) ∈ B j)
    have hFcross_ge : edges ≤ F_cross.card := by
      let Eset := Finset.univ.filter (fun e : Fin m × Fin m => e.1 < e.2 ∧ G.Adj e.1 e.2)

      have hwit : ∀ e ∈ Eset, ∃ fc ∈ F_cross,
          ((false, fc.1) ∈ B e.1 ∧ (true, fc.2) ∈ B e.2) ∨
          ((false, fc.1) ∈ B e.2 ∧ (true, fc.2) ∈ B e.1) := by
        intro ⟨i, j⟩ hij
        simp only [Eset, Finset.mem_filter, Finset.mem_univ, true_and] at hij
        rcases (hAdj i j hij.2).2 with ⟨x, hx, y, hy, ⟨hx1, hy1, hFxy⟩ | ⟨hx1, hy1, hFyx⟩⟩
        · have hx_eq : x = (false, x.2) := Prod.ext hx1 rfl
          have hy_eq : y = (true, y.2) := Prod.ext hy1 rfl
          have hnotM : (x.2, y.2) ∉ M := fun hMxy => by
            have hmem := ((hB_all i).1.2.1 (x.2, y.2) hMxy).mp (hx_eq ▸ hx)
            exact Finset.disjoint_left.mp (hBB i j (ne_of_lt hij.1)) hmem (hy_eq ▸ hy)
          refine ⟨(x.2, y.2), Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hFxy, hnotM⟩,
            i, j, ne_of_lt hij.1, hx_eq ▸ hx, hy_eq ▸ hy⟩, Or.inl ⟨hx_eq ▸ hx, hy_eq ▸ hy⟩⟩
        · have hx_eq : x = (true, x.2) := Prod.ext hx1 rfl
          have hy_eq : y = (false, y.2) := Prod.ext hy1 rfl
          have hnotM : (y.2, x.2) ∉ M := fun hMyx => by
            have hmem := ((hB_all j).1.2.1 (y.2, x.2) hMyx).mp (hy_eq ▸ hy)
            exact Finset.disjoint_left.mp (hBB j i (ne_of_gt hij.1)) hmem (hx_eq ▸ hx)
          refine ⟨(y.2, x.2), Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hFyx, hnotM⟩,
            j, i, ne_of_gt hij.1, hy_eq ▸ hy, hx_eq ▸ hx⟩, Or.inr ⟨hy_eq ▸ hy, hx_eq ▸ hx⟩⟩
      let pick : Fin m × Fin m → Fin n × Fin n := fun e =>
        if he : e ∈ Eset then Classical.choose (hwit e he) else (r0, c0)
      have hpick_sub : Eset.image pick ⊆ F_cross := by
        intro fc hfc
        rcases Finset.mem_image.mp hfc with ⟨e, he, rfl⟩
        simp only [pick, he, ↓reduceDIte]
        exact (Classical.choose_spec (hwit e he)).1
      have hpick_inj : Set.InjOn pick (Eset : Set (Fin m × Fin m)) := by
        intro e1 h1 e2 h2 heq
        rw [Finset.mem_coe] at h1 h2
        simp only [pick, h1, h2, ↓reduceDIte] at heq
        have hs1 := (Classical.choose_spec (hwit e1 h1)).2
        have hs2 := (Classical.choose_spec (hwit e2 h2)).2
        rw [heq] at hs1
        have hlt1 : e1.1 < e1.2 := (Finset.mem_filter.mp h1).2.1
        have hlt2 : e2.1 < e2.2 := (Finset.mem_filter.mp h2).2.1
        have uniqB : ∀ {a b : Fin m} {v : Bool × Fin n}, v ∈ B a → v ∈ B b → a = b := by
          intro a b v hva hvb
          by_contra hne
          exact Finset.disjoint_left.mp (hBB a b hne) hva hvb
        rcases hs1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases hs2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
        · exact Prod.ext (uniqB ha1 ha2) (uniqB hb1 hb2)
        · have h12 := uniqB ha1 ha2; have h21 := uniqB hb1 hb2
          have : e1.1 < e1.1 :=
            calc e1.1 < e1.2 := hlt1
              _ = e2.1 := h21
              _ < e2.2 := hlt2
              _ = e1.1 := h12.symm
          exact (lt_irrefl _ this).elim
        · have h12 := uniqB ha1 ha2; have h21 := uniqB hb1 hb2
          have : e1.1 < e1.1 :=
            calc e1.1 < e1.2 := hlt1
              _ = e2.1 := h12
              _ < e2.2 := hlt2
              _ = e1.1 := h21.symm
          exact (lt_irrefl _ this).elim
        · exact Prod.ext (uniqB hb1 hb2) (uniqB ha1 ha2)
      calc edges = Eset.card := rfl
        _ = (Eset.image pick).card := (Finset.card_image_of_injOn hpick_inj).symm
        _ ≤ F_cross.card := Finset.card_le_card hpick_sub

    have hFP_FS_disj : Disjoint F_P F_S := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact Finset.disjoint_left.mp hPS (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    have hFPS_Fc_disj : Disjoint (F_P ∪ F_S) F_cross := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases (Finset.mem_filter.mp h2).2 with ⟨i, _, _, hi, _⟩
      rcases Finset.mem_union.mp h1 with hP' | hS'
      · exact Finset.disjoint_left.mp (hB_all i).2.1 (Finset.mem_filter.mp hP').2.1 hi
      · exact Finset.disjoint_left.mp (hB_all i).2.2 (Finset.mem_filter.mp hS').2.1 hi
    have hM_rest_disj : Disjoint M ((F_P ∪ F_S) ∪ F_cross) := by
      rw [Finset.disjoint_left]; intro e heM hrest
      rcases Finset.mem_union.mp hrest with hPS' | hc'
      · rcases Finset.mem_union.mp hPS' with hP' | hS'
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hP').1).2 heM
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hS').1).2 heM
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc').1).2 heM
    have hall_sub_F : M ∪ ((F_P ∪ F_S) ∪ F_cross) ⊆ F := by
      refine Finset.union_subset hMF (Finset.union_subset (Finset.union_subset ?_ ?_) ?_)
      · intro e he; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1
      · intro e he; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1
      · intro e he; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1
    have hF_sum : M.card + F_P.card + F_S.card + F_cross.card ≤ F.card := by
      have hcard_u : (M ∪ ((F_P ∪ F_S) ∪ F_cross)).card = M.card + (F_P.card + F_S.card + F_cross.card) := by
        rw [Finset.card_union_of_disjoint hM_rest_disj,
            Finset.card_union_of_disjoint hFPS_Fc_disj,
            Finset.card_union_of_disjoint hFP_FS_disj]
      have hle := Finset.card_le_card hall_sub_F
      omega
    exact ⟨hn_bound, by change n - 1 + edges + h ≤ w; omega⟩

theorem main_550_ub
    (m n a b w : Nat) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hm : 6 < m) (ha : 0 < a) (hb : 0 < b)
    (hdeg : ∀ i : Fin m, 2 ≤ (Finset.univ.filter (fun j => G.Adj i j)).card) :
    let edges := (Finset.univ.filter (fun e : Fin m × Fin m => e.1 < e.2 ∧ G.Adj e.1 e.2)).card
    (∃ side : Fin m → Bool, (∀ i j, G.Adj i j → side i ≠ side j) ∧
      let l := (Finset.univ.filter (fun i => side i = true)).card
      let h := (l + a - 1) / a + (m - l + b - 1) / b - 2
      m + 1 + h ≤ n ∧ n - 1 + edges + h ≤ w) →
    ∃ (pos : Fin m → Fin n × Fin n) (F : Finset (Fin n × Fin n)),
      Function.Injective pos ∧ Disjoint F (Finset.univ.image pos) ∧ F.card ≤ w ∧
      (∀ r : Fin n, (Finset.univ.filter (fun i => (pos i).1 = r)).card ≤ a ∧
        (Finset.univ.filter (fun i => (pos i).2 = r)).card ≤ b) ∧
      ∀ X : Finset (Fin m),
        ((∃ p : Equiv.Perm (Fin n), ∀ r, (r, p r) ∈ F ∪ X.image pos) ↔
         ∃ i ∈ X, ∃ j ∈ X, G.Adj i j) := by
  classical
  dsimp only
  set edges := (Finset.univ.filter (fun e : Fin m × Fin m => e.1 < e.2 ∧ G.Adj e.1 e.2)).card
  rintro ⟨side, hside_bip, hn_ge, hw_ge⟩
  ·
    set l := (Finset.univ.filter (fun i : Fin m => side i = true)).card
    set p_cnt := (l + a - 1) / a
    set q_cnt := (m - l + b - 1) / b
    set h := p_cnt + q_cnt - 2

    have hl_add : l + (Finset.univ.filter (fun i : Fin m => side i = false)).card = m := by
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin m => side i = true))
                            (Finset.univ.filter (fun i : Fin m => side i = false)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
      have hunion : Finset.univ.filter (fun i : Fin m => side i = true) ∪
                    Finset.univ.filter (fun i : Fin m => side i = false) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases side i <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hl_bounds : 1 ≤ l ∧ l + 1 ≤ m := by
      have h0ne : (Finset.univ.filter (fun j => G.Adj ⟨0, by omega⟩ j)).Nonempty :=
        Finset.card_pos.mp (by have := hdeg ⟨0, by omega⟩; omega)
      rcases h0ne with ⟨j0, hj0⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj0
      have hne := hside_bip ⟨0, by omega⟩ j0 hj0
      cases hs0 : side ⟨0, by omega⟩ <;> cases hsj : side j0
      · rw [hs0, hsj] at hne; exact (hne rfl).elim
      · exact ⟨Finset.card_pos.mpr ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsj⟩⟩,
               by have : 1 ≤ (Finset.univ.filter (fun i : Fin m => side i = false)).card :=
                    Finset.card_pos.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0⟩⟩
                  omega⟩
      · exact ⟨Finset.card_pos.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0⟩⟩,
               by have : 1 ≤ (Finset.univ.filter (fun i : Fin m => side i = false)).card :=
                    Finset.card_pos.mpr ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsj⟩⟩
                  omega⟩
      · rw [hs0, hsj] at hne; exact (hne rfl).elim
    have hp_pos : 1 ≤ p_cnt := Nat.div_pos (by omega) ha
    have hq_pos : 1 ≤ q_cnt := Nat.div_pos (by omega) hb
    have hn_pos : 0 < n := by omega

    let L_list : List (Fin m) := (Finset.univ.filter (fun i : Fin m => side i = true)).toList
    let R_list : List (Fin m) := (Finset.univ.filter (fun i : Fin m => side i = false)).toList
    have hL_len : L_list.length = l := Finset.length_toList _
    have hR_len : R_list.length = m - l := by
      change (Finset.univ.filter (fun i : Fin m => side i = false)).toList.length = m - l
      rw [Finset.length_toList]
      omega
    have hL_nd : L_list.Nodup := Finset.nodup_toList _
    have hR_nd : R_list.Nodup := Finset.nodup_toList _

    let r0 : Fin n := ⟨n - 1, by omega⟩

    let P_row : Nat → Fin n := fun t =>
      if ht : t = 0 then r0
      else if ht2 : m + (t - 1) < n then ⟨m + (t - 1), ht2⟩ else r0
    let S_col : Nat → Fin n := fun t =>
      if ht : t = 0 then r0
      else if ht2 : m + (p_cnt - 1) + (t - 1) < n then ⟨m + (p_cnt - 1) + (t - 1), ht2⟩ else r0

    have hdiv_L : ∀ idx < l, idx / a < p_cnt := by
      intro idx hidx
      have h1 : idx + 1 ≤ l := hidx
      have h2 : (idx / a + 1) * a ≤ idx + a := by
        have := Nat.div_add_mod idx a
        have := Nat.mod_lt idx ha
        rw [Nat.add_mul, Nat.one_mul, mul_comm]; omega
      have h3 : (idx / a + 1) * a ≤ l + a - 1 := by omega
      have h4 : idx / a + 1 ≤ (l + a - 1) / a := (Nat.le_div_iff_mul_le ha).mpr h3
      exact Nat.lt_of_succ_le h4
    have hdiv_R : ∀ idx < m - l, idx / b < q_cnt := by
      intro idx hidx
      have h2 : (idx / b + 1) * b ≤ idx + b := by
        have := Nat.div_add_mod idx b
        have := Nat.mod_lt idx hb
        rw [Nat.add_mul, Nat.one_mul, mul_comm]; omega
      have h3 : (idx / b + 1) * b ≤ m - l + b - 1 := by omega
      have h4 : idx / b + 1 ≤ (m - l + b - 1) / b := (Nat.le_div_iff_mul_le hb).mpr h3
      exact Nat.lt_of_succ_le h4

    have hP_row_val : ∀ t < p_cnt,
        (t = 0 → P_row t = r0) ∧
        (0 < t → (P_row t).val = m + (t - 1)) := by
      intro t ht
      constructor
      · intro h0; simp [P_row, h0]
      · intro hpos
        have hne : t ≠ 0 := by omega
        have hlt : m + (t - 1) < n := by omega
        simp [P_row, hne, hlt]
    have hS_col_val : ∀ t < q_cnt,
        (t = 0 → S_col t = r0) ∧
        (0 < t → (S_col t).val = m + (p_cnt - 1) + (t - 1)) := by
      intro t ht
      constructor
      · intro h0; simp [S_col, h0]
      · intro hpos
        have hne : t ≠ 0 := by omega
        have hlt : m + (p_cnt - 1) + (t - 1) < n := by omega
        simp [S_col, hne, hlt]
    have hP_row_ge_m : ∀ t < p_cnt, m ≤ (P_row t).val := by
      intro t ht
      by_cases h0 : t = 0
      · rw [(hP_row_val t ht).1 h0]; dsimp only [r0]; omega
      · rw [(hP_row_val t ht).2 (by omega)]; omega
    have hS_col_ge_m : ∀ t < q_cnt, m ≤ (S_col t).val := by
      intro t ht
      by_cases h0 : t = 0
      · rw [(hS_col_val t ht).1 h0]; dsimp only [r0]; omega
      · rw [(hS_col_val t ht).2 (by omega)]; omega
    have hP_row_inj : ∀ t1 < p_cnt, ∀ t2 < p_cnt, P_row t1 = P_row t2 → t1 = t2 := by
      intro t1 ht1 t2 ht2 heq
      by_cases h1 : t1 = 0 <;> by_cases h2 : t2 = 0
      · rw [h1, h2]
      · have hv := congrArg Fin.val heq
        rw [(hP_row_val t1 ht1).1 h1, (hP_row_val t2 ht2).2 (by omega)] at hv
        dsimp only [r0] at hv; omega
      · have hv := congrArg Fin.val heq
        rw [(hP_row_val t1 ht1).2 (by omega), (hP_row_val t2 ht2).1 h2] at hv
        dsimp only [r0] at hv; omega
      · have hv := congrArg Fin.val heq
        rw [(hP_row_val t1 ht1).2 (by omega), (hP_row_val t2 ht2).2 (by omega)] at hv
        omega
    have hS_col_inj : ∀ t1 < q_cnt, ∀ t2 < q_cnt, S_col t1 = S_col t2 → t1 = t2 := by
      intro t1 ht1 t2 ht2 heq
      by_cases h1 : t1 = 0 <;> by_cases h2 : t2 = 0
      · rw [h1, h2]
      · have hv := congrArg Fin.val heq
        rw [(hS_col_val t1 ht1).1 h1, (hS_col_val t2 ht2).2 (by omega)] at hv
        dsimp only [r0] at hv; omega
      · have hv := congrArg Fin.val heq
        rw [(hS_col_val t1 ht1).2 (by omega), (hS_col_val t2 ht2).1 h2] at hv
        dsimp only [r0] at hv; omega
      · have hv := congrArg Fin.val heq
        rw [(hS_col_val t1 ht1).2 (by omega), (hS_col_val t2 ht2).2 (by omega)] at hv
        omega

    let emb : Fin m → Fin n := fun i => ⟨i.val, by omega⟩
    have hemb_inj : Function.Injective emb := fun i j h => Fin.ext (congrArg (fun x : Fin n => x.val) h)
    have hh_eq : h = (p_cnt - 1) + (q_cnt - 1) := by omega

    let pos : Fin m → Fin n × Fin n := fun i =>
      if side i = true then
        (P_row (L_list.idxOf i / a), emb i)
      else
        (emb i, S_col (R_list.idxOf i / b))

    let M : Finset (Fin n × Fin n) :=
      (Finset.univ.filter (fun k : Fin n => k.val < n - 1)).image (fun k => (k, k))
    let F_P : Finset (Fin n × Fin n) :=
      (Finset.univ.filter (fun k : Fin n => m ≤ k.val ∧ k.val < m + (p_cnt - 1))).image (fun k => (r0, k))
    let F_S : Finset (Fin n × Fin n) :=
      (Finset.univ.filter (fun k : Fin n => m + (p_cnt - 1) ≤ k.val ∧ k.val < m + h)).image (fun k => (k, r0))
    let F_G : Finset (Fin n × Fin n) :=
      (Finset.univ.filter (fun e : Fin m × Fin m => side e.1 = true ∧ G.Adj e.1 e.2)).image
        (fun e => (emb e.1, emb e.2))
    let F : Finset (Fin n × Fin n) := M ∪ F_P ∪ F_S ∪ F_G

    have hpos_t : ∀ i, side i = true → pos i = (P_row (L_list.idxOf i / a), emb i) := by
      intro i h; simp [pos, h]
    have hpos_f : ∀ i, side i = false → pos i = (emb i, S_col (R_list.idxOf i / b)) := by
      intro i h; simp [pos, h]
    have hL_idx_lt : ∀ i, side i = true → L_list.idxOf i < l := by
      intro i hi
      rw [← hL_len]
      exact List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
    have hR_idx_lt : ∀ i, side i = false → R_list.idxOf i < m - l := by
      intro i hi
      rw [← hR_len]
      exact List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
    have hpos_inj : Function.Injective pos := by
      intro i j heq
      cases hsi : side i <;> cases hsj : side j
      · rw [hpos_f i hsi, hpos_f j hsj] at heq
        exact hemb_inj (Prod.mk.inj heq).1
      · rw [hpos_f i hsi, hpos_t j hsj] at heq
        have h1 : (emb i).val = (P_row (L_list.idxOf j / a)).val := congrArg Fin.val (Prod.mk.inj heq).1
        have hge := hP_row_ge_m (L_list.idxOf j / a) (hdiv_L _ (hL_idx_lt j hsj))
        dsimp only [emb] at h1; omega
      · rw [hpos_t i hsi, hpos_f j hsj] at heq
        have h1 : (P_row (L_list.idxOf i / a)).val = (emb j).val := congrArg Fin.val (Prod.mk.inj heq).1
        have hge := hP_row_ge_m (L_list.idxOf i / a) (hdiv_L _ (hL_idx_lt i hsi))
        dsimp only [emb] at h1; omega
      · rw [hpos_t i hsi, hpos_t j hsj] at heq
        exact hemb_inj (Prod.mk.inj heq).2

    have hdisj_F : Disjoint F (Finset.univ.image pos) := by
      rw [Finset.disjoint_left]
      intro e heF heP
      rcases Finset.mem_image.mp heP with ⟨i, _, rfl⟩

      have hpos_split : ((pos i).1.val < m ∧ m ≤ (pos i).2.val) ∨ (m ≤ (pos i).1.val ∧ (pos i).2.val < m) := by
        cases hsi : side i with
        | true =>
          rw [hpos_t i hsi]; right
          exact ⟨hP_row_ge_m _ (hdiv_L _ (hL_idx_lt i hsi)), i.isLt⟩
        | false =>
          rw [hpos_f i hsi]; left
          exact ⟨i.isLt, hS_col_ge_m _ (hdiv_R _ (hR_idx_lt i hsi))⟩
      rcases Finset.mem_union.mp heF with h123 | hFG
      · rcases Finset.mem_union.mp h123 with h12 | hFS
        · rcases Finset.mem_union.mp h12 with hM' | hFP
          · rcases Finset.mem_image.mp hM' with ⟨k, _, hk⟩
            have h1 : k.val = (pos i).1.val := congrArg Fin.val (Prod.mk.inj hk).1
            have h2 : k.val = (pos i).2.val := congrArg Fin.val (Prod.mk.inj hk).2
            rcases hpos_split with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> omega
          · rcases Finset.mem_image.mp hFP with ⟨k, hk, hek⟩
            have h1 : r0.val = (pos i).1.val := congrArg Fin.val (Prod.mk.inj hek).1
            have h2 : k.val = (pos i).2.val := congrArg Fin.val (Prod.mk.inj hek).2
            have hk' := (Finset.mem_filter.mp hk).2
            dsimp only [r0] at h1
            rcases hpos_split with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> omega
        · rcases Finset.mem_image.mp hFS with ⟨k, hk, hek⟩
          have h1 : k.val = (pos i).1.val := congrArg Fin.val (Prod.mk.inj hek).1
          have h2 : r0.val = (pos i).2.val := congrArg Fin.val (Prod.mk.inj hek).2
          have hk' := (Finset.mem_filter.mp hk).2
          dsimp only [r0] at h2
          rcases hpos_split with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> omega
      · rcases Finset.mem_image.mp hFG with ⟨⟨u, v⟩, _, heuv⟩
        have h1 : (emb u).val = (pos i).1.val := congrArg Fin.val (Prod.mk.inj heuv).1
        have h2 : (emb v).val = (pos i).2.val := congrArg Fin.val (Prod.mk.inj heuv).2
        dsimp only [emb] at h1 h2
        have := u.isLt; have := v.isLt
        rcases hpos_split with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> omega

    have hM_card : M.card = n - 1 := by
      rw [Finset.card_image_of_injective _ (fun k1 k2 h => (Prod.mk.inj h).1)]
      have hflt : (Finset.univ.filter (fun k : Fin n => k.val < n - 1)) = Finset.univ.erase r0 := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, r0, ne_eq, Fin.ext_iff]
        have := k.isLt
        exact ⟨fun hk => by omega, fun hk => by omega⟩
      rw [hflt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hFP_card : F_P.card ≤ p_cnt - 1 := by
      rw [Finset.card_image_of_injective _ (fun k1 k2 h => (Prod.mk.inj h).2)]
      have hsub : (Finset.univ.filter (fun k : Fin n => m ≤ k.val ∧ k.val < m + (p_cnt - 1))).image (fun k => k.val - m) ⊆
                  Finset.range (p_cnt - 1) := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
        have hk' := (Finset.mem_filter.mp hk).2; rw [Finset.mem_range]; omega
      have hinj : Set.InjOn (fun k : Fin n => k.val - m)
          ((Finset.univ.filter (fun k : Fin n => m ≤ k.val ∧ k.val < m + (p_cnt - 1))) : Set (Fin n)) := by
        intro k1 h1 k2 h2 heq
        rw [Finset.mem_coe] at h1 h2
        dsimp only at heq
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        exact Fin.ext (by omega)
      calc (Finset.univ.filter (fun k : Fin n => m ≤ k.val ∧ k.val < m + (p_cnt - 1))).card
          = ((Finset.univ.filter (fun k : Fin n => m ≤ k.val ∧ k.val < m + (p_cnt - 1))).image (fun k => k.val - m)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (p_cnt - 1)).card := Finset.card_le_card hsub
        _ = p_cnt - 1 := Finset.card_range _
    have hFS_card : F_S.card ≤ q_cnt - 1 := by
      rw [Finset.card_image_of_injective _ (fun k1 k2 h => (Prod.mk.inj h).1)]
      have hsub : (Finset.univ.filter (fun k : Fin n => m + (p_cnt - 1) ≤ k.val ∧ k.val < m + h)).image
                  (fun k => k.val - (m + (p_cnt - 1))) ⊆ Finset.range (q_cnt - 1) := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
        have hk' := (Finset.mem_filter.mp hk).2; rw [Finset.mem_range]; omega
      have hinj : Set.InjOn (fun k : Fin n => k.val - (m + (p_cnt - 1)))
          ((Finset.univ.filter (fun k : Fin n => m + (p_cnt - 1) ≤ k.val ∧ k.val < m + h)) : Set (Fin n)) := by
        intro k1 h1 k2 h2 heq
        rw [Finset.mem_coe] at h1 h2
        dsimp only at heq
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        exact Fin.ext (by omega)
      calc (Finset.univ.filter (fun k : Fin n => m + (p_cnt - 1) ≤ k.val ∧ k.val < m + h)).card
          = ((Finset.univ.filter (fun k : Fin n => m + (p_cnt - 1) ≤ k.val ∧ k.val < m + h)).image
              (fun k => k.val - (m + (p_cnt - 1)))).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (q_cnt - 1)).card := Finset.card_le_card hsub
        _ = q_cnt - 1 := Finset.card_range _
    have hFG_card : F_G.card ≤ edges := by
      let DirG := Finset.univ.filter (fun e : Fin m × Fin m => side e.1 = true ∧ G.Adj e.1 e.2)
      let UndirG := Finset.univ.filter (fun e : Fin m × Fin m => e.1 < e.2 ∧ G.Adj e.1 e.2)
      let orient : Fin m × Fin m → Fin m × Fin m := fun e => if e.1 < e.2 then e else (e.2, e.1)
      have hor_sub : DirG.image orient ⊆ UndirG := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨⟨u, v⟩, huv, rfl⟩
        simp only [DirG, Finset.mem_filter, Finset.mem_univ, true_and] at huv
        have hne : u ≠ v := G.ne_of_adj huv.2
        simp only [orient, UndirG, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hlt : u < v
        · simp only [if_pos hlt]; exact ⟨hlt, huv.2⟩
        · simp only [if_neg hlt]
          exact ⟨lt_of_le_of_ne (not_lt.mp hlt) hne.symm, huv.2.symm⟩
      have hor_inj : Set.InjOn orient (DirG : Set (Fin m × Fin m)) := by
        intro ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 heq
        rw [Finset.mem_coe] at h1 h2
        simp only [DirG, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have hsv1 : side v1 = false := by
          have hne := hside_bip u1 v1 h1.2; rw [h1.1] at hne
          cases h : side v1
          · rfl
          · rw [h] at hne; exact (hne rfl).elim
        have hsv2 : side v2 = false := by
          have hne := hside_bip u2 v2 h2.2; rw [h2.1] at hne
          cases h : side v2
          · rfl
          · rw [h] at hne; exact (hne rfl).elim
        simp only [orient] at heq
        split_ifs at heq with hl1 hl2 hl2
        · exact heq
        · have hu : u1 = v2 := (Prod.mk.inj heq).1
          rw [hu, hsv2] at h1; cases h1.1
        · have hv : v1 = u2 := (Prod.mk.inj heq).1
          rw [hv, h2.1] at hsv1; cases hsv1
        · exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
      calc F_G.card ≤ DirG.card := Finset.card_image_le
        _ = (DirG.image orient).card := (Finset.card_image_of_injOn hor_inj).symm
        _ ≤ UndirG.card := Finset.card_le_card hor_sub
    have hF_le_w : F.card ≤ w := by
      have h1 := Finset.card_union_le (M ∪ F_P ∪ F_S) F_G
      have h2 := Finset.card_union_le (M ∪ F_P) F_S
      have h3 := Finset.card_union_le M F_P
      change n - 1 + edges + h ≤ w at hw_ge
      change (M ∪ F_P ∪ F_S ∪ F_G).card ≤ w
      omega

    have hcap : ∀ r : Fin n,
        (Finset.univ.filter (fun i : Fin m => (pos i).1 = r)).card ≤ a ∧
        (Finset.univ.filter (fun i : Fin m => (pos i).2 = r)).card ≤ b := by
      intro r
      constructor
      · by_cases hrm : r.val < m
        ·
          have hsub : Finset.univ.filter (fun i : Fin m => (pos i).1 = r) ⊆ {⟨r.val, hrm⟩} := by
            intro i hi
            have heq := (Finset.mem_filter.mp hi).2
            cases hsi : side i with
            | true =>
              rw [hpos_t i hsi] at heq
              have hge := hP_row_ge_m _ (hdiv_L _ (hL_idx_lt i hsi))
              have hv : (P_row (L_list.idxOf i / a)).val = r.val := congrArg Fin.val heq
              omega
            | false =>
              rw [hpos_f i hsi] at heq
              have hv : i.val = r.val := congrArg Fin.val heq
              exact Finset.mem_singleton.mpr (Fin.ext hv)
          calc (Finset.univ.filter (fun i : Fin m => (pos i).1 = r)).card
              ≤ ({⟨r.val, hrm⟩} : Finset (Fin m)).card := Finset.card_le_card hsub
            _ = 1 := Finset.card_singleton _
            _ ≤ a := ha
        ·
          by_cases hex : ∃ i : Fin m, side i = true ∧ P_row (L_list.idxOf i / a) = r
          · rcases hex with ⟨i0, hi0s, hi0r⟩
            let t0 := L_list.idxOf i0 / a
            have ht0_lt : t0 < p_cnt := hdiv_L _ (hL_idx_lt i0 hi0s)
            let S := Finset.univ.filter (fun i : Fin m => (pos i).1 = r)
            have himg_sub : S.image (fun i => L_list.idxOf i % a) ⊆ Finset.range a := by
              intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
              exact Finset.mem_range.mpr (Nat.mod_lt _ ha)
            have himg_inj : Set.InjOn (fun i : Fin m => L_list.idxOf i % a) (S : Set (Fin m)) := by
              intro i1 h1 i2 h2 hmod
              rw [Finset.mem_coe] at h1 h2
              dsimp only at hmod
              have h1eq : (pos i1).1 = r := (Finset.mem_filter.mp h1).2
              have h2eq : (pos i2).1 = r := (Finset.mem_filter.mp h2).2
              have hs1 : side i1 = true := by
                cases h : side i1 with
                | true => rfl
                | false =>
                  rw [hpos_f i1 h] at h1eq
                  have hv := congrArg Fin.val h1eq; dsimp only [emb] at hv; omega
              have hs2 : side i2 = true := by
                cases h : side i2 with
                | true => rfl
                | false =>
                  rw [hpos_f i2 h] at h2eq
                  have hv := congrArg Fin.val h2eq; dsimp only [emb] at hv; omega
              rw [hpos_t i1 hs1] at h1eq; rw [hpos_t i2 hs2] at h2eq
              have hdiv_eq : L_list.idxOf i1 / a = L_list.idxOf i2 / a :=
                hP_row_inj _ (hdiv_L _ (hL_idx_lt i1 hs1)) _ (hdiv_L _ (hL_idx_lt i2 hs2)) (h1eq.trans h2eq.symm)
              have hidx_eq : L_list.idxOf i1 = L_list.idxOf i2 := by
                have d1 := Nat.div_add_mod (L_list.idxOf i1) a
                have d2 := Nat.div_add_mod (L_list.idxOf i2) a
                rw [hdiv_eq, hmod] at d1; omega
              have hm1 : i1 ∈ L_list := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1⟩)
              have hm2 : i2 ∈ L_list := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs2⟩)
              have hget1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm1)
              have hget2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm2)
              have hget_eq : L_list[L_list.idxOf i1]'(List.idxOf_lt_length_of_mem hm1) =
                             L_list[L_list.idxOf i2]'(List.idxOf_lt_length_of_mem hm2) := by
                congr 1
              rw [← hget1, ← hget2]; exact hget_eq
            calc S.card = (S.image (fun i => L_list.idxOf i % a)).card := (Finset.card_image_of_injOn himg_inj).symm
              _ ≤ (Finset.range a).card := Finset.card_le_card himg_sub
              _ = a := Finset.card_range a
          · have hempty : Finset.univ.filter (fun i : Fin m => (pos i).1 = r) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro i _ heq
              cases hsi : side i with
              | true => rw [hpos_t i hsi] at heq; exact hex ⟨i, hsi, heq⟩
              | false =>
                rw [hpos_f i hsi] at heq
                have hv := congrArg Fin.val heq; dsimp only [emb] at hv; omega
            rw [hempty, Finset.card_empty]; exact Nat.zero_le a
      ·
        by_cases hrm : r.val < m
        · have hsub : Finset.univ.filter (fun i : Fin m => (pos i).2 = r) ⊆ {⟨r.val, hrm⟩} := by
            intro i hi
            have heq := (Finset.mem_filter.mp hi).2
            cases hsi : side i with
            | true =>
              rw [hpos_t i hsi] at heq
              have hv : i.val = r.val := congrArg Fin.val heq
              exact Finset.mem_singleton.mpr (Fin.ext hv)
            | false =>
              rw [hpos_f i hsi] at heq
              have hge := hS_col_ge_m _ (hdiv_R _ (hR_idx_lt i hsi))
              have hv : (S_col (R_list.idxOf i / b)).val = r.val := congrArg Fin.val heq
              omega
          calc (Finset.univ.filter (fun i : Fin m => (pos i).2 = r)).card
              ≤ ({⟨r.val, hrm⟩} : Finset (Fin m)).card := Finset.card_le_card hsub
            _ = 1 := Finset.card_singleton _
            _ ≤ b := hb
        · by_cases hex : ∃ i : Fin m, side i = false ∧ S_col (R_list.idxOf i / b) = r
          · let S := Finset.univ.filter (fun i : Fin m => (pos i).2 = r)
            have himg_sub : S.image (fun i => R_list.idxOf i % b) ⊆ Finset.range b := by
              intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
              exact Finset.mem_range.mpr (Nat.mod_lt _ hb)
            have himg_inj : Set.InjOn (fun i : Fin m => R_list.idxOf i % b) (S : Set (Fin m)) := by
              intro i1 h1 i2 h2 hmod
              rw [Finset.mem_coe] at h1 h2
              dsimp only at hmod
              have h1eq : (pos i1).2 = r := (Finset.mem_filter.mp h1).2
              have h2eq : (pos i2).2 = r := (Finset.mem_filter.mp h2).2
              have hs1 : side i1 = false := by
                cases h : side i1 with
                | false => rfl
                | true =>
                  rw [hpos_t i1 h] at h1eq
                  have hv := congrArg Fin.val h1eq; dsimp only [emb] at hv; omega
              have hs2 : side i2 = false := by
                cases h : side i2 with
                | false => rfl
                | true =>
                  rw [hpos_t i2 h] at h2eq
                  have hv := congrArg Fin.val h2eq; dsimp only [emb] at hv; omega
              rw [hpos_f i1 hs1] at h1eq; rw [hpos_f i2 hs2] at h2eq
              have hdiv_eq : R_list.idxOf i1 / b = R_list.idxOf i2 / b :=
                hS_col_inj _ (hdiv_R _ (hR_idx_lt i1 hs1)) _ (hdiv_R _ (hR_idx_lt i2 hs2)) (h1eq.trans h2eq.symm)
              have hidx_eq : R_list.idxOf i1 = R_list.idxOf i2 := by
                have d1 := Nat.div_add_mod (R_list.idxOf i1) b
                have d2 := Nat.div_add_mod (R_list.idxOf i2) b
                rw [hdiv_eq, hmod] at d1; omega
              have hm1 : i1 ∈ R_list := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1⟩)
              have hm2 : i2 ∈ R_list := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs2⟩)
              have hget1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm1)
              have hget2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm2)
              have hget_eq : R_list[R_list.idxOf i1]'(List.idxOf_lt_length_of_mem hm1) =
                             R_list[R_list.idxOf i2]'(List.idxOf_lt_length_of_mem hm2) := by
                congr 1
              rw [← hget1, ← hget2]; exact hget_eq
            calc S.card = (S.image (fun i => R_list.idxOf i % b)).card := (Finset.card_image_of_injOn himg_inj).symm
              _ ≤ (Finset.range b).card := Finset.card_le_card himg_sub
              _ = b := Finset.card_range b
          · have hempty : Finset.univ.filter (fun i : Fin m => (pos i).2 = r) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro i _ heq
              cases hsi : side i with
              | false => rw [hpos_f i hsi] at heq; exact hex ⟨i, hsi, heq⟩
              | true =>
                rw [hpos_t i hsi] at heq
                have hv := congrArg Fin.val heq; dsimp only [emb] at hv; omega
            rw [hempty, Finset.card_empty]; exact Nat.zero_le b

    have hM_match : IsMatching M := by
      apply isMatching_of_inj
      · intro e1 h1 e2 h2 hf
        rcases Finset.mem_image.mp h1 with ⟨k1, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨k2, _, rfl⟩
        simp only at hf; subst hf; rfl
      · intro e1 h1 e2 h2 hs
        rcases Finset.mem_image.mp h1 with ⟨k1, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨k2, _, rfl⟩
        simp only at hs; subst hs; rfl
    have hr0_not1 : r0 ∉ M.image Prod.fst := by
      intro hm'
      rcases Finset.mem_image.mp hm' with ⟨e, he, h1⟩
      rcases Finset.mem_image.mp he with ⟨k, hk, rfl⟩
      have hklt : k.val < n - 1 := (Finset.mem_filter.mp hk).2
      have hv := congrArg Fin.val h1; dsimp only [r0] at hv; omega
    have hr0_not2 : r0 ∉ M.image Prod.snd := by
      intro hm'
      rcases Finset.mem_image.mp hm' with ⟨e, he, h2⟩
      rcases Finset.mem_image.mp he with ⟨k, hk, rfl⟩
      have hklt : k.val < n - 1 := (Finset.mem_filter.mp hk).2
      have hv := congrArg Fin.val h2; dsimp only [r0] at hv; omega
    have hM_mem_iff : ∀ r c : Fin n, (r, c) ∈ M ↔ r = c ∧ r.val < n - 1 := by
      intro r c
      simp only [M, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      exact ⟨fun ⟨k, hk, h1, h2⟩ => ⟨h1.symm.trans h2, h1 ▸ hk⟩, fun ⟨h1, h2⟩ => ⟨r, h2, rfl, h1⟩⟩
    refine ⟨pos, F, hpos_inj, hdisj_F, hF_le_w, hcap, fun X => ?_⟩
    have hMF_sub : M ⊆ F ∪ X.image pos :=
      ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left
    rw [pm_iff_altReach hMF_sub hM_match (by omega) hr0_not1 hr0_not2]
    constructor
    ·

      intro hreach
      by_contra hno
      push Not at hno
      let Inv : Option (Fin n) → Prop := fun u =>
        match u with
        | none => False
        | some k =>
          k = r0 ∨
          (m ≤ k.val ∧ k.val < m + (p_cnt - 1)) ∨
          (∃ i ∈ X, side i = true ∧ k = emb i) ∨
          (∃ j : Fin m, side j = false ∧ (∃ i ∈ X, G.Adj i j) ∧ k = emb j)
      have hInv_closed : ∀ u v, Inv u → altStep M (F ∪ X.image pos) u v → Inv v := by
        intro u v hu huv
        cases u with
        | none => exact hu.elim
        | some r =>

          have hstep : ∃ c : Fin n, (r, c) ∈ F ∪ X.image pos ∧
              ((v = none ∧ c = r0) ∨ (∃ r' : Fin n, v = some r' ∧ r' = c ∧ c.val < n - 1)) := by
            cases v with
            | none =>
              rcases huv with ⟨c, hE, hcnot⟩
              have hceq : c = r0 := by
                by_contra hne
                have hlt : c.val < n - 1 :=
                  Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt c.isLt) (fun h' => hne (Fin.ext h'))
                exact hcnot (Finset.mem_image.mpr ⟨(c, c), (hM_mem_iff c c).mpr ⟨rfl, hlt⟩, rfl⟩)
              exact ⟨c, hE, Or.inl ⟨rfl, hceq⟩⟩
            | some r' =>
              rcases huv with ⟨c, hE, hMrc⟩
              rcases (hM_mem_iff r' c).mp hMrc with ⟨hr'c, hr'lt⟩
              exact ⟨c, hE, Or.inr ⟨r', rfl, hr'c, hr'c ▸ hr'lt⟩⟩
          rcases hstep with ⟨c, hE, ⟨rfl, rfl⟩ | ⟨r', rfl, hr'c, hclt⟩⟩
          ·
            rcases Finset.mem_union.mp hE with hF | hX
            · rcases Finset.mem_union.mp hF with h123 | hFG
              · rcases Finset.mem_union.mp h123 with h12 | hFS
                · rcases Finset.mem_union.mp h12 with hM' | hFP
                  · have hlt := ((hM_mem_iff r r0).mp hM').2; rw [((hM_mem_iff r r0).mp hM').1] at hlt; dsimp only [r0] at hlt; omega
                  · rcases Finset.mem_image.mp hFP with ⟨k, hk, hkeq⟩
                    have h2 := congrArg Fin.val (Prod.mk.inj hkeq).2
                    have hk' := (Finset.mem_filter.mp hk).2; dsimp only [r0] at h2; omega
                · rcases Finset.mem_image.mp hFS with ⟨k, hk, hkeq⟩
                  have hr_eq : r = k := (Prod.mk.inj hkeq).1.symm; subst hr_eq
                  have hk' := (Finset.mem_filter.mp hk).2
                  rcases hu with rfl | ⟨_, h2⟩ | ⟨i, _, _, rfl⟩ | ⟨j, _, _, rfl⟩
                  · dsimp only [r0] at hk'; omega
                  · omega
                  · dsimp only [emb] at hk'; omega
                  · dsimp only [emb] at hk'; omega
              · rcases Finset.mem_image.mp hFG with ⟨⟨u1, v1⟩, _, huv'⟩
                have h2 := congrArg Fin.val (Prod.mk.inj huv').2; dsimp only [emb, r0] at h2; omega
            · rcases Finset.mem_image.mp hX with ⟨j, hjX, hjpos⟩
              cases hsj : side j with
              | true =>
                rw [hpos_t j hsj] at hjpos
                have h2 := congrArg Fin.val (Prod.mk.inj hjpos).2; dsimp only [emb, r0] at h2; omega
              | false =>
                rw [hpos_f j hsj] at hjpos
                have hr_eq : r = emb j := (Prod.mk.inj hjpos).1.symm; subst hr_eq
                rcases hu with h0 | ⟨h1, _⟩ | ⟨i, _, hsi, hiq⟩ | ⟨j', _, ⟨i, hiX, hij'⟩, hjq⟩
                · have hv := congrArg Fin.val h0; dsimp only [emb, r0] at hv; omega
                · dsimp only [emb] at h1; omega
                · have : j = i := hemb_inj hiq; subst this; rw [hsj] at hsi; cases hsi
                · have : j = j' := hemb_inj hjq; subst this
                  exact hno i hiX j hjX hij'
          ·
            rw [hr'c]
            rcases Finset.mem_union.mp hE with hF | hX
            · rcases Finset.mem_union.mp hF with h123 | hFG
              · rcases Finset.mem_union.mp h123 with h12 | hFS
                · rcases Finset.mem_union.mp h12 with hM' | hFP
                  · rw [← ((hM_mem_iff r c).mp hM').1]; exact hu
                  · rcases Finset.mem_image.mp hFP with ⟨k, hk, hkeq⟩
                    have hc_eq : c = k := (Prod.mk.inj hkeq).2.symm; subst hc_eq
                    exact Or.inr (Or.inl (Finset.mem_filter.mp hk).2)
                · rcases Finset.mem_image.mp hFS with ⟨k, _, hkeq⟩
                  have h2 := congrArg Fin.val (Prod.mk.inj hkeq).2; dsimp only [r0] at h2; omega
              · rcases Finset.mem_image.mp hFG with ⟨⟨u1, v1⟩, huv_mem, huv'⟩
                have hr_eq : r = emb u1 := (Prod.mk.inj huv').1.symm
                have hc_eq : c = emb v1 := (Prod.mk.inj huv').2.symm
                subst hr_eq; subst hc_eq
                have huv_p := (Finset.mem_filter.mp huv_mem).2
                have hsv1 : side v1 = false := by
                  have hne := hside_bip u1 v1 huv_p.2; rw [huv_p.1] at hne
                  cases h : side v1
                  · rfl
                  · rw [h] at hne; exact (hne rfl).elim
                rcases hu with h0 | ⟨h1, _⟩ | ⟨i, hiX, _, hiq⟩ | ⟨j', hsj', _, hjq⟩
                · have hv := congrArg Fin.val h0; dsimp only [emb, r0] at hv; omega
                · dsimp only [emb] at h1; omega
                · have : u1 = i := hemb_inj hiq; subst this
                  exact Or.inr (Or.inr (Or.inr ⟨v1, hsv1, ⟨u1, hiX, huv_p.2⟩, rfl⟩))
                · have : u1 = j' := hemb_inj hjq; subst this
                  rw [hsj'] at huv_p; cases huv_p.1
            · rcases Finset.mem_image.mp hX with ⟨k, hkX, hkpos⟩
              cases hsk : side k with
              | true =>
                rw [hpos_t k hsk] at hkpos
                have hc_eq : c = emb k := (Prod.mk.inj hkpos).2.symm; subst hc_eq
                exact Or.inr (Or.inr (Or.inl ⟨k, hkX, hsk, rfl⟩))
              | false =>
                rw [hpos_f k hsk] at hkpos
                have hr_eq : r = emb k := (Prod.mk.inj hkpos).1.symm; subst hr_eq
                rcases hu with h0 | ⟨h1, _⟩ | ⟨i, _, hsi, hiq⟩ | ⟨j', _, ⟨i, hiX, hij'⟩, hjq⟩
                · have hv := congrArg Fin.val h0; dsimp only [emb, r0] at hv; omega
                · dsimp only [emb] at h1; omega
                · have : k = i := hemb_inj hiq; subst this; rw [hsk] at hsi; cases hsi
                · have : k = j' := hemb_inj hjq; subst this
                  exact (hno i hiX k hkX hij').elim
      have hInv_none : Inv none := by
        have hgen : ∀ u, Relation.ReflTransGen (altStep M (F ∪ X.image pos)) (some r0) u → Inv u := by
          intro u hu
          induction hu with
          | refl => exact Or.inl rfl
          | @tail a b _ hab ih => exact hInv_closed a b ih hab
        exact hgen none hreach
      exact hInv_none
    ·
      rintro ⟨a0, ha0X, b0, hb0X, hab0⟩

      have hex_ord : ∃ i ∈ X, ∃ j ∈ X, side i = true ∧ side j = false ∧ G.Adj i j := by
        have hne := hside_bip a0 b0 hab0
        cases hsa : side a0 <;> cases hsb : side b0
        · rw [hsa, hsb] at hne; exact (hne rfl).elim
        · exact ⟨b0, hb0X, a0, ha0X, hsb, hsa, hab0.symm⟩
        · exact ⟨a0, ha0X, b0, hb0X, hsa, hsb, hab0⟩
        · rw [hsa, hsb] at hne; exact (hne rfl).elim
      rcases hex_ord with ⟨i, hiX, j, hjX, hsi, hsj, hij⟩
      let E := F ∪ X.image pos

      have hA : Relation.ReflTransGen (altStep M E) (some r0) (some (pos i).1) := by
        rw [hpos_t i hsi]; dsimp only
        have htlt : L_list.idxOf i / a < p_cnt := hdiv_L _ (hL_idx_lt i hsi)
        by_cases ht0 : L_list.idxOf i / a = 0
        · rw [(hP_row_val _ htlt).1 ht0]
        · have htpos : 0 < L_list.idxOf i / a := Nat.pos_of_ne_zero ht0
          have hv : (P_row (L_list.idxOf i / a)).val = m + (L_list.idxOf i / a - 1) := (hP_row_val _ htlt).2 htpos
          have hFP_mem : (r0, P_row (L_list.idxOf i / a)) ∈ E :=
            Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨P_row (L_list.idxOf i / a),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩, rfl⟩))))
          have hM_mem : (P_row (L_list.idxOf i / a), P_row (L_list.idxOf i / a)) ∈ M :=
            (hM_mem_iff _ _).mpr ⟨rfl, by omega⟩
          exact Relation.ReflTransGen.single ⟨P_row (L_list.idxOf i / a), hFP_mem, hM_mem⟩

      have hB : altStep M E (some (pos i).1) (some (emb i)) := by
        refine ⟨emb i, ?_, (hM_mem_iff (emb i) (emb i)).mpr ⟨rfl, by dsimp only [emb]; omega⟩⟩
        have hpi : ((pos i).1, emb i) = pos i := by rw [hpos_t i hsi]
        rw [hpi]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hiX, rfl⟩)

      have hC : altStep M E (some (emb i)) (some (emb j)) := by
        refine ⟨emb j, ?_, (hM_mem_iff (emb j) (emb j)).mpr ⟨rfl, by dsimp only [emb]; omega⟩⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi, hij⟩, rfl⟩))

      have hD : Relation.ReflTransGen (altStep M E) (some (emb j)) none := by
        have htlt : R_list.idxOf j / b < q_cnt := hdiv_R _ (hR_idx_lt j hsj)
        have hposj_E : (emb j, S_col (R_list.idxOf j / b)) ∈ E := by
          have : (emb j, S_col (R_list.idxOf j / b)) = pos j := (hpos_f j hsj).symm
          rw [this]; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hjX, rfl⟩)
        by_cases ht0 : R_list.idxOf j / b = 0
        · rw [(hS_col_val _ htlt).1 ht0] at hposj_E
          exact Relation.ReflTransGen.single ⟨r0, hposj_E, hr0_not2⟩
        · have htpos : 0 < R_list.idxOf j / b := Nat.pos_of_ne_zero ht0
          have hv : (S_col (R_list.idxOf j / b)).val = m + (p_cnt - 1) + (R_list.idxOf j / b - 1) := (hS_col_val _ htlt).2 htpos
          let cJ := S_col (R_list.idxOf j / b)
          have hcJ_val : cJ.val = m + (p_cnt - 1) + (R_list.idxOf j / b - 1) := hv
          have h1 : altStep M E (some (emb j)) (some cJ) :=
            ⟨cJ, hposj_E, (hM_mem_iff cJ cJ).mpr ⟨rfl, by omega⟩⟩
          have hFS_mem : (cJ, r0) ∈ E :=
            Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨cJ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩, rfl⟩)))
          have h2 : altStep M E (some cJ) none := ⟨r0, hFS_mem, hr0_not2⟩
          exact (Relation.ReflTransGen.single h1).tail h2
      exact ((hA.tail hB).tail hC).trans hD

theorem main_550_core
    (m n a b w : Nat) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hm : 6 < m) (ha : 0 < a) (hb : 0 < b)
    (hdeg : ∀ i : Fin m, 2 ≤ (Finset.univ.filter (fun j => G.Adj i j)).card)
    (htri : ∀ i j k : Fin m, G.Adj i j → G.Adj j k → ¬ G.Adj k i)
    (hc4 : ∀ i j : Fin m, i ≠ j → (Finset.univ.filter (fun k => G.Adj i k ∧ G.Adj j k)).card ≤ 1) :
    let edges := (Finset.univ.filter (fun e : Fin m × Fin m => e.1 < e.2 ∧ G.Adj e.1 e.2)).card
    (∃ (pos : Fin m → Fin n × Fin n) (F : Finset (Fin n × Fin n)),
      Function.Injective pos ∧ Disjoint F (Finset.univ.image pos) ∧ F.card ≤ w ∧
      (∀ r : Fin n, (Finset.univ.filter (fun i => (pos i).1 = r)).card ≤ a ∧
        (Finset.univ.filter (fun i => (pos i).2 = r)).card ≤ b) ∧
      ∀ X : Finset (Fin m),
        ((∃ p : Equiv.Perm (Fin n), ∀ r, (r, p r) ∈ F ∪ X.image pos) ↔
         ∃ i ∈ X, ∃ j ∈ X, G.Adj i j)) ↔
    ∃ side : Fin m → Bool, (∀ i j, G.Adj i j → side i ≠ side j) ∧
      let l := (Finset.univ.filter (fun i => side i = true)).card
      let h := (l + a - 1) / a + (m - l + b - 1) / b - 2
      m + 1 + h ≤ n ∧ n - 1 + edges + h ≤ w :=
  ⟨main_550_lb m n a b w G hm ha hb hdeg htri hc4,
   main_550_ub m n a b w G hm ha hb hdeg⟩

lemma bridge_550 (d : ∀ P : Prop, Decidable P) :
    letI : ∀ P : Prop, Decidable P := d
    ∀ (m n a b w : Nat) (G : SimpleGraph (Fin m)), 6 < m → 0 < a → 0 < b →
      (∀ i, 2 ≤ (Finset.univ.filter (fun j => G.Adj i j)).card) →
      (∀ i j k, G.Adj i j → G.Adj j k → ¬ G.Adj k i) →
      (∀ i j, i ≠ j → (Finset.univ.filter (fun k => G.Adj i k ∧ G.Adj j k)).card ≤ 1) →
      let edges := (Finset.univ.filter
        (fun e : Fin m × Fin m => e.1 < e.2 ∧ G.Adj e.1 e.2)).card
      (∃ (pos : Fin m → Fin n × Fin n) (F : Finset (Fin n × Fin n)),
        Function.Injective pos ∧ Disjoint F (Finset.univ.image pos) ∧ F.card ≤ w ∧
        (∀ r : Fin n, (Finset.univ.filter (fun i => (pos i).1 = r)).card ≤ a ∧
          (Finset.univ.filter (fun i => (pos i).2 = r)).card ≤ b) ∧
        ∀ X : Finset (Fin m),
          ((∃ p : Equiv.Perm (Fin n), ∀ r, (r, p r) ∈ F ∪ X.image pos) ↔
           ∃ i ∈ X, ∃ j ∈ X, G.Adj i j)) ↔
        ∃ side : Fin m → Bool, (∀ i j, G.Adj i j → side i ≠ side j) ∧
          let l := (Finset.univ.filter (fun i => side i = true)).card
          let h := (l + a - 1) / a + (m - l + b - 1) / b - 2
          m + 1 + h ≤ n ∧ n - 1 + edges + h ≤ w := by
  intro m n a b w G hm ha hb hdeg htri hc4
  have hdeg' : ∀ i : Fin m, 2 ≤ (@Finset.filter (Fin m) (fun j => G.Adj i j) (fun j => d (G.Adj i j)) Finset.univ).card :=
    fun i => hdeg i
  have hc4' : ∀ i j : Fin m, i ≠ j →
      (@Finset.filter (Fin m) (fun k => G.Adj i k ∧ G.Adj j k)
        (fun k => @instDecidableAnd _ _ (d (G.Adj i k)) (d (G.Adj j k))) Finset.univ).card ≤ 1 := by
    intro i j hij
    have heq : (@Finset.filter (Fin m) (fun k => G.Adj i k ∧ G.Adj j k)
        (fun k => @instDecidableAnd _ _ (d (G.Adj i k)) (d (G.Adj j k))) Finset.univ) =
        (@Finset.filter (Fin m) (fun k => G.Adj i k ∧ G.Adj j k) (fun k => d _) Finset.univ) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [heq]; exact hc4 i j hij
  have hcore := @main_550_core m n a b w G (fun i j => d (G.Adj i j)) hm ha hb hdeg' htri hc4'

  have hedges_eq :
      (@Finset.filter (Fin m × Fin m) (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2) (fun e => d _) Finset.univ).card =
      (@Finset.filter (Fin m × Fin m) (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)
        (fun e => @instDecidableAnd _ _ (Fin.decLt e.1 e.2) (d (G.Adj e.1 e.2))) Finset.univ).card := by
    congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hL_iff :
      (∃ (pos : Fin m → Fin n × Fin n) (F : Finset (Fin n × Fin n)),
        Function.Injective pos ∧
        Disjoint F (@Finset.image (Fin m) (Fin n × Fin n) (fun x y => d (x = y)) pos Finset.univ) ∧
        F.card ≤ w ∧
        (∀ r : Fin n,
          (@Finset.filter (Fin m) (fun i => (pos i).1 = r) (fun i => d _) Finset.univ).card ≤ a ∧
          (@Finset.filter (Fin m) (fun i => (pos i).2 = r) (fun i => d _) Finset.univ).card ≤ b) ∧
        ∀ X : Finset (Fin m),
          ((∃ p : Equiv.Perm (Fin n), ∀ r, (r, p r) ∈
            (letI : DecidableEq (Fin n × Fin n) := fun x y => d (x = y); F ∪ X.image pos)) ↔
           ∃ i ∈ X, ∃ j ∈ X, G.Adj i j)) ↔
      (∃ (pos : Fin m → Fin n × Fin n) (F : Finset (Fin n × Fin n)),
        Function.Injective pos ∧
        Disjoint F (@Finset.image (Fin m) (Fin n × Fin n) (fun x y => @instDecidableEqProd (Fin n) (Fin n) (instDecidableEqFin n) (instDecidableEqFin n) x y) pos Finset.univ) ∧
        F.card ≤ w ∧
        (∀ r : Fin n,
          (@Finset.filter (Fin m) (fun i => (pos i).1 = r) (fun i => instDecidableEqFin n _ _) Finset.univ).card ≤ a ∧
          (@Finset.filter (Fin m) (fun i => (pos i).2 = r) (fun i => instDecidableEqFin n _ _) Finset.univ).card ≤ b) ∧
        ∀ X : Finset (Fin m),
          ((∃ p : Equiv.Perm (Fin n), ∀ r, (r, p r) ∈
            (letI : DecidableEq (Fin n × Fin n) := fun x y => @instDecidableEqProd (Fin n) (Fin n) (instDecidableEqFin n) (instDecidableEqFin n) x y; F ∪ X.image pos)) ↔
           ∃ i ∈ X, ∃ j ∈ X, G.Adj i j)) := by
    constructor <;> rintro ⟨pos, F, h1, h2, h3, h4, h5⟩
    · refine ⟨pos, F, h1, ?_, h3, ?_, ?_⟩
      · convert h2 using 1; ext e; simp only [Finset.mem_image]
      · intro r; constructor
        · convert (h4 r).1 using 2; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        · convert (h4 r).2 using 2; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      · intro X
        have heq : (letI : DecidableEq (Fin n × Fin n) := fun x y => @instDecidableEqProd (Fin n) (Fin n) (instDecidableEqFin n) (instDecidableEqFin n) x y; F ∪ X.image pos) =
                   (letI : DecidableEq (Fin n × Fin n) := fun x y => d (x = y); F ∪ X.image pos) := by
          ext e; simp only [Finset.mem_union, Finset.mem_image]
        simpa only [heq] using h5 X
    · refine ⟨pos, F, h1, ?_, h3, ?_, ?_⟩
      · convert h2 using 1; ext e; simp only [Finset.mem_image]
      · intro r; constructor
        · convert (h4 r).1 using 2; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        · convert (h4 r).2 using 2; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      · intro X
        have heq : (letI : DecidableEq (Fin n × Fin n) := fun x y => d (x = y); F ∪ X.image pos) =
                   (letI : DecidableEq (Fin n × Fin n) := fun x y => @instDecidableEqProd (Fin n) (Fin n) (instDecidableEqFin n) (instDecidableEqFin n) x y; F ∪ X.image pos) := by
          ext e; simp only [Finset.mem_union, Finset.mem_image]
        simpa only [heq] using h5 X
  have hR_iff :
      (∃ side : Fin m → Bool, (∀ i j, G.Adj i j → side i ≠ side j) ∧
        let l := (@Finset.filter (Fin m) (fun i => side i = true) (fun i => d _) Finset.univ).card
        let h := (l + a - 1) / a + (m - l + b - 1) / b - 2
        m + 1 + h ≤ n ∧ n - 1 + (@Finset.filter (Fin m × Fin m) (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2) (fun e => d _) Finset.univ).card + h ≤ w) ↔
      (∃ side : Fin m → Bool, (∀ i j, G.Adj i j → side i ≠ side j) ∧
        let l := (@Finset.filter (Fin m) (fun i => side i = true) (fun i => instDecidableEqBool _ _) Finset.univ).card
        let h := (l + a - 1) / a + (m - l + b - 1) / b - 2
        m + 1 + h ≤ n ∧ n - 1 + (@Finset.filter (Fin m × Fin m) (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)
          (fun e => @instDecidableAnd _ _ (Fin.decLt e.1 e.2) (d (G.Adj e.1 e.2))) Finset.univ).card + h ≤ w) := by
    have hl_eq : ∀ side : Fin m → Bool,
        (@Finset.filter (Fin m) (fun i => side i = true) (fun i => d _) Finset.univ).card =
        (@Finset.filter (Fin m) (fun i => side i = true) (fun i => instDecidableEqBool _ _) Finset.univ).card := by
      intro side; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨side, h1, h2⟩ <;> refine ⟨side, h1, ?_⟩
    · simpa only [hl_eq side, hedges_eq] using h2
    · simpa only [hl_eq side, hedges_eq] using h2
  exact hL_iff.trans (hcore.trans hR_iff.symm)

end PEqualNP.Outside.L_pcx_550

theorem PEqualNP.Outside.L_pcx_550 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m n a b w : Nat) (G : SimpleGraph (Fin m)), 6 < m → 0 < a → 0 < b →
  (∀ i, 2 ≤ (Finset.univ.filter (fun j => G.Adj i j)).card) →
  (∀ i j k, G.Adj i j → G.Adj j k → ¬ G.Adj k i) →
  (∀ i j, i ≠ j → (Finset.univ.filter (fun k => G.Adj i k ∧ G.Adj j k)).card ≤ 1) →
  let edges := (Finset.univ.filter
    (fun e : Fin m × Fin m => e.1 < e.2 ∧ G.Adj e.1 e.2)).card
  (∃ (pos : Fin m → Fin n × Fin n) (F : Finset (Fin n × Fin n)),
    Function.Injective pos ∧ Disjoint F (Finset.univ.image pos) ∧ F.card ≤ w ∧
    (∀ r : Fin n, (Finset.univ.filter (fun i => (pos i).1 = r)).card ≤ a ∧
      (Finset.univ.filter (fun i => (pos i).2 = r)).card ≤ b) ∧
    ∀ X : Finset (Fin m),
      ((∃ p : Equiv.Perm (Fin n), ∀ r, (r, p r) ∈ F ∪ X.image pos) ↔
       ∃ i ∈ X, ∃ j ∈ X, G.Adj i j)) ↔
    ∃ side : Fin m → Bool, (∀ i j, G.Adj i j → side i ≠ side j) ∧
      let l := (Finset.univ.filter (fun i => side i = true)).card
      let h := (l + a - 1) / a + (m - l + b - 1) / b - 2
      m + 1 + h ≤ n ∧ n - 1 + edges + h ≤ w :=
  PEqualNP.Outside.L_pcx_550.bridge_550 Classical.propDecidable
