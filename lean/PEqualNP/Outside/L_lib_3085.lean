import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3085_aux

lemma fixes_all {q : ℕ} (S : Finset (Fin q)) (h : q ≤ S.card+1) (s : Equiv.Perm (Fin q))
    (hf : ∀ x ∈ S, s x = x) : ∀ x : Fin q, s x = x := by
  intro x
  by_contra bad
  have a : x ∉ S := fun hx => bad (hf x hx)
  have b : s x ∉ S := fun hx => bad (s.injective (hf (s x) hx))
  have no : x ∉ insert (s x) S := by simp [a,Ne.symm bad]
  have cap := Finset.card_le_card (Finset.subset_univ (insert x (insert (s x) S)))
  rw [Finset.card_insert_of_notMem no, Finset.card_insert_of_notMem b] at cap
  simp at cap
  omega

lemma fix_of_mono {q : ℕ} (S : Finset (Fin q)) (σ : Equiv.Perm (Fin q)) (key : Fin q → ℕ)
    (hk : Function.Injective key) (h : ∀ y ∈ S, σ y ∈ S ∧ key y ≤ key (σ y)) :
    ∀ y ∈ S, σ y = y := by
  classical
  have himg : S.image σ = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact (h y hy).1
    · rw [Finset.card_image_of_injective _ σ.injective]
  have hsum : ∑ y ∈ S, key (σ y) = ∑ y ∈ S, key y := by
    conv_rhs => rw [← himg]
    rw [Finset.sum_image (fun x _ y _ hxy => σ.injective hxy)]
  have := (Finset.sum_eq_sum_iff_of_le (fun y hy => (h y hy).2)).mp hsum.symm
  intro y hy
  exact hk (this y hy).symm

lemma choose_le {α : Type*} [DecidableEq α] (S : Finset α) (A : Finset (α × α))
    (hA : S.offDiag ⊆ A ∪ A.image Prod.swap) : S.card.choose 2 ≤ A.card := by
  have h1 := Finset.card_le_card hA
  have h2 := Finset.card_union_le A (A.image Prod.swap)
  have h3 : (A.image Prod.swap).card ≤ A.card := Finset.card_image_le
  rw [Finset.offDiag_card] at h1
  have h4 := Nat.choose_two_right S.card
  have h5 := Nat.mul_sub_one S.card S.card
  omega

lemma le_choose {α : Type*} [DecidableEq α] (S : Finset α) (A : Finset (α × α))
    (hA : A ⊆ S.offDiag) (hs : A.image Prod.swap ⊆ S.offDiag)
    (hd : Disjoint A (A.image Prod.swap)) : A.card ≤ S.card.choose 2 := by
  have h1 := Finset.card_le_card (Finset.union_subset hA hs)
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ Prod.swap_injective,
    Finset.offDiag_card] at h1
  have h4 := Nat.choose_two_right S.card
  have h5 := Nat.mul_sub_one S.card S.card
  omega

lemma char :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ q n m : Nat, 2 ≤ q →
  let Q := Fin q
  let V := Fin n
  let J := Fin m
  ∀ (E : Finset (V × V)) (block : V → J) (c : V → Q),
    let verts := (Finset.univ : Finset V)
    let localOK := fun (i : J) (d : V → Q) =>
      ∀ e ∈ E, block e.1 = i → d e.1 ≠ d e.2
    let feasible := fun (h b : Nat) =>
      ∃ t : Nat, t ≤ h ∧ ∃ (H : Finset (Fin t × Fin t)) (X : Finset (V × Fin t)),
        (∀ e ∈ H, e.1 < e.2) ∧ X.card ≤ b ∧ ∀ d : V → Q,
          ((∀ e ∈ E, d e.1 ≠ d e.2) ∧
            ∃ a : Fin t → Q, (∀ e ∈ H, a e.1 ≠ a e.2) ∧
              ∀ e ∈ X, d e.1 ≠ a e.2) ↔
          ∃ s : Equiv.Perm Q, ∀ v : V, d v = s (c v)
    (∀ e ∈ E, e.1 < e.2 ∧ block e.1 = block e.2 ∧ c e.1 ≠ c e.2) →
    (∀ i : J, q ≤ ((verts.filter (fun v => block v ≠ i)).image c).card + 1) →
    ∀ h b : Nat, (feasible h b ↔
      ∃ (D : Finset Q) (B : Finset (V × Q)), D.card ≤ h ∧ B.card ≤ b ∧
        (∀ e ∈ B, e.2 ∈ D ∧ c e.1 ≠ e.2) ∧
        ∀ (i : J) (d : V → Q), localOK i d →
          (∀ e ∈ B, block e.1 = i → d e.1 ≠ e.2) →
          ∀ v : V, block v = i → d v = c v) := by
  classical
  intro q n m _ Q V J E block c verts localOK feasible same outside h b
  constructor
  · rintro ⟨t, ht, H, X, _, hX, select⟩
    obtain ⟨_,a,properA,incA⟩ := (select c).mpr ⟨Equiv.refl Q,fun _ => rfl⟩
    let D : Finset Q := Finset.univ.image a
    let B : Finset (V × Q) := X.image (fun e => (e.1,a e.2))
    have cd : D.card ≤ t := by simpa [D] using (Finset.card_image_le (s := Finset.univ) (f := a))
    refine ⟨D,B,cd.trans ht,Finset.card_image_le.trans hX,?_,?_⟩
    · intro e he
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
      exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),incA i hi⟩
    · intro i d loc bans
      let w (v : V) : Q := if block v = i then d v else c v
      have fitE (e : V × V) (he : e ∈ E) : w e.1 ≠ w e.2 := by
        have eq := (same e he).2.1
        by_cases hh : block e.1 = i
        · have hh' : block e.2 = i := eq.symm.trans hh
          simpa [w,hh,hh'] using loc e he hh
        · have hh' : block e.2 ≠ i := fun x => hh (eq.trans x)
          simpa [w,hh,hh'] using (same e he).2.2
      have fitX (e : V × Fin t) (he : e ∈ X) : w e.1 ≠ a e.2 := by
        by_cases hh : block e.1 = i
        · simpa [w,hh] using bans (e.1,a e.2) (Finset.mem_image_of_mem _ he) hh
        · simpa [w,hh] using incA e he
      obtain ⟨s,hs⟩ := (select w).mp ⟨fitE,a,properA,fitX⟩
      have fixed : ∀ u : Q, s u = u := by
        let U : Finset V := Finset.univ.filter (fun v => block v ≠ i)
        let L : Finset Q := U.image c
        have bound : q ≤ L.card+1 := by
          have hh := outside i
          dsimp [verts] at hh
          unfold L U
          convert! hh
        apply fixes_all L bound
        intro u hu
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
        simpa [w,(Finset.mem_filter.mp hv).2] using (hs v).symm
      intro v hv
      simpa [w,hv,fixed] using hs v
  · rintro ⟨D,B,hD,hB,valid,unique⟩
    let t := D.card
    let index : Fin t ≃ D := Fintype.equivOfCardEq (by simp [t])
    let H : Finset (Fin t × Fin t) := Finset.univ.filter (fun e => e.1 < e.2)
    let encode (e : B) : V × Fin t := (e.1.1,index.symm ⟨e.1.2,(valid e.1 e.2).1⟩)
    let X := B.attach.image encode
    have cardX : X.card ≤ b := by
      exact (by simpa [X] using Finset.card_image_le (s := B.attach) (f := encode) : X.card ≤ B.card).trans hB
    refine ⟨t,hD,H,X,fun e he => (Finset.mem_filter.mp he).2,cardX,?_⟩
    intro d
    constructor
    · rintro ⟨properD,a,properA,properX⟩
      have injA : Function.Injective a := by
        intro i j eq
        rcases lt_trichotomy i j with lt | eq | lt
        · exact False.elim (properA (i,j) (by simp [H,lt]) eq)
        · exact eq
        · exact False.elim (properA (j,i) (by simp [H,lt]) eq.symm)
      obtain ⟨s,hs⟩ := Equiv.Perm.exists_extending_pair
        (fun i : Fin t => (index i).val) a (fun i j e => index.injective (Subtype.ext e)) injA
      let w (v : V) := s.symm (d v)
      have bans (e : V × Q) (he : e ∈ B) : w e.1 ≠ e.2 := by
        intro hh
        have hx := properX (encode ⟨e,he⟩) (Finset.mem_image_of_mem _ (Finset.mem_attach _ _))
        have ea : a (encode ⟨e,he⟩).2 = s e.2 := by
          simpa [encode] using (hs (index.symm ⟨e.2,(valid e he).1⟩)).symm
        exact hx (by rw [ea,← hh]; simp [w,encode])
      refine ⟨s,fun v => ?_⟩
      have hv := unique (block v) w (fun e he _ => fun eq => properD e he (s.symm.injective eq))
        (fun e he _ => bans e he) v rfl
      exact (s.apply_symm_apply (d v)).symm.trans (congrArg s hv)
    · rintro ⟨s,hs⟩
      refine ⟨fun e he hh => (same e he).2.2 (s.injective ((hs e.1).symm.trans (hh.trans (hs e.2)))),
        fun i => s (index i).val, ?_, ?_⟩
      · intro e he eq
        exact (Finset.mem_filter.mp he).2.ne (index.injective (Subtype.ext (s.injective eq)))
      · intro e he
        obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp he
        simpa [encode,hs] using (valid u.1 u.2).2

end PEqualNP.Outside.L_lib_3085_aux

theorem PEqualNP.Outside.L_lib_3085 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ q n m : Nat, 2 ≤ q →
  let Q := Fin q
  let V := Fin n
  let J := Fin m
  ∀ (E : Finset (V × V)) (block : V → J) (c : V → Q),
    let verts := (Finset.univ : Finset V)
    let colors := fun (i : J) => (verts.filter (fun v => block v = i)).image c
    let localOK := fun (i : J) (d : V → Q) =>
      ∀ e ∈ E, block e.1 = i → d e.1 ≠ d e.2
    let feasible := fun (h b : Nat) =>
      ∃ t : Nat, t ≤ h ∧ ∃ (H : Finset (Fin t × Fin t)) (X : Finset (V × Fin t)),
        (∀ e ∈ H, e.1 < e.2) ∧ X.card ≤ b ∧ ∀ d : V → Q,
          ((∀ e ∈ E, d e.1 ≠ d e.2) ∧
            ∃ a : Fin t → Q, (∀ e ∈ H, a e.1 ≠ a e.2) ∧
              ∀ e ∈ X, d e.1 ≠ a e.2) ↔
          ∃ s : Equiv.Perm Q, ∀ v : V, d v = s (c v)
    (∀ e ∈ E, e.1 < e.2 ∧ block e.1 = block e.2 ∧ c e.1 ≠ c e.2) →
    (∀ i : J, q ≤ ((verts.filter (fun v => block v ≠ i)).image c).card + 1) →
    0 < m → (∀ i : J, (colors i).Nonempty) →
    (∀ (i : J) (d : V → Q), localOK i d →
      ∃ s : Equiv.Perm Q, ∀ v : V, block v = i → d v = s (c v)) →
    let s := fun (i : J) => (colors i).card
    let links := (Finset.univ : Finset J).sum (fun i =>
      s i * (q - s i) + Nat.choose (s i) 2)
    let anchors := if ∃ a : Q, ∀ i : J, a ∈ colors i then q-1 else q
    ∀ h b : Nat, (feasible h b ↔ anchors ≤ h ∧ links ≤ b) := by
  intro q n m hq Q V J E block c verts colors localOK feasible same outside hm hne rigid s links
    anchors h b
  have hc := PEqualNP.Outside.L_lib_3085_aux.char q n m hq E block c same outside h b
  refine hc.trans ?_
  have memc : ∀ i y, y ∈ colors i ↔ ∃ v, block v = i ∧ c v = y := by
    intro i y
    simp [colors, verts]
  constructor
  · rintro ⟨D, B, hD, hB, valid, unique⟩
    -- swap lemma
    have hsw : ∀ i v x, block v = i → x ≠ c v → ∃ e ∈ B, block e.1 = i ∧
        ((c e.1 = c v ∧ e.2 = x) ∨ (c e.1 = x ∧ e.2 = c v)) := by
      intro i v x hv hx
      by_contra hno
      push_neg at hno
      have key := unique i (fun u => Equiv.swap (c v) x (c u))
        (fun e he _ heq => (same e he).2.2 ((Equiv.swap (c v) x).injective heq))
        (fun e he hb => by
          have hn := hno e he hb
          show Equiv.swap (c v) x (c e.1) ≠ e.2
          by_cases h1 : c e.1 = c v
          · rw [h1, Equiv.swap_apply_left]; exact fun h' => hn.1 h1 h'.symm
          · by_cases h2 : c e.1 = x
            · rw [h2, Equiv.swap_apply_right]; exact fun h' => hn.2 h2 h'.symm
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact (valid e he).2) v hv
      simp only [Equiv.swap_apply_left] at key
      exact hx key
    have fact1 : ∀ i, ∀ x, x ∉ colors i → x ∈ D := by
      intro i x hx
      obtain ⟨y, hy⟩ := hne i
      obtain ⟨v, hv, rfl⟩ := (memc i y).mp hy
      obtain ⟨e, he, hb, h1 | h1⟩ := hsw i v x hv (fun h' => hx (h' ▸ hy))
      · exact h1.2 ▸ (valid e he).1
      · exact absurd ((memc i x).mpr ⟨e.1, hb, h1.1⟩) hx
    have fact2 : ∀ i, ∀ y ∈ colors i, ∀ z ∈ colors i, y ≠ z → y ∈ D ∨ z ∈ D := by
      intro i y hy z _ hyz
      obtain ⟨v, hv, rfl⟩ := (memc i y).mp hy
      obtain ⟨e, he, hb, h1 | h1⟩ := hsw i v z hv (Ne.symm hyz)
      · exact Or.inr (h1.2 ▸ (valid e he).1)
      · exact Or.inl (h1.2 ▸ (valid e he).1)
    constructor
    · refine le_trans ?_ hD
      by_cases ha : ∃ a : Q, ∀ i : J, a ∈ colors i
      · have hanch : anchors = q - 1 := if_pos ha
        rw [hanch]
        have hc1 : Dᶜ.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro x hx z hz
          by_contra hxz
          rw [Finset.mem_compl] at hx hz
          let i0 : J := ⟨0, hm⟩
          have hx' : x ∈ colors i0 := by_contra fun h' => hx (fact1 i0 x h')
          have hz' : z ∈ colors i0 := by_contra fun h' => hz (fact1 i0 z h')
          rcases fact2 i0 x hx' z hz' hxz with h' | h'
          · exact hx h'
          · exact hz h'
        have := Finset.card_compl D
        simp only [Fintype.card_fin] at this
        have hDq : D.card ≤ q := by
          simpa using Finset.card_le_univ D
        omega
      · have hanch : anchors = q := if_neg ha
        rw [hanch]
        push_neg at ha
        have : (Finset.univ : Finset Q) ⊆ D := by
          intro x _
          obtain ⟨i, hi⟩ := ha x
          exact fact1 i x hi
        have := Finset.card_le_card this
        rwa [Finset.card_univ, Fintype.card_fin] at this
    · refine le_trans ?_ hB
      let F : J → Finset (Q × Q) := fun i =>
        (B.filter (fun e => block e.1 = i)).image (fun e => (c e.1, e.2))
      have memF : ∀ i v x, block v = i → (∃ e ∈ B, block e.1 = i ∧ c e.1 = c v ∧ e.2 = x) →
          (c v, x) ∈ F i := by
        intro i v x _ ⟨e, he, hb, h1, h2⟩
        simp only [F, Finset.mem_image, Finset.mem_filter]
        exact ⟨e, ⟨he, hb⟩, by rw [h1, h2]⟩
      have lowF : ∀ i, s i * (q - s i) + Nat.choose (s i) 2 ≤ (F i).card := by
        intro i
        let S := colors i
        let G := (F i).filter (fun p => p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2)
        have sub1 : S ×ˢ Sᶜ ⊆ F i := by
          intro p hp
          rw [Finset.mem_product, Finset.mem_compl] at hp
          obtain ⟨v, hv, hcv⟩ := (memc i p.1).mp hp.1
          have hx : p.2 ≠ c v := fun h' => hp.2 (h' ▸ hcv ▸ hp.1)
          obtain ⟨e, he, hb, h1 | h1⟩ := hsw i v p.2 hv hx
          · have := memF i v p.2 hv ⟨e, he, hb, h1.1, h1.2⟩
            rwa [hcv] at this
          · exact absurd ((memc i p.2).mpr ⟨e.1, hb, h1.1⟩) hp.2
        have sub2 : G ⊆ F i := Finset.filter_subset _ _
        have hdis : Disjoint (S ×ˢ Sᶜ) G := by
          rw [Finset.disjoint_left]
          intro p hp hpG
          rw [Finset.mem_product, Finset.mem_compl] at hp
          exact hp.2 (Finset.mem_filter.mp hpG).2.2.1
        have hG : S.card.choose 2 ≤ G.card := by
          apply PEqualNP.Outside.L_lib_3085_aux.choose_le
          intro p hp
          rw [Finset.mem_offDiag] at hp
          obtain ⟨hp1, hp2, hp12⟩ := hp
          obtain ⟨v, hv, hcv⟩ := (memc i p.1).mp hp1
          obtain ⟨e, he, hb, h1 | h1⟩ := hsw i v p.2 hv (hcv ▸ Ne.symm hp12)
          · apply Finset.mem_union_left
            have := memF i v p.2 hv ⟨e, he, hb, h1.1, h1.2⟩
            rw [hcv] at this
            exact Finset.mem_filter.mpr ⟨this, hp1, hp2, hp12⟩
          · apply Finset.mem_union_right
            obtain ⟨w, hw, hcw⟩ := (memc i p.2).mp hp2
            have := memF i w p.1 hw ⟨e, he, hb, h1.1.trans hcw.symm, h1.2.trans hcv⟩
            rw [hcw] at this
            refine Finset.mem_image.mpr ⟨(p.2, p.1), Finset.mem_filter.mpr
              ⟨this, hp2, hp1, Ne.symm hp12⟩, rfl⟩
        have hcard := Finset.card_le_card (Finset.union_subset sub1 sub2)
        rw [Finset.card_union_of_disjoint hdis, Finset.card_product, Finset.card_compl,
          Fintype.card_fin] at hcard
        show S.card * (q - S.card) + S.card.choose 2 ≤ (F i).card
        omega
      have hFB : ∀ i, (F i).card ≤ (B.filter (fun e => block e.1 = i)).card :=
        fun i => Finset.card_image_le
      calc links = ∑ i, (s i * (q - s i) + Nat.choose (s i) 2) := rfl
        _ ≤ ∑ i, (B.filter (fun e => block e.1 = i)).card :=
          Finset.sum_le_sum (fun i _ => (lowF i).trans (hFB i))
        _ = B.card := (Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)).symm
  · rintro ⟨ha, hl⟩
    obtain ⟨v0⟩ : Nonempty V := by
      obtain ⟨y, hy⟩ := hne ⟨0, hm⟩
      obtain ⟨v, _, _⟩ := (memc _ y).mp hy
      exact ⟨v⟩
    have general : ∀ (key : Q → ℕ), Function.Injective key → ∀ D : Finset Q,
        (∀ i, ∀ y ∈ colors i, ∀ z ∈ colors i, key z < key y → z ∈ D) →
        (∀ i, ∀ x, x ∉ colors i → x ∈ D) → D.card ≤ h →
        ∃ (D : Finset Q) (B : Finset (V × Q)), D.card ≤ h ∧ B.card ≤ b ∧
          (∀ e ∈ B, e.2 ∈ D ∧ c e.1 ≠ e.2) ∧
          ∀ (i : J) (d : V → Q), localOK i d →
            (∀ e ∈ B, block e.1 = i → d e.1 ≠ e.2) →
            ∀ v : V, block v = i → d v = c v := by
      intro key hk D hD1 hD2 hDh
      classical
      let rep : J → Q → V := fun i y =>
        if hy : ∃ v, block v = i ∧ c v = y then hy.choose else v0
      have hrep : ∀ i y, y ∈ colors i → block (rep i y) = i ∧ c (rep i y) = y := by
        intro i y hy
        have hy' := (memc i y).mp hy
        simp only [rep, dif_pos hy']
        exact hy'.choose_spec
      let P : J → Finset (Q × Q) := fun i =>
        (colors i ×ˢ (colors i)ᶜ) ∪ ((colors i).offDiag.filter (fun p => key p.2 < key p.1))
      let B : Finset (V × Q) :=
        Finset.univ.biUnion (fun i => (P i).image (fun p => (rep i p.1, p.2)))
      have memB : ∀ i y x, (y, x) ∈ P i → (rep i y, x) ∈ B := by
        intro i y x hp
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨(y, x), hp, rfl⟩⟩
      refine ⟨D, B, hDh, ?_, ?_, ?_⟩
      · refine (Finset.card_biUnion_le).trans (le_trans ?_ hl)
        refine Finset.sum_le_sum (fun i _ => Finset.card_image_le.trans ?_)
        refine (Finset.card_union_le _ _).trans ?_
        rw [Finset.card_product, Finset.card_compl, Fintype.card_fin]
        apply Nat.add_le_add_left
        apply PEqualNP.Outside.L_lib_3085_aux.le_choose
        · exact Finset.filter_subset _ _
        · intro p hp
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
          have := (Finset.mem_filter.mp hr).1
          rw [Finset.mem_offDiag] at this ⊢
          exact ⟨this.2.1, this.1, Ne.symm this.2.2⟩
        · rw [Finset.disjoint_left]
          intro p hp hp'
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp'
          have h1 := (Finset.mem_filter.mp hp).2
          have h2 := (Finset.mem_filter.mp hr).2
          simp only [Prod.fst_swap, Prod.snd_swap] at h1
          omega
      · intro e he
        obtain ⟨i, _, he⟩ := Finset.mem_biUnion.mp he
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
        rcases Finset.mem_union.mp hp with hp | hp
        · rw [Finset.mem_product, Finset.mem_compl] at hp
          refine ⟨hD2 i p.2 hp.2, ?_⟩
          rw [(hrep i p.1 hp.1).2]
          exact fun h' => hp.2 (h' ▸ hp.1)
        · rw [Finset.mem_filter, Finset.mem_offDiag] at hp
          refine ⟨hD1 i p.1 hp.1.1 p.2 hp.1.2.1 hp.2, ?_⟩
          rw [(hrep i p.1 hp.1.1).2]
          exact hp.1.2.2
      · intro i d loc bans v hv
        obtain ⟨σ, hσ⟩ := rigid i d loc
        have mono : ∀ y ∈ colors i, σ y ∈ colors i ∧ key y ≤ key (σ y) := by
          intro y hy
          have hr := hrep i y hy
          have hd : d (rep i y) = σ y := by rw [hσ _ hr.1, hr.2]
          have hin : σ y ∈ colors i := by
            by_contra hn
            have := bans _ (memB i y (σ y) (Finset.mem_union_left _
              (Finset.mem_product.mpr ⟨hy, Finset.mem_compl.mpr hn⟩))) hr.1
            exact this hd
          refine ⟨hin, ?_⟩
          by_contra hlt
          push_neg at hlt
          have hne' : y ≠ σ y := fun h' => by rw [← h'] at hlt; exact lt_irrefl _ hlt
          have := bans _ (memB i y (σ y) (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hy, hin, hne'⟩, hlt⟩))) hr.1
          exact this hd
        have hcv : c v ∈ colors i := (memc i (c v)).mpr ⟨v, hv, rfl⟩
        rw [hσ v hv]
        exact PEqualNP.Outside.L_lib_3085_aux.fix_of_mono _ σ key hk mono (c v) hcv
    by_cases hx : ∃ a : Q, ∀ i : J, a ∈ colors i
    · obtain ⟨a, ha'⟩ := hx
      have hanch : anchors = q - 1 := if_pos ⟨a, ha'⟩
      let key : Q → ℕ := fun y => if y = a then q else y.val
      have hk : Function.Injective key := by
        intro y z hyz
        simp only [key] at hyz
        split_ifs at hyz with h1 h2 h2
        · exact h1.trans h2.symm
        · exact absurd hyz (ne_of_gt z.isLt)
        · exact absurd hyz (ne_of_lt y.isLt)
        · exact Fin.ext hyz
      refine general key hk (Finset.univ.erase a) ?_ ?_ ?_
      · intro i y _ z _ hlt
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro hza
        have h1 : key z = q := by simp [key, hza]
        have : key y ≤ q := by
          simp only [key]; split_ifs
          · exact le_rfl
          · exact y.isLt.le
        omega
      · intro i x hx
        exact Finset.mem_erase.mpr ⟨fun h' => hx (h' ▸ ha' i), Finset.mem_univ _⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
    · have hanch : anchors = q := if_neg hx
      refine general (fun y => y.val) (fun y z h' => Fin.ext h') Finset.univ
        (fun _ _ _ _ _ _ => Finset.mem_univ _) (fun _ _ _ => Finset.mem_univ _) ?_
      rw [Finset.card_univ, Fintype.card_fin]
      omega
