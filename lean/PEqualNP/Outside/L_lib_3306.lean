import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3306_aux

open BigOperators

abbrev C := Fin 3
abbrev P (m : Nat) := Fin (3*m)
abbrev V (m : Nat) (H : Type) := P m ⊕ H

noncomputable def fil {A : Type} (S : Finset A) (p : A → Prop) : Finset A :=
  @Finset.filter A p (fun _ => Classical.propDecidable _) S

theorem mem_fil {A : Type} {S : Finset A} {p : A → Prop} {x : A} :
    x∈fil S p ↔ x∈S ∧ p x :=
  @Finset.mem_filter A p (fun _ => Classical.propDecidable _) S x

theorem mem_all {A : Type} [Fintype A] {p : A → Prop} {x : A} :
    x∈fil Finset.univ p ↔ p x := mem_fil.trans (and_iff_right (Finset.mem_univ _))

theorem card_fil {A : Type} (S : Finset A) (p : A → Prop) :
    (fil S p).card = ∑ x ∈ S, @ite Nat (p x) (Classical.propDecidable _) 1 0 := by
  let dp : DecidablePred p := fun _ => Classical.propDecidable _
  change (@Finset.filter A p dp S).card = _
  rw [← Finset.sum_filter]
  simp

theorem transpose {A B : Type} (S : Finset A) (T : Finset B) (p : A → B → Prop) :
    (∑ x ∈ S, (fil T (p x)).card) = ∑ y ∈ T, (fil S (fun x => p x y)).card := by
  simp only [card_fil]
  exact Finset.sum_comm

def Proper {A : Type} (G : SimpleGraph A) (c : A → C) : Prop :=
  ∀ u v, G.Adj u v → c u ≠ c v

def Fits {m : Nat} {H : Type} (G : SimpleGraph (V m H)) : Prop :=
  ∀ S : Finset (P m), S.card ≤ 2*m ↔
    ∃ (col : V m H → C) (a : C), Proper G col ∧ ∀ i∈S, col (.inl i) ≠ a

noncomputable def ports {m : Nat} {H : Type} (G : SimpleGraph (V m H)) (x : H) :
    Finset (P m) := fil Finset.univ (fun i => G.Adj (.inr x) (.inl i))

noncomputable def near {m : Nat} {H : Type} [Fintype H] (G : SimpleGraph (V m H)) (i : P m) :
    Finset H := fil Finset.univ (fun x => G.Adj (.inl i) (.inr x))

noncomputable def nbr {m : Nat} {H : Type} [Fintype H] (G : SimpleGraph (V m H)) (x : H) :
    Finset H := fil Finset.univ (fun y => G.Adj (.inr x) (.inr y))

noncomputable def full {m : Nat} {H : Type} [Fintype H] (G : SimpleGraph (V m H)) (v : V m H) :
    Finset (V m H) := fil Finset.univ (G.Adj v)

theorem in_ports {m : Nat} {H : Type} {G : SimpleGraph (V m H)} {i : P m} {x : H} :
    i∈ports G x ↔ G.Adj (.inr x) (.inl i) := mem_all

theorem in_near {m : Nat} {H : Type} [Fintype H] {G : SimpleGraph (V m H)} {i : P m} {x : H} :
    x∈near G i ↔ G.Adj (.inl i) (.inr x) := mem_all

theorem in_nbr {m : Nat} {H : Type} [Fintype H] {G : SimpleGraph (V m H)} {x y : H} :
    y∈nbr G x ↔ G.Adj (.inr x) (.inr y) := mem_all

theorem in_full {m : Nat} {H : Type} [Fintype H] {G : SimpleGraph (V m H)} {v w : V m H} :
    w∈full G v ↔ G.Adj v w := mem_all

def extra {m : Nat} {H : Type} : V m H → Nat
  | .inl _ => 1
  | .inr _ => 0

def Bounded {m : Nat} {H : Type} [Fintype H] (G : SimpleGraph (V m H)) (D : Nat) : Prop :=
  ∀ v, (full G v).card + extra v ≤ D

theorem full_right {m : Nat} {H : Type} [Fintype H] (G : SimpleGraph (V m H)) (x : H) :
    (full G (.inr x)).card = (ports G x).card+(nbr G x).card := by
  suffices eq : full G (.inr x) = (ports G x).disjSum (nbr G x) by rw [eq,Finset.card_disjSum]
  ext z
  cases z <;> simp [full,ports,nbr,mem_all]

theorem near_le {m D : Nat} {H : Type} [Fintype H] {G : SimpleGraph (V m H)} (h : Bounded G D)
    (i : P m) : (near G i).card ≤ D-1 := by
  have hl := h (.inl i)
  have he : (near G i).card ≤ (full G (.inl i)).card := by
    apply Finset.card_le_card_of_injOn (f := Sum.inr)
    · intro x hx
      exact in_full.mpr (in_near.mp hx)
    · intro x hx y hy e
      exact Sum.inr.inj e
  change (full G (Sum.inl i)).card + 1 ≤ D at hl
  omega

noncomputable def fiber {m : Nat} {H : Type} (c : V m H → C) (a : C) : Finset (P m) :=
  fil Finset.univ (fun i => c (.inl i)=a)

theorem in_fiber {m : Nat} {H : Type} {c : V m H → C} {a : C} {i : P m} :
    i∈fiber c a ↔ c (.inl i)=a := mem_all

theorem balance {m : Nat} {H : Type} {G : SimpleGraph (V m H)} (hg : Fits G)
    {c : V m H → C} (hc : Proper G c) (a : C) : (fiber c a).card=m := by
  classical
  have low (b : C) : m ≤ (fiber c b).card := by
    let S := (Finset.univ : Finset (P m)) \ fiber c b
    have h := (hg S).mpr ⟨c,b,hc,fun i hi eq => (Finset.mem_sdiff.mp hi).2 (in_fiber.mpr eq)⟩
    dsimp [S] at h
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin] at h
    omega
  have k := transpose (Finset.univ : Finset C) (Finset.univ : Finset (P m))
    (fun b i => c (.inl i)=b)
  have eq (i : P m) : fil (Finset.univ : Finset C) (fun b => c (.inl i)=b) = {c (.inl i)} := by
    ext b
    exact mem_all.trans (eq_comm.trans Finset.mem_singleton.symm)
  simp only [eq,Finset.card_singleton,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,
    Fintype.card_fin,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at k
  have a0 := low 0
  have a1 := low 1
  have a2 := low 2
  change (fiber c 0).card + ((fiber c 1).card + (fiber c 2).card)=3*m at k
  fin_cases a
  · change (fiber c 0).card=m
    omega
  · change (fiber c 1).card=m
    omega
  · change (fiber c 2).card=m
    omega

theorem immovable {m : Nat} {H : Type} {G : SimpleGraph (V m H)} (hf : Fits G)
    {c d : V m H → C} (hc : Proper G c) (hd : Proper G d) (i : P m)
    (he : ∀ j : P m, j≠i → d (.inl j)=c (.inl j)) : d (.inl i)=c (.inl i) := by
  by_contra hn
  let a := c (.inl i)
  have su : fiber d a ⊆ fiber c a := by
    intro j hj
    have hj' : d (.inl j)=a := in_fiber.mp hj
    have ne : j≠i := fun e => by subst j; exact hn hj'
    exact in_fiber.mpr ((he j ne).symm.trans hj')
  have eq := Finset.eq_of_subset_of_card_le su (by rw [balance hf hd,balance hf hc])
  have hh : i∈fiber d a := by rw [eq]; exact in_fiber.mpr rfl
  exact hn (in_fiber.mp hh)

theorem frozen {m : Nat} {H : Type} {G : SimpleGraph (V m H)} (hf : Fits G)
    {c : V m H → C} (hc : Proper G c) (i : P m) (a : C) (ha : c (.inl i)≠a) :
    ∃ v, G.Adj (.inl i) v ∧ c v=a := by
  classical
  by_contra hn
  let d (v : V m H) := if v=Sum.inl i then a else c v
  have hd : Proper G d := by
    intro u v huv
    by_cases eu : u=Sum.inl i
    · subst u
      have ev : v≠Sum.inl i := (G.ne_of_adj huv).symm
      simp only [d,ite_eq_left rfl,ite_eq_right ev]
      exact fun he => hn ⟨v,huv,he.symm⟩
    · by_cases ev : v=Sum.inl i
      · subst v
        simp only [d,ite_eq_left rfl,ite_eq_right eu]
        exact fun he => hn ⟨u,G.adj_symm huv,he⟩
      · simpa only [d,ite_eq_right eu,ite_eq_right ev] using hc u v huv
  have h := immovable hf hc hd i (fun j hj => by simp [d,hj])
  exact ha (by simpa [d] using h.symm)

theorem mask_exists {m : Nat} (A B : Finset (P m))
    (ab : Disjoint A B) (ha : A.card≤m) (hb : B.card≤2*m) :
    ∃ T : Finset (P m), T.card=m ∧ A⊆T ∧ Disjoint T B := by
  classical
  let U := (Finset.univ : Finset (P m)) \ B
  have su : A⊆U := fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => Finset.disjoint_left.mp ab hx h⟩
  have uc : U.card=3*m-B.card := by
    simp only [U,Finset.card_sdiff_of_subset (Finset.subset_univ B),Finset.card_univ,Fintype.card_fin]
  have le : m-A.card ≤ (U\A).card := by
    rw [Finset.card_sdiff_of_subset su,uc]
    omega
  obtain ⟨R,hr,qr⟩ := Finset.exists_subset_card_eq le
  have dis : Disjoint A R := Finset.disjoint_left.mpr (fun x hx hy => (Finset.mem_sdiff.mp (hr hy)).2 hx)
  refine ⟨A∪R,by rw [Finset.card_union_of_disjoint dis,qr]; omega,Finset.subset_union_left,?_⟩
  exact Finset.disjoint_left.mpr fun x hx hxB => by
    have inU : x∈U := (Finset.mem_union.mp hx).elim (fun h => su h) (fun h => (Finset.mem_sdiff.mp (hr h)).1)
    exact (Finset.mem_sdiff.mp inU).2 hxB

theorem witness {m : Nat} {H : Type} {G : SimpleGraph (V m H)} (hf : Fits G)
    (T : Finset (P m)) (ht : T.card=m) :
    ∃ (col : V m H → C) (a : C), Proper G col ∧ ∀ i, col (.inl i)=a ↔ i∈T := by
  classical
  let S := (Finset.univ : Finset (P m)) \ T
  have hc : S.card ≤ 2*m := by
    simp only [S,Finset.card_sdiff_of_subset (Finset.subset_univ T),Finset.card_univ,Fintype.card_fin,ht]
    omega
  obtain ⟨col,a,hp,hs⟩ := (hf S).mp hc
  have sub : fiber col a ⊆ T := fun i hi => by
    by_contra hn
    exact hs i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩) (in_fiber.mp hi)
  have eq : fiber col a=T := Finset.eq_of_subset_of_card_le sub (by rw [ht,balance hf hp])
  refine ⟨col,a,hp,fun i => in_fiber.symm.trans ?_⟩
  rw [eq]

theorem no_port_edge {m : Nat} {H : Type} {G : SimpleGraph (V m H)} (hm : 2≤m)
    (hf : Fits G) (i j : P m) : ¬ G.Adj (.inl i) (.inl j) := by
  classical
  have le : ({i,j} : Finset (P m)).card ≤ m := (Finset.card_insert_le _ _).trans (by simp; omega)
  obtain ⟨T,ht,hs,_⟩ := mask_exists {i,j} ∅ (by simp) le (by simp)
  obtain ⟨c,a,hc,eq⟩ := witness hf T ht
  intro h
  exact hc _ _ h (((eq i).mpr (hs (by simp))).trans ((eq j).mpr (hs (by simp))).symm)

theorem forced_hidden {m : Nat} {H : Type} [Fintype H] {G : SimpleGraph (V m H)}
    (hm : 2≤m) (hf : Fits G) {c : V m H → C} (hc : Proper G c) (i : P m) (a : C)
    (ha : c (.inl i)≠a) : ∃ x∈near G i, c (.inr x)=a := by
  obtain ⟨v,hv,eq⟩ := frozen hf hc i a ha
  cases v with
  | inl j => exact (no_port_edge hm hf i j hv).elim
  | inr x => exact ⟨x,in_near.mpr hv,eq⟩

def Separates {A B : Type} [DecidableEq A] (row : B → Finset A) (k : Nat)
    (Q : Finset A) (Z : Finset B) : Prop :=
  ∀ i∈Q, ∀ T : Finset A, T⊆Q.erase i → T.card≤k → ∃ x∈Z, i∈row x ∧ Disjoint T (row x)

theorem graph_separates {m : Nat} {H : Type} [Fintype H] {G : SimpleGraph (V m H)}
    (hm : 2≤m) (hf : Fits G) : Separates (ports G) m Finset.univ Finset.univ := by
  intro i hi T sub sz
  have ni : i∉T := fun h => (Finset.mem_erase.mp (sub h)).1 rfl
  obtain ⟨S,hs,st,dj⟩ := mask_exists T {i}
    (Finset.disjoint_left.mpr (fun j hj hj' => ni ((Finset.mem_singleton.mp hj').symm ▸ hj))) sz
    (by simp; omega)
  obtain ⟨c,a,hc,eq⟩ := witness hf S hs
  obtain ⟨x,hx,hc'⟩ := forced_hidden hm hf hc i a
    (fun e => Finset.disjoint_left.mp dj ((eq i).mp e) (Finset.mem_singleton_self i))
  exact ⟨x,Finset.mem_univ _,in_ports.mpr (G.adj_symm (in_near.mp hx)),
    Finset.disjoint_left.mpr (fun j hj hj' => hc _ _ (in_ports.mp hj') (hc'.trans ((eq j).mpr (st hj)).symm))⟩

def Private {A B : Type} (row : B → Finset A) (Q : Finset A) (i : A) (x : B) : Prop :=
  i∈row x ∧ ∀ j∈Q, j∈row x → j=i

theorem many_rows {A B : Type} [DecidableEq A] {row : B → Finset A} {k : Nat}
    {Q : Finset A} {Z : Finset B} (hs : Separates row k Q Z) {i : A} (hi : i∈Q)
    (no : ¬∃ x∈Z, Private row Q i x) : k < (fil Z (fun x => i∈row x)).card := by
  classical
  by_contra hle
  let F := fil Z (fun x => i∈row x)
  have sel (x : F) : ∃ j∈Q.erase i, j∈row x := by
    by_contra h
    obtain ⟨hz,hr⟩ := mem_fil.mp x.property
    refine no ⟨x.val,hz,hr,fun j hj hj' => ?_⟩
    by_contra ne
    exact h ⟨j,Finset.mem_erase.mpr ⟨ne,hj⟩,hj'⟩
  let f (x : F) := (sel x).choose
  let T := (Finset.univ : Finset F).image f
  have sub : T⊆Q.erase i := by
    intro j hj
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hj
    exact (sel x).choose_spec.1
  have cap : T.card≤k := Finset.card_image_le.trans (by simpa using Nat.le_of_not_gt hle)
  obtain ⟨x,hx,hr,dj⟩ := hs i hi T sub cap
  let X : F := ⟨x,mem_fil.mpr ⟨hx,hr⟩⟩
  exact Finset.disjoint_left.mp dj (Finset.mem_image.mpr ⟨X,Finset.mem_univ _,rfl⟩) (sel X).choose_spec.2

theorem private_count {A B : Type} {row : B → Finset A} {Q : Finset A} {Z : Finset B}
    (hs : ∀ i∈Q, ∃ x∈Z, Private row Q i x) : Q.card≤Z.card := by
  classical
  let f (i : Q) : Z := ⟨(hs i i.property).choose,(hs i i.property).choose_spec.1⟩
  have inj : Function.Injective f := by
    intro i j e
    have h := (hs i i.property).choose_spec.2.2 j j.property
    have k : j.val∈row (f j).val := (hs j j.property).choose_spec.2.1
    rw [← e] at k
    exact Subtype.ext (h k).symm
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

def tri : Nat → Nat
  | 0 => 1
  | k+1 => tri k+(k+2)

theorem cover_free_bound {A B : Type} [DecidableEq A] (row : B → Finset A)
    (k : Nat) (Q : Finset A) (Z : Finset B) (hs : Separates row k Q Z) :
    min Q.card (tri k) ≤ Z.card := by
  classical
  induction k generalizing Q Z with
  | zero =>
    by_cases q : Q.Nonempty
    · obtain ⟨i,hi⟩ := q
      obtain ⟨x,hx,_⟩ := hs i hi ∅ (Finset.empty_subset _) (by simp)
      exact (min_le_right _ _).trans (Finset.card_pos.mpr ⟨x,hx⟩)
    · have eq : Q.card=0 := Nat.eq_zero_of_not_pos fun p => q (Finset.card_pos.mp p)
      simp [eq]
  | succ k ih =>
    by_cases h : ∀ i∈Q, ∃ x∈Z, Private row Q i x
    · exact (min_le_left _ _).trans (private_count h)
    · obtain ⟨i,hi⟩ := not_forall.mp h
      have iq : i∈Q := by by_contra ne; exact hi (fun m => (ne m).elim)
      have hn : ¬∃ x∈Z, Private row Q i x := fun e => hi (fun _ => e)
      let F := fil Z (fun x => i∈row x)
      have fsub : F⊆Z := fun x hx => (mem_fil.mp hx).1
      have big : k+1<F.card := many_rows hs iq hn
      have rem : Separates row k (Q.erase i) (Z\F) := by
        intro j hj T sub sz
        have hji := Finset.mem_erase.mp hj
        have su : insert i T ⊆ Q.erase j := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact Finset.mem_erase.mpr ⟨hji.1.symm,iq⟩
          · obtain ⟨nz,hz'⟩ := Finset.mem_erase.mp (sub hz)
            exact Finset.mem_erase.mpr ⟨nz,(Finset.mem_erase.mp hz').2⟩
        obtain ⟨x,hx,hr,dj⟩ := hs j hji.2 _ su ((Finset.card_insert_le _ _).trans (by omega))
        have ni : i∉row x := fun hm => Finset.disjoint_left.mp dj (Finset.mem_insert_self _ _) hm
        exact ⟨x,Finset.mem_sdiff.mpr ⟨hx,fun h => ni (mem_fil.mp h).2⟩,hr,
          Finset.disjoint_left.mpr fun z hz hz' => Finset.disjoint_left.mp dj (Finset.mem_insert_of_mem hz) hz'⟩
      have ib := ih _ _ rem
      rw [Finset.card_erase_of_mem iq,Finset.card_sdiff_of_subset fsub] at ib
      have fcap := Finset.card_le_card fsub
      have qp := Finset.card_pos.mpr ⟨i,iq⟩
      by_cases qt : Q.card-1≤tri k
      · rw [min_eq_left qt] at ib
        exact (min_le_left _ _).trans (by omega)
      · rw [min_eq_right (by omega : tri k≤Q.card-1)] at ib
        exact (min_le_right _ _).trans (by simp only [tri]; omega)

theorem tri_ge (m : Nat) (hm : 2≤m) : 3*m≤tri m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases h : k=1
    · subst k
      decide
    · have hk := ih (by omega)
      simp only [tri]
      omega

theorem general_bound {m : Nat} {H : Type} [Fintype H] {G : SimpleGraph (V m H)}
    (hm : 2≤m) (hf : Fits G) : 3*m≤Fintype.card H := by
  simpa only [Finset.card_univ,Fintype.card_fin,min_eq_left (tri_ge m hm)] using
    (cover_free_bound (ports G) m Finset.univ Finset.univ (graph_separates hm hf))

theorem near_ports {m : Nat} {H : Type} [Fintype H] {G : SimpleGraph (V m H)} {i : P m} {x : H} :
    x∈near G i ↔ i∈ports G x :=
  in_near.trans ⟨fun h => in_ports.mpr (G.adj_symm h),fun h => G.adj_symm (in_ports.mp h)⟩

theorem private_at {m D : Nat} {H : Type} [Fintype H] {G : SimpleGraph (V m H)}
    (hm : 2≤m) (hf : Fits G) (hb : Bounded G D) (hm' : D-1≤m) (i : P m) :
    ∃ x, ports G x={i} := by
  have ex : ∃ x∈(Finset.univ : Finset H), Private (ports G) Finset.univ i x := by
    by_contra no
    have h := many_rows (graph_separates hm hf) (Finset.mem_univ i) no
    have e : fil Finset.univ (fun x => i∈ports G x) = near G i := by
      ext x
      exact mem_all.trans near_ports.symm
    exact (Nat.not_lt_of_ge ((near_le hb i).trans hm')) (e ▸ h)
  obtain ⟨x,_,hi,hx⟩ := ex
  refine ⟨x,?_⟩
  ext j
  exact ⟨fun hj => Finset.mem_singleton.mpr (hx j (Finset.mem_univ _) hj),
    fun hj => by rw [Finset.mem_singleton.mp hj]; exact hi⟩

theorem third : ∀ a b : C, ∃ c : C, c≠a ∧ c≠b := by decide +kernel

theorem hidden_cap {m D : Nat} {H : Type} [Fintype H] {G : SimpleGraph (V m H)}
    (hb : Bounded G D) (x : H) : (ports G x).card+(nbr G x).card≤D := by
  have hh := hb (.inr x)
  simpa only [full_right,extra,Nat.add_zero] using hh

theorem helper_pair {m D : Nat} {H : Type} [Fintype H] {G : SimpleGraph (V m H)}
    (hm : 2≤m) (hf : Fits G) (hD : 3≤D) (hm' : D-1≤m) (ht : (D-1)*(D-2)≤m)
    (hb : Bounded G D) (i : P m) :
    ∃ x y : H, x≠y ∧ ports G x={i} ∧ i∈ports G y ∧ (ports G y).card<D := by
  classical
  obtain ⟨x,hx⟩ := private_at hm hf hb hm' i
  have xi : i∈ports G x := hx ▸ Finset.mem_singleton_self i
  let R := (near G i).erase x
  let U := R.biUnion (fun y => (ports G y).erase i)
  have rcap : R.card≤D-2 := by
    dsimp [R]
    rw [Finset.card_erase_of_mem (near_ports.mpr xi)]
    have h := near_le hb i
    omega
  by_contra no
  have sat (y : H) (hy : y∈R) : (ports G y).card=D := by
    obtain ⟨ne,ny⟩ := Finset.mem_erase.mp hy
    have cap := hidden_cap hb y
    by_cases lt : (ports G y).card<D
    · exact (no ⟨x,y,ne.symm,hx,near_ports.mp ny,lt⟩).elim
    · omega
  have edge_out (y : H) (hy : y∈R) (z : H) : ¬G.Adj (.inr y) (.inr z) := by
    intro e
    have cap := hidden_cap hb y
    rw [sat y hy] at cap
    have pos := Finset.card_pos.mpr ⟨z,in_nbr.mpr e⟩
    omega
  have hU : U.card≤m := calc
    _ ≤ ∑ y ∈ R, ((ports G y).erase i).card := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ R, (D-1) := Finset.sum_le_sum (fun y hy => by
      rw [Finset.card_erase_of_mem (near_ports.mp (Finset.mem_erase.mp hy).2),sat y hy])
    _ = (D-1)*R.card := by simp [Nat.mul_comm]
    _ ≤ (D-1)*(D-2) := Nat.mul_le_mul_left _ rcap
    _ ≤ m := ht
  have iU : i∉U := by
    intro h
    obtain ⟨y,_,hy⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_erase.mp hy).1 rfl
  obtain ⟨T,ts,sub,dj⟩ := mask_exists U {i}
    (Finset.disjoint_left.mpr (fun j hj h => iU ((Finset.mem_singleton.mp h).symm ▸ hj)))
    hU (by simp; omega)
  obtain ⟨col,a,hp,atT⟩ := witness hf T ts
  let b := col (.inl i)
  have ba : b≠a := fun e => Finset.disjoint_left.mp dj ((atT i).mp e) (Finset.mem_singleton_self i)
  have other (y : H) (hy : y∈R) (j : P m) (hj : j≠i) (ha : j∈ports G y) :
      col (.inl j)=a := (atT j).mpr (sub (Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_erase.mpr ⟨hj,ha⟩⟩))
  have xc : col (.inr x)=a := by
    obtain ⟨y,hy,e⟩ := forced_hidden hm hf hp i a ba
    by_cases yx : y=x
    · exact yx ▸ e
    · have yr : y∈R := Finset.mem_erase.mpr ⟨yx,hy⟩
      have pos : 0<((ports G y).erase i).card := by
        rw [Finset.card_erase_of_mem (near_ports.mp hy),sat y yr]
        omega
      obtain ⟨j,hj⟩ := Finset.card_pos.mp pos
      obtain ⟨jn,jp⟩ := Finset.mem_erase.mp hj
      exact False.elim (hp _ _ (in_ports.mp jp) (e.trans (other y yr j jn jp).symm))
  obtain ⟨d,da,db⟩ := third a b
  let new : V m H → C := Sum.elim (fun j => if j=i then d else col (.inl j))
    (fun y => if y∈R then b else col (.inr y))
  have xR : x∉R := fun h => (Finset.mem_erase.mp h).1 rfl
  have mixed (j : P m) (y : H) (e : G.Adj (.inl j) (.inr y)) :
      new (.inl j)≠new (.inr y) := by
    by_cases ji : j=i
    · subst j
      by_cases yx : y=x
      · subst y
        simpa [new,xR,xc] using da
      · have yr : y∈R := Finset.mem_erase.mpr ⟨yx,in_near.mpr e⟩
        simpa [new,yr] using db
    · by_cases hy : y∈R
      · have ja := other y hy j ji (in_ports.mpr (G.adj_symm e))
        simpa only [new,Sum.elim_inl,Sum.elim_inr,ite_eq_right ji,ite_eq_left hy,ja] using ba.symm
      · simpa only [new,Sum.elim_inl,Sum.elim_inr,ite_eq_right ji,ite_eq_right hy] using hp _ _ e
  have pn : Proper G new := by
    intro v w e
    rcases v with j|y <;> rcases w with k|z
    · exact (no_port_edge hm hf j k e).elim
    · exact mixed j z e
    · exact (mixed k y (G.adj_symm e)).symm
    · have yn : y∉R := fun hy => edge_out y hy z e
      have zn : z∉R := fun hz => edge_out z hz y (G.adj_symm e)
      simpa only [new,Sum.elim_inr,ite_eq_right yn,ite_eq_right zn] using hp _ _ e
  have same := immovable hf hp pn i (fun j hj => by simp [new,hj])
  exact db (by simpa [new,b] using same)

theorem weighted_bound {m D : Nat} {H : Type} [Fintype H] {G : SimpleGraph (V m H)}
    (hD : 3≤D) (hb : ∀ i : P m, ∃ x y : H, x≠y ∧ ports G x={i} ∧
      i∈ports G y ∧ (ports G y).card<D) : D*(3*m)≤(D-1)*Fintype.card H := by
  classical
  let A := fil Finset.univ (fun x : H => (ports G x).card=1)
  let K := fil Finset.univ (fun x : H => (ports G x).card<D)
  let R := K\A
  have a_mem (x : H) : x∈A ↔ (ports G x).card=1 := mem_all
  have k_mem (x : H) : x∈K ↔ (ports G x).card<D := mem_all
  have AK : A⊆K := fun x hx => (k_mem x).mpr (by rw [(a_mem x).mp hx]; omega)
  have cover : A∪R=K := by
    ext x
    rw [Finset.mem_union,show x∈R ↔ x∈K ∧ x∉A from Finset.mem_sdiff]
    refine ⟨fun h => h.elim (fun h => AK h) And.left,fun h => ?_⟩
    by_cases hx : x∈A
    · exact Or.inl hx
    · exact Or.inr ⟨h,hx⟩
  have dj : Disjoint A R := Finset.disjoint_left.mpr fun x hx hr => (Finset.mem_sdiff.mp hr).2 hx
  have ac : 3*m≤A.card := by
    have f (i : P m) (_ : i∈(Finset.univ : Finset (P m))) :
        ∃ x∈A, Private (ports G) Finset.univ i x := by
      obtain ⟨x,y,_,px,_,_⟩ := hb i
      exact ⟨x,(a_mem x).mpr (by simp [px]),by simp [Private,px]⟩
    simpa only [Finset.card_univ,Fintype.card_fin] using private_count f
  have at_least (i : P m) : 2≤(fil K (fun x => i∈ports G x)).card := by
    obtain ⟨x,y,ne,px,py,ky⟩ := hb i
    have xA : x∈A := (a_mem x).mpr (by simp [px])
    have su : ({x,y} : Finset H) ⊆ fil K (fun z => i∈ports G z) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact mem_fil.mpr ⟨AK xA,by simp [px]⟩
      · obtain rfl := Finset.mem_singleton.mp hz
        exact mem_fil.mpr ⟨(k_mem _).mpr ky,py⟩
    have e : ({x,y} : Finset H).card=2 := by simp [ne]
    exact e ▸ Finset.card_le_card su
  have filt (x : H) : fil Finset.univ (fun i => i∈ports G x) = ports G x := by
    ext i
    exact mem_all
  have low : 2*(3*m)≤∑ x ∈ K, (ports G x).card := calc
    2*(3*m) = ∑ _i : P m, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ i : P m, (fil K (fun x => i∈ports G x)).card :=
      Finset.sum_le_sum (fun i _ => at_least i)
    _ = _ := by
      simpa only [filt] using transpose (Finset.univ : Finset (P m)) K (fun i x => i∈ports G x)
  have up : (∑ x ∈ K, (ports G x).card) ≤ A.card+(D-1)*R.card := by
    have hs : (∑ x∈A,(ports G x).card) = A.card := calc
      _ = ∑ _x ∈ A, 1 := Finset.sum_congr rfl (fun x hx => (a_mem x).mp hx)
      _ = _ := by simp
    rw [← cover,Finset.sum_union dj,hs]
    apply Nat.add_le_add_left
    calc
      _ ≤ ∑ _x ∈ R, (D-1) := Finset.sum_le_sum fun x hx =>
        Nat.le_sub_one_of_lt ((k_mem x).mp (Finset.mem_sdiff.mp hx).1)
      _ = _ := by simp [Nat.mul_comm]
  have kc : A.card+R.card=K.card := by rw [← Finset.card_union_of_disjoint dj,cover]
  have kcap : K.card≤Fintype.card H := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  calc
    D*(3*m) = (D-2)*(3*m)+2*(3*m) := by rw [← Nat.add_mul,show D-2+2=D by omega]
    _ ≤ (D-2)*A.card+(∑ x ∈ K, (ports G x).card) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ ac) low
    _ ≤ (D-2)*A.card+(A.card+(D-1)*R.card) := Nat.add_le_add_left up _
    _ = (D-1)*K.card := by
      have ha : (D-2)*A.card+A.card=(D-1)*A.card := calc
        _ = (D-2)*A.card+1*A.card := by simp
        _ = _ := by rw [← Nat.add_mul,show D-2+1=D-1 by omega]
      rw [← Nat.add_assoc,ha,← Nat.mul_add,kc]
    _ ≤ (D-1)*Fintype.card H := Nat.mul_le_mul_left _ kcap

theorem extra_classical {m : Nat} {H : Type} (v : V m H) :
    @ite Nat (∃ i : P m, v=Sum.inl i) (Classical.propDecidable _) 1 0 = extra v := by
  cases v with
  | inl i =>
    have h : ∃ j : P m, (Sum.inl i : V m H)=Sum.inl j := ⟨i,rfl⟩
    simp only [ite_eq_left h,extra]
  | inr x =>
    have h : ¬∃ j : P m, (Sum.inr x : V m H)=Sum.inl j := by rintro ⟨j,h⟩; cases h
    simp only [ite_eq_right h,extra]

end PEqualNP.Outside.L_lib_3306_aux

open PEqualNP.Outside.L_lib_3306_aux in
theorem PEqualNP.Outside.L_lib_3306 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m h : Nat), 2 ≤ m →
  let P := Fin (3*m)
  let V := P ⊕ Fin h
  ∀ G : SimpleGraph V,
    (∀ S : Finset P, S.card ≤ 2*m ↔ ∃ (col : V → Fin 3) (a : Fin 3),
      (∀ u v, G.Adj u v → col u ≠ col v) ∧ ∀ i ∈ S, col (Sum.inl i) ≠ a) →
    let ports := fun (x : Fin h) => Finset.univ.filter (fun i : P => G.Adj (Sum.inr x) (Sum.inl i))
    3*m ≤ h ∧ ∀ D : Nat, 3 ≤ D → D-1 ≤ m → (D-1)*(D-2) ≤ m →
      (∀ v : V, (Finset.univ.filter (fun u => G.Adj v u)).card +
        (if ∃ i : P, v = Sum.inl i then 1 else 0) ≤ D) →
      (∀ i : P, ∃ x y : Fin h, x ≠ y ∧ ports x = {i} ∧ i ∈ ports y ∧ (ports y).card < D) ∧
      D*(3*m) ≤ (D-1)*h := by
  intro m h hm Port Vertex G hf
  refine ⟨by simpa only [Fintype.card_fin] using general_bound hm hf,fun D hD hm' ht hb => ?_⟩
  have bd : Bounded G D := by
    intro v
    rw [← extra_classical v]
    exact hb v
  have pairs := helper_pair hm hf hD hm' ht bd
  exact ⟨pairs,by simpa only [Fintype.card_fin] using weighted_bound hD pairs⟩
