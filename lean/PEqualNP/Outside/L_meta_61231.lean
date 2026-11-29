import PEqualNP.Defs

open scoped BigOperators

namespace PEqualNP.Outside.L_meta_61231_aux

abbrev C := Fin 3
abbrev Site (n h : Nat) := Option ((Fin n×Bool)⊕Fin h)
abbrev V (n h : Nat) := Site n h×C
abbrev Graph (n h : Nat) := SimpleGraph (V n h)
abbrev Pins (n : Nat) := Fin n→Finset C

def arm {n h : Nat} (i : Fin n) (b : Bool) : Site n h := some (Sum.inl (i,b))
def mid {n h : Nat} (i : Fin n) : Site n h := arm i false
def tip {n h : Nat} (i : Fin n) : Site n h := arm i true
def aux {n h : Nat} (j : Fin h) : Site n h := some (Sum.inr j)

def Base {n h : Nat} (G : Graph n h) : Prop :=
  (∀ s : Site n h, ∀ a b : C, a≠b→G.Adj (s,a) (s,b)) ∧
  (∀ i a, G.Adj (none,a) (mid i,a) ∧ G.Adj (mid i,a) (tip i,a)) ∧
  (∀ j a, G.Adj (none,a) (aux j,a))

def Color {n h : Nat} (G : Graph n h) (c : V n h→C) : Prop :=
  (∀ a,c (none,a)=a) ∧ ∀ x y,G.Adj x y→c x≠c y

def Onto {n h : Nat} (G : Graph n h) : Prop :=
  ∀ z : Fin n→C, ∃ c : V n h→C, Color G c ∧ ∀ i,c (tip i,0)=z i

def rot (r a : C) : C := a+r

theorem rotClear : ∀ a b r : C, rot r a=rot r b ↔ a=b := by decide +kernel
theorem rotPhases : ∀ a r s : C, rot r a=rot s a ↔ r=s := by decide +kernel
theorem rotZero : ∀ a : C, rot 0 a=a := by decide +kernel
theorem rotValue : ∀ r : C, rot r 0=r := by decide +kernel
theorem rotTarget : ∀ a b : C, ∃ r : C, rot r a=b := by decide +kernel
theorem rotNonzero : ∀ a b : C, a≠b→∃ r : C,r≠0 ∧ rot r a=b := by decide +kernel
theorem meet : ∀ a b : C, ∃ r s : C,r≠0 ∧ s≠0 ∧ rot r a=rot s b := by decide +kernel

theorem rotRows : ∀ (r : C) (f : C→C),
    (∀ a b,f a=f b→a=b) → (∀ a,f a≠rot r a) → ∀ a,f a=rot (f 0) a := by
  decide +kernel

def other (x : C) : C := if x=1 then 2 else 1

theorem otherFacts : ∀ x : C, other x≠0 ∧ other x≠x ∧ (x≠0 → other (other x)=x) := by
  decide +kernel

theorem midForced : ∀ y z : C, y≠0 → y≠z → z≠0 → y=other z := by decide +kernel

theorem mismatchMeet : ∀ a b : C, a≠b → ∃ z : C,z≠0 ∧ rot (other z) a = rot z b := by
  decide +kernel

theorem colorMid {n h : Nat} {G : Graph n h} (base : Base G) {c : V n h→C}
    (hc : Color G c) (i : Fin n) :
    (∀ a,c (mid i,a)=rot (c (mid i,0)) a) ∧ c (mid i,0)≠0 := by
  have f (a b : C) (h : c (mid i,a)=c (mid i,b)) : a=b := by
    by_contra e
    exact hc.2 _ _ (base.1 _ _ _ e) h
  have g (a : C) : c (mid i,a)≠rot 0 a := by
    rw [rotZero]
    exact fun e=>(hc.2 _ _ (base.2.1 i a).1) ((hc.1 a).trans e.symm)
  exact ⟨rotRows 0 _ f g,by simpa only [rotZero] using g 0⟩

theorem colorTip {n h : Nat} {G : Graph n h} (base : Base G) {c : V n h→C}
    (hc : Color G c) (i : Fin n) :
    (∀ a,c (tip i,a)=rot (c (tip i,0)) a) ∧ c (tip i,0)≠c (mid i,0) := by
  have f (a b : C) (h : c (tip i,a)=c (tip i,b)) : a=b := by
    by_contra e
    exact hc.2 _ _ (base.1 _ _ _ e) h
  have g (a : C) : c (tip i,a)≠rot (c (mid i,0)) a := by
    rw [← (colorMid base hc i).1 a]
    exact (hc.2 _ _ (base.2.1 i a).2).symm
  exact ⟨rotRows _ _ f g,by simpa only [rotValue] using g 0⟩

theorem colorAux {n h : Nat} {G : Graph n h} (base : Base G) {c : V n h→C}
    (hc : Color G c) (j : Fin h) :
    (∀ a,c (aux j,a)=rot (c (aux j,0)) a) ∧ c (aux j,0)≠0 := by
  have f (a b : C) (h : c (aux j,a)=c (aux j,b)) : a=b := by
    by_contra e
    exact hc.2 _ _ (base.1 _ _ _ e) h
  have g (a : C) : c (aux j,a)≠rot 0 a := by
    rw [rotZero]
    exact fun e=>(hc.2 _ _ (base.2.2 j a)) ((hc.1 a).trans e.symm)
  exact ⟨rotRows 0 _ f g,by simpa only [rotZero] using g 0⟩

theorem colorArm {n h : Nat} {G : Graph n h} (base : Base G) {c : V n h→C}
    (hc : Color G c) (i : Fin n) (b : Bool) (a : C) :
    c (arm i b,a) = rot (c (arm i b,0)) a := by
  cases b
  · exact (colorMid base hc i).1 a
  · exact (colorTip base hc i).1 a

def prescribed (b : Bool) (r : C) : C := if b then r else other r

theorem prescribedNonzero (b : Bool) {r : C} (h : r≠0) : prescribed b r≠0 := by
  cases b
  · exact (otherFacts r).1
  · exact h

theorem forceArm {n h : Nat} {G : Graph n h} (base : Base G)
    {c : V n h→C} (hc : Color G c) (i : Fin n) (b : Bool) {r : C}
    (hr : r≠0) (e : c (tip i,0)=prescribed b r) : c (arm i b,0)=r := by
  cases b
  · have nz := prescribedNonzero false hr
    change c (tip i,0)=other r at e
    have h := midForced _ _ (colorMid base hc i).2 (colorTip base hc i).2.symm
      (fun z=>nz (e.symm.trans z))
    rw [e,(otherFacts r).2.2 hr] at h
    exact h
  · exact e

theorem rootMid {n h : Nat} {G : Graph n h} (base : Base G) (onto : Onto G)
    (i : Fin n) (a b : C) (adj : G.Adj (none,a) (mid i,b)) : a=b := by
  by_contra e
  obtain ⟨r,nz,hr⟩ := rotNonzero b a (fun h=>e h.symm)
  obtain ⟨c,hc,z⟩ := onto (fun _=>other r)
  have f := forceArm base hc i false nz (z i)
  exact hc.2 _ _ adj ((hc.1 a).trans ((colorMid base hc i).1 b |>.trans
    ((congrArg (fun x=>rot x b) f).trans hr)).symm)

theorem rootTip {n h : Nat} {G : Graph n h} (base : Base G) (onto : Onto G)
    (i : Fin n) (a b : C) : ¬G.Adj (none,a) (tip i,b) := by
  intro adj
  obtain ⟨r, hr⟩ := rotTarget b a
  obtain ⟨c,hc,z⟩ := onto (fun _=>r)
  apply hc.2 _ _ adj
  rw [hc.1,(colorTip base hc i).1,z,hr]

theorem sameArm {n h : Nat} {G : Graph n h} (base : Base G) (onto : Onto G)
    (i : Fin n) (a b : C) (adj : G.Adj (mid i,a) (tip i,b)) : a=b := by
  by_contra e
  obtain ⟨r,nz,hr⟩ := mismatchMeet a b e
  obtain ⟨c,hc,z⟩ := onto (fun _=>r)
  have f := midForced _ _ (colorMid base hc i).2 (colorTip base hc i).2.symm
    (fun e=>nz ((z i).symm.trans e))
  apply hc.2 _ _ adj
  rw [(colorMid base hc i).1,(colorTip base hc i).1,f,z]
  exact hr

theorem crossArm {n h : Nat} {G : Graph n h} (base : Base G) (onto : Onto G)
    {i j : Fin n} (ne : i≠j) (b d : Bool) (a e : C) : ¬G.Adj (arm i b,a) (arm j d,e) := by
  intro adj
  obtain ⟨r,s,nr,ns,rs⟩ := meet a e
  obtain ⟨c,hc,z⟩ := onto (fun v=>if v=i then prescribed b r else prescribed d s)
  have hi := forceArm base hc i b nr (by simpa using z i)
  have hj := forceArm base hc j d ns (by simpa [ne.symm] using z j)
  apply hc.2 _ _ adj
  rw [colorArm base hc i b a,colorArm base hc j d e,hi,hj]
  exact rs

def bit (b : Bool) : C := if b then 2 else 1

theorem bitInj : Function.Injective bit := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact False.elim ((by decide : (1:C)≠2) h) |
    exact False.elim ((by decide : (2:C)≠1) h)

theorem bitNonzero : ∀ b : Bool,bit b≠0 := by decide +kernel
theorem bitSurj : ∀ a : C,a≠0→∃ b : Bool,bit b=a := by decide +kernel

abbrev Help (h : Nat) := Fin h→Bool
abbrev ArmVal (n : Nat) := Fin n→C×C

def paint {n h : Nat} (q : Help h) (w : ArmVal n) : V n h→C
  | (none,a) => a
  | (some (Sum.inl (i,false)),a) => rot (w i).1 a
  | (some (Sum.inl (i,true)),a) => rot (w i).2 a
  | (some (Sum.inr j),a) => rot (bit (q j)) a

theorem paintInj {n h : Nat} : Function.Injective (fun p : Help h×ArmVal n=>paint p.1 p.2) := by
  rintro ⟨r,u⟩ ⟨s,v⟩ h
  apply Prod.ext
  · funext j
    exact bitInj (by simpa only [paint,aux,rotValue] using congrFun h (aux j,0))
  · funext i
    apply Prod.ext
    · simpa only [paint,rotValue,mid,arm] using congrFun h (mid i,0)
    · simpa only [paint,rotValue,tip,arm] using congrFun h (tip i,0)

theorem fromColor {n h : Nat} {G : Graph n h} (base : Base G) {c : V n h→C}
    (hc : Color G c) : ∃ q : Help h, ∃ w : ArmVal n, paint q w=c := by
  choose q hq using fun j=>bitSurj _ (colorAux base hc j).2
  refine ⟨q,fun i=>(c (mid i,0),c (tip i,0)),?_⟩
  funext x
  rcases x with ⟨s,a⟩
  rcases s with _|⟨i,b⟩|j
  · exact (hc.1 a).symm
  · cases b
    · exact ((colorMid base hc i).1 a).symm
    · exact ((colorTip base hc i).1 a).symm
  · change rot (bit (q j)) a=c (aux j,a)
    exact (congrArg (fun r=>rot r a) (hq j)).trans (((colorAux base hc j).1 a).symm)

def HelpOK {n h : Nat} (G : Graph n h) (q : Help h) : Prop :=
  (∀ j a b,G.Adj (none,a) (aux j,b) → a≠rot (bit (q j)) b) ∧
  ∀ i j a b,G.Adj (aux i,a) (aux j,b) → rot (bit (q i)) a≠rot (bit (q j)) b

def Fits {n h : Nat} (G : Graph n h) (q : Help h) (i : Fin n) (d : Bool) (r : C) : Prop :=
  ∀ j a b,G.Adj (arm i d,a) (aux j,b) → rot r a≠rot (bit (q j)) b

def ArmOK {n h : Nat} (G : Graph n h) (q : Help h) (i : Fin n) (p : C×C) : Prop :=
  p.1≠0 ∧ p.2≠p.1 ∧ Fits G q i false p.1 ∧ Fits G q i true p.2

theorem colorParts {n h : Nat} {G : Graph n h} (base : Base G) (onto : Onto G)
    (q : Help h) (w : ArmVal n) :
    Color G (paint q w) ↔ HelpOK G q ∧ ∀ i,ArmOK G q i (w i) := by
  constructor
  · intro c
    refine ⟨⟨fun j a b h=>c.2 _ _ h,fun i j a b h=>c.2 _ _ h⟩,fun i=>?_⟩
    refine ⟨(by simpa only [paint,mid,arm,rotValue] using (colorMid base c i).2),
      (by simpa only [paint,mid,tip,arm,rotValue] using (colorTip base c i).2),
      fun j a b h=>c.2 _ _ h,fun j a b h=>c.2 _ _ h⟩
  · rintro ⟨hq,hw⟩
    refine ⟨fun _=>rfl,?_⟩
    have rr (s : Site n h) (a b : C) (h : G.Adj (s,a) (s,b)) :
        paint q w (s,a)≠paint q w (s,b) := by
      have ne : a≠b := fun eq=>G.loopless.irrefl _ (eq ▸ h)
      rcases s with _|⟨i,d⟩|j
      · exact ne
      · cases d <;> exact fun e=>ne ((rotClear _ _ _).mp e)
      · exact fun e=>ne ((rotClear _ _ _).mp e)
    have hub (i : Fin n) (d : Bool) (a b : C) (h : G.Adj (none,a) (arm i d,b)) :
        paint q w (none,a)≠paint q w (arm i d,b) := by
      cases d
      · have e := rootMid base onto i a b h
        subst b
        change a≠rot (w i).1 a
        exact fun e=>(hw i).1 ((rotPhases _ _ _).mp ((rotZero a).trans e)).symm
      · exact (rootTip base onto i a b h).elim
    have armArm (i j : Fin n) (b d : Bool) (a e : C) (h : G.Adj (arm i b,a) (arm j d,e)) :
        paint q w (arm i b,a)≠paint q w (arm j d,e) := by
      by_cases ne : i=j
      · subst j
        cases b <;> cases d
        · exact rr _ _ _ h
        · have e' := sameArm base onto i a e h
          subst e
          exact fun eq=>(hw i).2.1 ((rotPhases _ _ _).mp eq).symm
        · have e' := sameArm base onto i e a (G.symm.symm _ _ h)
          subst e
          exact fun eq=>(hw i).2.1 ((rotPhases _ _ _).mp eq)
        · exact rr _ _ _ h
      · exact (crossArm base onto ne b d a e h).elim
    rintro ⟨_|⟨i,d⟩|j,a⟩ ⟨_|⟨i',d'⟩|j',b⟩ h
    · exact rr _ _ _ h
    · exact hub i' d' _ _ h
    · exact hq.1 _ _ _ h
    · exact (hub i d _ _ (G.symm.symm _ _ h)).symm
    · exact armArm i i' d d' _ _ h
    · cases d
      · exact (hw i).2.2.1 _ _ _ h
      · exact (hw i).2.2.2 _ _ _ h
    · exact (hq.1 _ _ _ (G.symm.symm _ _ h)).symm
    · cases d'
      · exact ((hw i').2.2.1 _ _ _ (G.symm.symm _ _ h)).symm
      · exact ((hw i').2.2.2 _ _ _ (G.symm.symm _ _ h)).symm
    · exact hq.2 _ _ _ _ h

def pinSets : Finset (Finset C) :=
  Finset.univ.filter (fun u=>u.card % 2=1)

theorem pinMem (u : Finset C) : u∈pinSets ↔ Odd u.card := by
  simp [pinSets,Nat.odd_iff]

theorem pinCard : pinSets.card=4 := by decide +kernel

noncomputable def tests (n : Nat) : Finset (Pins n) := by
  classical
  exact Finset.univ.filter (fun u=>∀ i,u i∈pinSets)

theorem testMem {n : Nat} (u : Pins n) : u∈tests n ↔ ∀ i,u i∈pinSets := by simp [tests]

theorem testCount (n : Nat) : (tests n).card=4^n := by
  classical
  let e : ↥(tests n) ≃ (Fin n→↥pinSets) :=
    { toFun := fun u i=>⟨u.val i,(testMem _).mp u.property i⟩
      invFun := fun f=>⟨fun i=>(f i).val,(testMem _).mpr (fun i=>(f i).property)⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }
  rw [← Fintype.card_coe (tests n),Fintype.card_congr e,Fintype.card_fun,
    Fintype.card_coe,pinCard,Fintype.card_fin]

noncomputable def mass {n h : Nat} (G : Graph n h) (u : Pins n) : Nat := by
  classical
  exact (Finset.univ.filter (fun c : V n h→C=>Color G c ∧ ∀ i,c (tip i,0)∈u i)).card

theorem massCard {n h : Nat} (G : Graph n h) (u : Pins n) :
    mass G u=Nat.card {c : V n h→C // Color G c ∧ ∀ i,c (tip i,0)∈u i} := by
  classical
  unfold mass
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun c=>show
    (Color G c ∧ ∀ i,c (tip i,0)∈u i) ↔ c∈Finset.univ.filter (fun c : V n h→C=>
      Color G c ∧ ∀ i,c (tip i,0)∈u i) from by simp)),Nat.card_eq_fintype_card,Fintype.card_coe]

def shapes (A B u : Finset C) : Finset (C×C) :=
  Finset.univ.filter (fun p=>p.1≠0 ∧ p.2≠p.1 ∧ p.1∈A ∧ p.2∈B ∧ p.2∈u)

theorem shapesBudget : ∀ A B : Finset C,
    (pinSets.filter (fun u=>¬2∣(shapes A B u).card)).card≤2 := by
  decide +kernel

noncomputable def armFits {n h : Nat} (G : Graph n h) (q : Help h) (i : Fin n) (d : Bool) :
    Finset C := by
  classical
  exact Finset.univ.filter (Fits G q i d)

noncomputable def armCount {n h : Nat} (G : Graph n h) (q : Help h) (i : Fin n) (u : Finset C) : Nat :=
  (shapes (armFits G q i false) (armFits G q i true) u).card

theorem localCard {n h : Nat} (G : Graph n h) (q : Help h) (i : Fin n) (u : Finset C) :
    Nat.card {p : C×C // ArmOK G q i p ∧ p.2∈u} = armCount G q i u := by
  classical
  let A := armFits G q i false
  let B := armFits G q i true
  have eq (p : C×C) : (ArmOK G q i p ∧ p.2∈u) ↔ p∈shapes A B u := by
    simp only [ArmOK,A,B,armFits,shapes,Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  rw [Nat.card_congr (Equiv.subtypeEquivRight eq),Nat.card_eq_fintype_card,Fintype.card_coe]
  rfl

theorem goodCard {X : Type} [Finite X] (p : Prop) [Decidable p] :
    Nat.card {x : X // p}=if p then Nat.card X else 0 := by
  by_cases h : p
  · rw [if_pos h]
    exact Nat.card_congr ⟨Subtype.val,fun x=>⟨x,h⟩,fun _=>rfl,fun _=>rfl⟩
  · rw [if_neg h]
    letI : IsEmpty {x : X // p} := ⟨fun a=>h a.property⟩
    rw [Nat.card_congr (Equiv.equivOfIsEmpty _ (Fin 0)),Nat.card_fin]

theorem univs {A : Type} (i j : Fintype A) : @Finset.univ A i = @Finset.univ A j :=
  congrArg (fun k : Fintype A=>@Finset.univ A k) (Subsingleton.elim i j)

theorem massSplit {n h : Nat} {G : Graph n h} (base : Base G) (onto : Onto G) (u : Pins n) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    mass G u = ∑ q : Help h, if HelpOK G q then ∏ i : Fin n,armCount G q i (u i) else 0 := by
  classical
  let W (q : Help h) := (i : Fin n)→{p : C×C // ArmOK G q i p ∧ p.2∈u i}
  let S := Σ q : Help h,{f : W q // HelpOK G q}
  let F : S → {c : V n h→C // Color G c ∧ ∀ i,c (tip i,0)∈u i} :=
    fun a=>⟨paint a.1 (fun i=>(a.2.val i).val),
      (colorParts base onto _ _).mpr ⟨a.2.property,fun i=>(a.2.val i).property.1⟩,
      fun i=>by simpa only [paint,tip,arm,rotValue] using (a.2.val i).property.2⟩
  have fi : Function.Injective F := by
    rintro ⟨q,f⟩ ⟨r,g⟩ eq
    have p : paint q (fun i=>(f.val i).val)=paint r (fun i=>(g.val i).val) :=
      congrArg Subtype.val eq
    have e : (q,fun i=>(f.val i).val)=(r,fun i=>(g.val i).val) :=
      paintInj (a₁:=(q,fun i=>(f.val i).val)) (a₂:=(r,fun i=>(g.val i).val)) p
    have qr := congrArg Prod.fst e
    change q=r at qr
    subst r
    have fg := congrArg Prod.snd e
    have eq' : f=g := Subtype.ext (funext fun i=>Subtype.ext (congrFun fg i))
    rw [eq']
  have fs : Function.Surjective F := by
    rintro ⟨c,hc,hu⟩
    obtain ⟨q,w,hw⟩ := fromColor base hc
    subst c
    have z := (colorParts base onto q w).mp hc
    refine ⟨⟨q,⟨fun i=>⟨w i,z.2 i,?_⟩,z.1⟩⟩,rfl⟩
    simpa only [paint,tip,arm,rotValue] using hu i
  rw [massCard,Nat.card_congr (Equiv.ofBijective F ⟨fi,fs⟩).symm]
  change Nat.card (Σ q : Help h,{f : W q // HelpOK G q})=_
  rw [Nat.card_sigma]
  apply Finset.sum_congr (univs _ _)
  intro q _
  rw [goodCard]
  unfold W
  simp only [Nat.card_pi,localCard]

noncomputable def failures {n h : Nat} (G : Graph n h) (k : Nat) : Nat := by
  classical
  exact ((tests n).filter (fun u=>¬2^k∣mass G u)).card

theorem checkProduct {n : Nat} (a : Fin n→Nat) (s : Finset (Fin n)) (k : Nat)
    (hk : k≤s.card) (h : ∀ i∈s,2∣a i) :
    2^k ∣ ∏ i : Fin n,a i := by
  have f := Finset.prod_dvd_prod_of_dvd (s:=s) (fun _=>2) a h
  rw [Finset.prod_const] at f
  exact (pow_dvd_pow 2 hk).trans (f.trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)))

def tail (n k : Nat) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun s=>s.card<k)

theorem tailBound (n k : Nat) :
    (tail n k).card ≤ ∑ j∈Finset.range k,Nat.choose n j := by
  have sub : tail n k ⊆ (Finset.range k).biUnion (fun j=>(Finset.univ : Finset (Fin n)).powersetCard j) := by
    intro s hs
    have h := (Finset.mem_filter.mp hs).2
    exact Finset.mem_biUnion.mpr ⟨s.card,Finset.mem_range.mpr h,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩⟩
  apply (Finset.card_le_card sub).trans
  simpa only [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin] using
    (Finset.card_biUnion_le (s:=Finset.range k) (t:=fun j=>(Finset.univ : Finset (Fin n)).powersetCard j))

noncomputable def productBad {n : Nat} (a : Fin n→Finset C→Nat) (k : Nat) :
    Finset (Pins n) := by
  classical
  exact (tests n).filter (fun u=>¬2^k∣ ∏ i : Fin n, a i (u i))

theorem productBadBound {n : Nat} (a : Fin n→Finset C→Nat) (k : Nat)
    (h : ∀ i,(pinSets.filter (fun v=>¬2∣a i v)).card≤2) :
    (productBad a k).card ≤ 2^n * ∑ j∈Finset.range k,Nat.choose n j := by
  classical
  let odd (i : Fin n) := pinSets.filter (fun u=>¬2∣a i u)
  have pad (i : Fin n) : ∃ t, odd i ⊆ t ∧ t ⊆ pinSets ∧ t.card=2 :=
    Finset.exists_subsuperset_card_eq (Finset.filter_subset _ _) (h i) (by rw [pinCard]; decide)
  choose pos ho hp hn using pad
  let neg (i : Fin n) := pinSets \ pos i
  have nc (i : Fin n) : (neg i).card=2 := by
    have e := Finset.card_sdiff_add_card_eq_card (hp i)
    rw [pinCard,hn i] at e
    change (neg i).card+2=4 at e
    omega
  let ec (i : Fin n) : ↥(pos i) ≃ Bool :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe,hn]; decide)
  let en (i : Fin n) : ↥(neg i) ≃ Bool :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe,nc]; decide)
  let flags (u : Pins n) := Finset.univ.filter (fun i=>u i∉pos i)
  let encode (u : Pins n) (i : Fin n) : Bool :=
    if h : u i∈pos i then ec i ⟨u i,h⟩
    else if h : u i∈neg i then en i ⟨u i,h⟩ else false
  let f (u : Pins n) := (flags u,encode u)
  let target := (tail n k) ×ˢ (Finset.univ : Finset (Fin n→Bool))
  have hf (u : Pins n) (hu : u∈productBad a k) : f u∈target := by
    have e := Finset.mem_filter.mp hu
    have lt : (flags u).card<k := by
      by_contra! hle
      apply e.2
      apply checkProduct _ _ k hle
      intro i hi
      have hn := (Finset.mem_filter.mp hi).2
      by_contra he
      exact hn (ho i (Finset.mem_filter.mpr ⟨(testMem _).mp e.1 i,he⟩))
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt⟩,Finset.mem_univ _⟩
  have inj : (↑(productBad a k) : Set (Pins n)).InjOn f := by
    intro u hu v hv e
    have es := congrArg Prod.fst e
    change flags u=flags v at es
    have eb := congrArg Prod.snd e
    have h1 i : u i∈pinSets := (testMem _).mp (Finset.mem_filter.mp hu).1 i
    have h2 i : v i∈pinSets := (testMem _).mp (Finset.mem_filter.mp hv).1 i
    funext i
    have flip : (u i∈pos i) ↔ (v i∈pos i) := by
      have e : i∈flags u ↔ i∈flags v := by rw [es]
      simp only [flags,Finset.mem_filter,Finset.mem_univ,true_and] at e
      simpa only [not_not] using not_congr e
    have eq := congrFun eb i
    change encode u i=encode v i at eq
    by_cases h : u i∈pos i
    · have h' := flip.mp h
      simp only [encode,dif_pos h,dif_pos h'] at eq
      exact congrArg Subtype.val ((ec i).injective eq)
    · have h' := fun p=>h (flip.mpr p)
      have a : u i∈neg i := Finset.mem_sdiff.mpr ⟨h1 i,h⟩
      have b : v i∈neg i := Finset.mem_sdiff.mpr ⟨h2 i,h'⟩
      simp only [encode,dif_neg h,dif_neg h',dif_pos a,dif_pos b] at eq
      exact congrArg Subtype.val ((en i).injective eq)
  have z := Finset.card_le_card_of_injOn f hf inj
  unfold target at z
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,mul_comm] at z
  exact z.trans (Nat.mul_le_mul_left _ (tailBound n k))

theorem failuresBound {n h : Nat} {G : Graph n h} (base : Base G) (onto : Onto G) (k : Nat) :
    failures G k ≤ 2^(n+h)*(∑ j∈Finset.range k,Nat.choose n j) := by
  classical
  let H := (Finset.univ : Finset (Help h))
  let bad (q : Help h) := productBad (armCount G q) k
  have sub : (tests n).filter (fun u=>¬2^k∣mass G u) ⊆ H.biUnion bad := by
    intro u hu
    have ht := (Finset.mem_filter.mp hu).1
    have hn := (Finset.mem_filter.mp hu).2
    by_contra hm
    apply hn
    rw [massSplit base onto]
    apply Finset.dvd_sum
    intro q _
    by_cases hq : HelpOK G q
    · rw [if_pos hq]
      by_contra hg
      exact hm (Finset.mem_biUnion.mpr ⟨q,Finset.mem_univ _,Finset.mem_filter.mpr ⟨ht,hg⟩⟩)
    · rw [if_neg hq]
      exact dvd_zero _
  have b (q : Help h) : (bad q).card ≤ 2^n*∑ j∈Finset.range k,Nat.choose n j :=
    productBadBound (armCount G q) k (fun i=>shapesBudget _ _)
  calc
    failures G k ≤ (H.biUnion bad).card := Finset.card_le_card sub
    _ ≤ ∑ q∈H,(bad q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q∈H,2^n*(∑ j∈Finset.range k,Nat.choose n j) := Finset.sum_le_sum (fun q _=>b q)
    _ = _ := by
      simp only [H,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
        nsmul_eq_mul,Nat.cast_id,pow_add]
      ring

theorem parityBound {n h : Nat} {G : Graph n h} (base : Base G) (onto : Onto G) :
    failures G 1≤2^(n+min n h) := by
  have all : failures G 1≤4^n := (Finset.card_filter_le _ _).trans_eq (testCount n)
  have bound := failuresBound base onto 1
  have s : (∑ j∈Finset.range 1,Nat.choose n j)=1 := by simp
  rw [s,mul_one] at bound
  by_cases hn : n≤h
  · rw [min_eq_left hn,pow_add,show (2:Nat)^n*2^n=4^n from by rw [← mul_pow]; rfl]
    exact all
  · rw [min_eq_right (by omega)]
    exact bound

inductive Link (n h : Nat) : V n h → V n h → Prop
  | clique (s : Site n h) (a b : C) (ne : a≠b) : Link n h (s,a) (s,b)
  | start (i : Fin n) (a : C) : Link n h (none,a) (mid i,a)
  | stop (i : Fin n) (a : C) : Link n h (mid i,a) (tip i,a)
  | help (j : Fin h) (a : C) : Link n h (none,a) (aux j,a)
  | connectMid (i : Fin n) (j : Fin h) (eq : i.val=j.val) : Link n h (mid i,0) (aux j,1)
  | connectTip (i : Fin n) (j : Fin h) (eq : i.val=j.val) : Link n h (tip i,0) (aux j,0)
  | spare (j : Fin h) (big : n≤j.val) : Link n h (none,2) (aux j,0)

theorem linkNe {n h : Nat} {x y : V n h} (l : Link n h x y) : x≠y := by
  cases l <;> simp_all [mid,tip,arm,aux]

def fixedGraph (n h : Nat) : Graph n h where
  Adj x y := Link n h x y ∨ Link n h y x
  symm := ⟨fun _ _ h=>h.symm⟩
  loopless := ⟨fun _ h=>h.elim (fun h=>linkNe h rfl) (fun h=>linkNe h rfl)⟩

theorem fixedBase (n h : Nat) : Base (fixedGraph n h) :=
  ⟨fun s a b e=>Or.inl (Link.clique s a b e),
   fun i a=>⟨Or.inl (Link.start i a),Or.inl (Link.stop i a)⟩,
   fun j a=>Or.inl (Link.help j a)⟩

abbrev Triple := (C×C)×Bool

def Spec (live : Bool) (v : Triple) : Prop :=
  v.1.1≠0 ∧ v.1.2≠v.1.1 ∧
    (if live then v.1.1≠rot (bit v.2) 1 ∧ v.1.2≠bit v.2 else v.2=false)

instance specDec (live : Bool) (v : Triple) : Decidable (Spec live v) := by
  unfold Spec
  infer_instance

theorem specOnto : ∀ (b : Bool) (r : C),∃ p : C×Bool,Spec b ((p.1,r),p.2) := by
  decide +kernel

def live {n : Nat} (h : Nat) (i : Fin n) : Bool := decide (i.val<h)

def pick {n h : Nat} (q : Help h) (i : Fin n) : Bool :=
  if u : i.val<h then q ⟨i.val,u⟩ else false

theorem pickEq {n h : Nat} (q : Help h) (i : Fin n) (j : Fin h) (e : i.val=j.val) : pick q i=q j := by
  have p : i.val<h := e.symm ▸ j.isLt
  rw [pick,dif_pos p]
  exact congrArg q (Fin.ext e)

theorem fixedPaint {n h : Nat} (q : Help h) (w : ArmVal n) :
    Color (fixedGraph n h) (paint q w) ↔
      (∀ j : Fin h,n≤j.val→q j=false) ∧ ∀ i,Spec (live h i) (w i,pick q i) := by
  constructor
  · intro c
    have base := fixedBase n h
    refine ⟨fun j hz=>?_ ,fun i=>?_⟩
    · have h := c.2 _ _ (Or.inl (Link.spare j hz) : (fixedGraph n h).Adj (none,2) (aux j,0))
      change (2:C)≠rot (bit (q j)) 0 at h
      rw [rotValue] at h
      cases e : q j
      · rfl
      · exact (h (by rw [e]; rfl)).elim
    · refine ⟨?_,?_,?_⟩
      · simpa only [paint,mid,arm,rotValue] using (colorMid base c i).2
      · simpa only [paint,mid,tip,arm,rotValue] using (colorTip base c i).2
      by_cases hi : i.val<h
      · let j : Fin h := ⟨i.val,hi⟩
        have a := c.2 _ _ (Or.inl (Link.connectMid i j rfl) :
          (fixedGraph n h).Adj (mid i,0) (aux j,1))
        have b := c.2 _ _ (Or.inl (Link.connectTip i j rfl) :
          (fixedGraph n h).Adj (tip i,0) (aux j,0))
        simpa only [live,decide_eq_true hi,ite_true,pickEq q i j rfl,paint,mid,tip,arm,aux,rotValue]
          using And.intro a b
      · simp [live,hi,pick]
  · rintro ⟨spare,ok⟩
    refine ⟨fun _=>rfl,?_⟩
    have safe (x y : V n h) (e : Link n h x y) : paint q w x≠paint q w y := by
      cases e with
      | clique s a b ne =>
        rcases s with _|⟨i,d⟩|j
        · exact ne
        · cases d <;> exact fun e=>ne ((rotClear _ _ _).mp e)
        · exact fun e=>ne ((rotClear _ _ _).mp e)
      | start i a =>
        change a≠rot (w i).1 a
        exact fun e=>(ok i).1 ((rotPhases _ _ _).mp ((rotZero a).trans e)).symm
      | stop i a =>
        exact fun e=>(ok i).2.1 ((rotPhases _ _ _).mp e).symm
      | help j a =>
        change a≠rot (bit (q j)) a
        exact fun e=>bitNonzero (q j) ((rotPhases _ _ _).mp ((rotZero a).trans e)).symm
      | connectMid i j e =>
        have g := (ok i).2.2
        have hi : i.val<h := e.symm ▸ j.isLt
        have b : live h i=true := decide_eq_true hi
        simp only [b,ite_true,pickEq q i j e] at g
        simpa only [paint,mid,arm,aux,rotValue] using g.1
      | connectTip i j e =>
        have g := (ok i).2.2
        have hi : i.val<h := e.symm ▸ j.isLt
        have b : live h i=true := decide_eq_true hi
        simp only [b,ite_true,pickEq q i j e] at g
        simpa only [paint,tip,arm,aux,rotValue] using g.2
      | spare j hz =>
        change (2:C)≠rot (bit (q j)) 0
        rw [rotValue,spare j hz]
        decide
    intro x y g
    exact g.elim (safe x y) (fun g=>(safe y x g).symm)

def packed {n h : Nat} (f : Fin n→Triple) (j : Fin h) : Bool :=
  if c : j.val<n then (f ⟨j.val,c⟩).2 else false

theorem pickPack {n h : Nat} (f : Fin n→Triple) (i : Fin n) (ok : Spec (live h i) (f i)) :
    pick (packed (h:=h) f) i = (f i).2 := by
  by_cases e : i.val<h
  · simp only [pick,packed,dif_pos e,dif_pos i.isLt]
  · unfold Spec at ok
    have q := ok.2.2
    simp only [live,decide_eq_false e,ite_false] at q
    rw [pick,dif_neg e,q]

theorem packedPaint {n h : Nat} (f : Fin n→Triple) (ok : ∀ i,Spec (live h i) (f i)) :
    Color (fixedGraph n h) (paint (packed (h:=h) f) (fun i=>(f i).1)) := by
  apply (fixedPaint _ _).mpr
  refine ⟨fun j p=>by simp [packed,not_lt.mpr p],fun i=>?_⟩
  rw [pickPack f i (ok i)]
  exact ok i

theorem fixedOnto (n h : Nat) : Onto (fixedGraph n h) := by
  intro z
  choose p hp using fun i=>specOnto (live h i) (z i)
  let f (i : Fin n) : Triple := (((p i).1,z i),(p i).2)
  refine ⟨paint (packed f) (fun i=>(f i).1),packedPaint f hp,fun i=>?_⟩
  exact rotValue (z i)

def repairCell (l : Bool) (u : Finset C) : Finset Triple :=
  Finset.univ.filter (fun v=>Spec l v ∧ v.1.2∈u)

theorem repairCard {n h : Nat} (u : Pins n) :
    mass (fixedGraph n h) u =
      ∏ i : Fin n,(repairCell (live h i) (u i)).card := by
  classical
  let X (i : Fin n) := ↥(repairCell (live h i) (u i))
  let To : ((i : Fin n)→X i)→{c : V n h→C // Color (fixedGraph n h) c ∧ ∀ i,c (tip i,0)∈u i} :=
    fun f => ⟨paint (packed fun i=>(f i).val) (fun i=>(f i).val.1),
      packedPaint (fun i=>(f i).val) (fun i=>(Finset.mem_filter.mp (f i).property).2.1),
      fun i=>by simpa only [paint,tip,arm,rotValue] using (Finset.mem_filter.mp (f i).property).2.2⟩
  have ti : Function.Injective To := by
    intro f g e
    let p : Help h×ArmVal n := (packed (fun i=>(f i).val),fun i=>(f i).val.1)
    let r : Help h×ArmVal n := (packed (fun i=>(g i).val),fun i=>(g i).val.1)
    have ep : p=r := paintInj (a₁:=p) (a₂:=r) (congrArg Subtype.val e)
    funext i
    apply Subtype.ext
    apply Prod.ext
    · exact congrFun (congrArg Prod.snd ep) i
    · have e := congrArg (fun p : Help h×ArmVal n=>pick p.1 i) ep
      change pick (packed (h:=h) (fun i=>(f i).val)) i = pick (packed (h:=h) (fun i=>(g i).val)) i at e
      rwa [pickPack _ _ ((Finset.mem_filter.mp (f i).property).2.1),
        pickPack _ _ ((Finset.mem_filter.mp (g i).property).2.1)] at e
  have ts : Function.Surjective To := by
    rintro ⟨c,hc,hu⟩
    obtain ⟨q,w,hw⟩ := fromColor (fixedBase n h) hc
    subst c
    obtain ⟨qs,ws⟩ := (fixedPaint q w).mp hc
    let f (i : Fin n) : X i := ⟨(w i,pick q i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ws i,by simpa only [paint,tip,arm,rotValue] using hu i⟩⟩
    refine ⟨f,Subtype.ext ?_⟩
    have eq : packed (h:=h) (fun i=>(f i).val)=q := by
      funext j
      by_cases h : j.val<n
      · exact (dif_pos h : (if c : j.val<n then (f ⟨j.val,c⟩).val.2 else false)=_).trans
          (pickEq q ⟨j.val,h⟩ j rfl)
      · rw [packed,dif_neg h,qs j (Nat.le_of_not_gt h)]
    change paint (packed (fun i=>(f i).val)) w = paint q w
    rw [eq]
  rw [massCard,Nat.card_congr (Equiv.ofBijective To ⟨ti,ts⟩).symm,Nat.card_pi]
  apply Finset.prod_congr (univs _ _)
  intro i _
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]

def bareWins : Finset (Finset C) :=
  pinSets.filter (fun u=>¬2∣(repairCell false u).card)

theorem bareCard : bareWins.card=2 := by decide +kernel

theorem repairedParity : ∀ u : Finset C,u∈pinSets→¬2∣(repairCell true u).card := by
  decide +kernel

theorem oddProd {A : Type} (s : Finset A) (f : A→Nat) :
    (¬2∣∏ i∈s,f i) ↔ ∀ i∈s,¬2∣f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Nat.Prime.dvd_mul Nat.prime_two,not_or,ih]
    simp only [Finset.mem_insert,forall_eq_or_imp]

def goodPins {n : Nat} (h : Nat) (i : Fin n) : Finset (Finset C) :=
  if live h i then pinSets else bareWins

theorem fixedParity {n h : Nat} : failures (fixedGraph n h) 1=2^(n+min n h) := by
  classical
  let S := (tests n).filter (fun u=>¬2^1∣mass (fixedGraph n h) u)
  have props (u : Pins n) : u∈S ↔ ∀ i,u i∈goodPins h i := by
    simp only [S,Finset.mem_filter,testMem,pow_one,repairCard]
    rw [oddProd]
    simp only [Finset.mem_univ,true_implies]
    constructor
    · rintro ⟨h₁,h₂⟩ i
      cases e : live h i
      · simp only [goodPins,e,Bool.false_eq_true,ite_false,bareWins,Finset.mem_filter]
        exact ⟨h₁ i,by simpa only [e] using h₂ i⟩
      · simpa only [goodPins,e,ite_true] using h₁ i
    · intro p
      have q (i : Fin n) := p i
      have both (i : Fin n) : u i∈pinSets ∧ ¬2∣(repairCell (live h i) (u i)).card := by
        cases e : live h i
        · exact Finset.mem_filter.mp (show u i∈bareWins from by simpa [goodPins,e] using q i)
        · have u' : u i∈pinSets := by simpa [goodPins,e] using q i
          exact ⟨u',repairedParity _ u'⟩
      exact ⟨fun i=>(both i).1,fun i=>(both i).2⟩
  let e : ↥S ≃ ((i : Fin n)→↥(goodPins h i)) :=
    { toFun := fun u i=>⟨u.val i,(props _).mp u.property i⟩
      invFun := fun f=>⟨fun i=>(f i).val,(props _).mpr fun i=>(f i).property⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }
  change S.card=_
  rw [← Fintype.card_coe S,Fintype.card_congr e,Fintype.card_pi]
  simp_rw [Fintype.card_coe]
  have card (i : Fin n) : (goodPins h i).card = 2*(if i.val<h then 2 else 1) := by
    by_cases h : i.val<h <;> simp [goodPins,live,h,pinCard,bareCard]
  simp_rw [card]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← Finset.prod_filter,Finset.prod_const,Fin.card_filter_val_lt,← pow_add]

end PEqualNP.Outside.L_meta_61231_aux

open PEqualNP.Outside.L_meta_61231_aux in
theorem PEqualNP.Outside.L_meta_61231 :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (n h : Nat),
    let T := Option ((Fin n × Bool) ⊕ Fin h)
    let V := T × Fin 3
    let mid := fun (i : Fin n) => (some (Sum.inl (i,false)) : T)
    let tip := fun (i : Fin n) => (some (Sum.inl (i,true)) : T)
    let aux := fun (j : Fin h) => (some (Sum.inr j) : T)
    let base := fun (G : SimpleGraph V) =>
      (∀ (s : T) (a b : Fin 3), a ≠ b → G.Adj (s,a) (s,b)) ∧
      (∀ i a, G.Adj (none,a) (mid i,a) ∧ G.Adj (mid i,a) (tip i,a)) ∧
      (∀ j a, G.Adj (none,a) (aux j,a))
    let color := fun (G : SimpleGraph V) (c : V → Fin 3) =>
      (∀ a, c (none,a) = a) ∧ ∀ x y, G.Adj x y → c x ≠ c y
    let onto := fun (G : SimpleGraph V) => ∀ z : Fin n → Fin 3,
      ∃ c : V → Fin 3, color G c ∧ ∀ i, c (tip i,0) = z i
    let tests := (Finset.univ : Finset (Fin n → Finset (Fin 3))).filter
      (fun u => ∀ i, Odd (u i).card)
    let mass := fun (G : SimpleGraph V) (u : Fin n → Finset (Fin 3)) =>
      ((Finset.univ : Finset (V → Fin 3)).filter (fun c =>
        color G c ∧ ∀ i, c (tip i,0) ∈ u i)).card
    let failures := fun (G : SimpleGraph V) (k : Nat) =>
      (tests.filter (fun u => ¬ 2^k ∣ mass G u)).card
    (∀ G : SimpleGraph V, base G → onto G →
      failures G 1 ≤ 2^(n + min n h) ∧ ∀ k : Nat,
        failures G k ≤ 2^(n+h) * ((Finset.range k).sum (fun j => Nat.choose n j))) ∧
    ∃ G : SimpleGraph V, base G ∧ onto G ∧ failures G 1 = 2^(n + min n h) := by
  intro n h TS VS midS tipS auxS baseS colorS ontoS testsS massS failuresS
  have testEq : testsS = tests n := by
    ext u
    exact (by
      unfold testsS
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact (forall_congr' fun i=>(pinMem (u i)).symm).trans (testMem u).symm)
  have massEq (G : Graph n h) (u : Pins n) : massS G u = mass G u := by
    unfold massS mass
    apply congrArg Finset.card
    ext c
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  have failEq (G : Graph n h) (k : Nat) : failuresS G k=failures G k := by
    unfold failuresS failures
    apply congrArg Finset.card
    ext u
    simp only [Finset.mem_filter,testEq,massEq]
  constructor
  · intro G b o
    simp only [failEq]
    exact ⟨parityBound b o,fun k=>failuresBound b o k⟩
  · exact ⟨fixedGraph n h,fixedBase n h,fixedOnto n h,(failEq _ _).trans fixedParity⟩
