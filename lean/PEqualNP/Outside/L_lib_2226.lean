import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2226

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

variable {n : ℕ}

abbrev Pred (n : ℕ) := Fin n → Fin n → Prop

def Wire (s : List Gate) (p : Pred n) : Prop :=
  ∃ w < n+n+s.length, ∀ i j, ((Circuit.mk s w).eval (oneEach i j) = true ↔ p i j)

def Good (s : List Gate) := Monotone2 ⟨s,0⟩

def Ext (n : ℕ) (s t : List Gate) (k : ℕ) :=
  Good t ∧ t.length ≤ s.length + k ∧ ∀ p : Pred n, Wire s p → Wire t p

lemma reflE {s : List Gate} (h : Good s) : Ext n s s 0 := ⟨h, by omega, fun _ w => w⟩

lemma transE {s t u : List Gate} {k l m : ℕ} (h : Ext n s t k) (g : Ext n t u l)
    (hm : k+l ≤ m) : Ext n s u m :=
  ⟨g.1, by have := h.2.1; have := g.2.1; omega, fun p w => g.2.2 p (h.2.2 p w)⟩

lemma congW {s : List Gate} {p q : Pred n} (h : Wire s p) (e : ∀ i j, p i j ↔ q i j) :
    Wire s q := by
  obtain ⟨w,hw,h⟩ := h
  exact ⟨w,hw,fun i j => (h i j).trans (e i j)⟩

lemma lenW (s : List Gate) (i j : Fin n) :
    ((Circuit.mk s 0).wires (oneEach i j)).length = n+n+s.length := by
  induction s using List.reverseRecOn with
  | nil => simp [Circuit.wires, oneEach]
  | append_singleton s g ih =>
    simpa [Circuit.wires, List.foldl_append, Nat.add_assoc] using congrArg Nat.succ ih

lemma push {s : List Gate} (hs : Good s) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    Ext n s (s++[g]) 1 ∧ Wire (s++[g]) (fun i j : Fin n =>
      g.op.eval (g.inputs.map fun w => (Circuit.mk s w).eval (oneEach i j)) = true) := by
  constructor
  · refine ⟨?_, by simp, ?_⟩
    · intro x hx
      change x ∈ s ++ [g] at hx
      simp only [List.mem_append,List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hs x hx
      · exact hg
    · rintro p ⟨w,hw,h⟩
      refine ⟨w, by simp; omega, fun i j => ?_⟩
      have lt := (lenW s i j).symm ▸ hw
      simp only [Circuit.eval,Circuit.wires,List.foldl_append,List.foldl_cons,List.foldl_nil]
      unfold Circuit.wires at lt
      rw [List.getD_append _ _ _ _ lt]
      exact h i j
  · refine ⟨n+n+s.length, by simp, fun i j => ?_⟩
    simp only [Circuit.eval,Circuit.wires,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [← lenW s i j]
    simp [Circuit.wires,List.getD_eq_getElem?_getD]

lemma binary {s : List Gate} (hs : Good s) {p q : Pred n} (hp : Wire s p) (hq : Wire s q)
    (b : Bool) : ∃ t, Ext n s t 1 ∧ Wire t (fun i j => if b then p i j ∧ q i j else p i j ∨ q i j) := by
  obtain ⟨w,_,hw⟩ := hp
  obtain ⟨v,_,hv⟩ := hq
  cases b
  · obtain ⟨he,hh⟩ := push (n := n) hs ⟨.or,[w,v]⟩ (by simp)
    exact ⟨_,he,congW hh (by intro i j; simp [GateOp.eval, hw, hv])⟩
  · obtain ⟨he,hh⟩ := push (n := n) hs ⟨.and,[w,v]⟩ (by simp)
    exact ⟨_,he,congW hh (by intro i j; simp [GateOp.eval, hw, hv])⟩

def UnionP {ι : Type} (A : Finset ι) (P : ι → Pred n) : Pred n :=
  fun i j => ∃ a ∈ A, P a i j

lemma merge {ι : Type} (A : Finset ι) (P : ι → Pred n) {s : List Gate} (hs : Good s)
    (hw : ∀ a ∈ A, Wire s (P a)) (hne : A.Nonempty) :
    ∃ t, Ext n s t (A.card-1) ∧ Wire t (UnionP A P) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp at hne
  | @insert a A ha ih =>
    by_cases hA : A.Nonempty
    · obtain ⟨t,he,ht⟩ := ih (fun x hx => hw x (by simp [hx])) hA
      obtain ⟨u,hf,hu⟩ := binary he.1 (he.2.2 _ (hw a (by simp))) ht false
      exact ⟨u, transE he hf (by simp [ha]; have := hA.card_pos; omega),
        congW hu (by simp [UnionP])⟩
    · simp only [Finset.not_nonempty_iff_eq_empty] at hA
      subst A
      exact ⟨s,by simpa using reflE (n := n) hs,
        congW (hw a (by simp)) (by simp [UnionP])⟩

lemma batches {ι : Type} (A : Finset ι) (cost : ι → ℕ) (P : ι → Pred n)
    {s : List Gate} (hs : Good s)
    (step : ∀ a ∈ A, ∀ t, Good t → (∀ p : Pred n, Wire s p → Wire t p) →
      ∃ u, Ext n t u (cost a) ∧ Wire u (P a)) :
    ∃ t, Ext n s t (∑ a ∈ A, cost a) ∧ ∀ a ∈ A, Wire t (P a) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨s,by simpa using reflE (n := n) hs, by simp⟩
  | @insert a A ha ih =>
    obtain ⟨t,he,ht⟩ := ih (fun x hx => step x (by simp [hx]))
    obtain ⟨u,hf,hu⟩ := step a (by simp) t he.1 he.2.2
    refine ⟨u,transE he hf (by simp [ha,Nat.add_comm]),?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hu
    · exact hf.2.2 _ (ht x hx)

def bucket {ι κ : Type} [DecidableEq κ] (A : Finset ι) (f : ι → κ) (P : ι → Pred n) (b : κ) :=
  UnionP (A.filter (fun x => f x = b)) P

lemma groupW {ι κ : Type} [DecidableEq κ] (A : Finset ι) (f : ι → κ) (P : ι → Pred n)
    {s : List Gate} (hs : Good s) (hw : ∀ a ∈ A, Wire s (P a)) :
    ∃ t, Ext n s t (A.card - (A.image f).card) ∧ ∀ b ∈ A.image f, Wire t (bucket A f P b) := by
  classical
  let B := A.image f
  let fib := fun b => A.filter (fun a => f a = b)
  have ne (b) (hb : b ∈ B) : (fib b).Nonempty := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
  have sum : ∑ b ∈ B, (fib b).card = A.card :=
    (Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem f hx)).symm
  obtain ⟨t,he,ht⟩ := batches B (fun b => (fib b).card-1) (bucket A f P) hs (by
    intro b hb t ht keep
    exact merge (fib b) P ht (fun x hx => keep _ (hw x (Finset.mem_filter.mp hx).1)) (ne b hb))
  have eq : (∑ b ∈ B, ((fib b).card-1)) + B.card = A.card := by
    conv_lhs => rhs; rw [show B.card = ∑ _b ∈ B, 1 by simp]
    rw [← Finset.sum_add_distrib, ← sum]
    exact Finset.sum_congr rfl fun b hb => by have := (ne b hb).card_pos; omega
  exact ⟨t, by change Ext n s t (A.card-B.card); rwa [← Nat.eq_sub_of_add_eq eq] ,ht⟩

def Two {ι : Type} (A : Finset ι) (P : ι → Pred n) : Pred n :=
  fun i j => ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ P a i j ∧ P b i j

lemma twoW {ι : Type} (A : Finset ι) (P : ι → Pred n) {s : List Gate} (hs : Good s)
    (zero : Wire s (fun _ _ : Fin n => False)) (hw : ∀ a ∈ A, Wire s (P a)) :
    ∃ t, Ext n s t (3*A.card) ∧ Wire t (UnionP A P) ∧ Wire t (Two A P) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨s,by simpa using reflE (n := n) hs,congW zero (by simp [UnionP]),
      congW zero (by simp [Two])⟩
  | @insert a A ha ih =>
    obtain ⟨t,he,h₁,h₂⟩ := ih (fun x hx => hw x (by simp [hx]))
    have wa := he.2.2 _ (hw a (by simp))
    obtain ⟨u,hf,hu⟩ := binary he.1 wa h₁ true
    obtain ⟨v,hg,hv⟩ := binary hf.1 hu (hf.2.2 _ h₂) false
    obtain ⟨w,hh,hhw⟩ := binary hg.1 (hg.2.2 _ (hf.2.2 _ wa)) (hg.2.2 _ (hf.2.2 _ h₁)) false
    refine ⟨w,transE he (transE hf (transE hg hh (by decide : 1+1 ≤ 2)) (by decide : 1+2 ≤ 3))
      (by simp [ha,Nat.mul_add]),congW hhw (by simp [UnionP]),hh.2.2 _ (congW hv ?_)⟩
    intro i j
    simp only [Bool.false_eq_true, ite_false, ite_true, Two, UnionP, Finset.mem_insert]
    constructor
    · rintro (⟨hp,x,hx,hpx⟩ | ⟨x,hx,y,hy,hxy,hpx,hpy⟩)
      · exact ⟨a,Or.inl rfl,x,Or.inr hx,fun h => ha (h ▸ hx),hp,hpx⟩
      · exact ⟨x,Or.inr hx,y,Or.inr hy,hxy,hpx,hpy⟩
    · rintro ⟨x,rfl|hx,y,rfl|hy,hxy,hpx,hpy⟩
      · exact (hxy rfl).elim
      · exact Or.inl ⟨hpx,y,hy,hpy⟩
      · exact Or.inl ⟨hpy,x,hx,hpx⟩
      · exact Or.inr ⟨x,hx,y,hy,hxy,hpx,hpy⟩

def Diff {ι : Type} (A : Finset ι) (f : ι → ℕ) (P : ι → Pred n) : Pred n :=
  fun i j => ∃ x ∈ A, ∃ y ∈ A, f x ≠ f y ∧ P x i j ∧ P y i j

lemma coord {ι : Type} (A : Finset ι) (f : ι → ℕ) (P : ι → Pred n) (z : ℕ)
    (small : ∀ x ∈ A, f x < z) {s : List Gate} (hs : Good s)
    (zero : Wire s (fun _ _ : Fin n => False)) (hw : ∀ a ∈ A, Wire s (P a)) :
    ∃ t, Ext n s t (A.card+2*z) ∧ Wire t (Diff A f P) := by
  classical
  obtain ⟨t,he,ht⟩ := groupW A f P hs hw
  obtain ⟨u,hf,_,hu⟩ := twoW _ _ he.1 (he.2.2 _ zero) ht
  have hc : (A.image f).card ≤ z := by
    have h := Finset.card_le_card (show A.image f ⊆ Finset.range z by
      intro b hb; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_range.mpr (small x hx))
    simpa using h
  refine ⟨u,transE he hf (by have := Finset.card_image_le (s := A) (f := f); omega),congW hu ?_⟩
  intro i j
  simp only [Two,bucket,UnionP,Finset.mem_filter,Diff]
  constructor
  · rintro ⟨_,_,_,_,hne,⟨x,⟨hx,rfl⟩,hp⟩,y,⟨hy,rfl⟩,hq⟩
    exact ⟨x,hx,y,hy,hne,hp,hq⟩
  · rintro ⟨x,hx,y,hy,hne,hp,hq⟩
    exact ⟨_,Finset.mem_image_of_mem f hx,_,Finset.mem_image_of_mem f hy,hne,
      ⟨x,⟨hx,rfl⟩,hp⟩,y,⟨hy,rfl⟩,hq⟩

lemma compareW {ι : Type} (A : Finset ι) (f : ι → ℕ) (P : ι → Pred n) (z : ℕ) (hz : 0 < z)
    (small : ∀ x ∈ A, f x < z*z) {s : List Gate} (hs : Good s)
    (zero : Wire s (fun _ _ : Fin n => False)) (hw : ∀ a ∈ A, Wire s (P a)) :
    ∃ t, Ext n s t (A.card+(A.image f).card+4*z+1) ∧ Wire t (Diff A f P) := by
  classical
  obtain ⟨t,he,ht⟩ := groupW A f P hs hw
  obtain ⟨u,hf,hu⟩ := coord _ (fun b => b/z) _ z (by
    intro b hb; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
    exact (Nat.div_lt_iff_lt_mul hz).mpr (small x hx)) he.1 (he.2.2 _ zero) ht
  obtain ⟨v,hg,hv⟩ := coord _ (fun b => b%z) _ z (fun _ _ => Nat.mod_lt _ hz)
    hf.1 (hf.2.2 _ (he.2.2 _ zero)) (fun b hb => hf.2.2 _ (ht b hb))
  obtain ⟨w,hh,hhw⟩ := binary hg.1 (hg.2.2 _ hu) hv false
  refine ⟨w,transE he (transE hf (transE hg hh (le_refl _)) (le_refl _))
    (by have := Finset.card_image_le (s := A) (f := f); omega),congW hhw ?_⟩
  intro i j
  simp only [Bool.false_eq_true,ite_false,Diff,bucket,UnionP,Finset.mem_filter]
  constructor
  · rintro (⟨_,_,_,_,hd,⟨x,⟨hx,rfl⟩,hp⟩,y,⟨hy,rfl⟩,hq⟩ |
        ⟨_,_,_,_,hd,⟨x,⟨hx,rfl⟩,hp⟩,y,⟨hy,rfl⟩,hq⟩)
    all_goals exact ⟨x,hx,y,hy,fun e => hd (by simp [e]),hp,hq⟩
  · rintro ⟨x,hx,y,hy,hd,hp,hq⟩
    by_cases h : f x/z = f y/z
    · right
      have h' : f x%z ≠ f y%z := by
        intro e; apply hd
        have h₁ := Nat.mod_add_div (f x) z
        have h₂ := Nat.mod_add_div (f y) z
        rw [e,h,h₂] at h₁
        exact h₁.symm
      exact ⟨_,Finset.mem_image_of_mem f hx,_,Finset.mem_image_of_mem f hy,h',
        ⟨x,⟨hx,rfl⟩,hp⟩,y,⟨hy,rfl⟩,hq⟩
    · left
      exact ⟨_,Finset.mem_image_of_mem f hx,_,Finset.mem_image_of_mem f hy,h,
        ⟨x,⟨hx,rfl⟩,hp⟩,y,⟨hy,rfl⟩,hq⟩

def inputP : Fin n ⊕ Fin n → Pred n :=
  Sum.elim (fun x i _ => x = i) (fun y _ j => y = j)

lemma inputW (x : Fin n ⊕ Fin n) : Wire [] (inputP x) := by
  cases x with
  | inl x =>
    refine ⟨x.val,by have := x.isLt; simp; omega,fun i j => ?_⟩
    simp [Circuit.eval,Circuit.wires,oneEach,List.getD_eq_getElem?_getD,
      List.getElem?_append_left (show x.val < (List.ofFn (fun k : Fin n => decide (k=i))).length by simp),
      inputP]
  | inr x =>
    refine ⟨n+x.val,by simp,fun i j => ?_⟩
    simp [Circuit.eval,Circuit.wires,oneEach,List.getD_eq_getElem?_getD,inputP]

abbrev width (n : ℕ) := Nat.sqrt (n+3)+1

lemma sideW (U V : Finset (Fin n)) (r c : Fin n → ℕ) (D : Finset ℕ)
    (hr : ∀ i ∈ U, r i ∈ D) (hc : ∀ j ∈ V, c j ∈ D) (hd : ∀ x ∈ D, x ≤ n+3)
    {s : List Gate} (hs : Good s) (zero : Wire s (fun _ _ : Fin n => False))
    (hw : ∀ x, Wire s (inputP x : Pred n)) :
    ∃ t, Ext n s t (U.card+V.card+D.card+4*width n+1) ∧
      Wire t (fun i j => i ∈ U ∧ j ∈ V ∧ r i ≠ c j) := by
  classical
  let A := U.disjSum V
  let f := Sum.elim r c
  have sub : A.image f ⊆ D := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
    cases x with
    | inl x => exact hr x (by simpa [A] using hx)
    | inr x => exact hc x (by simpa [A] using hx)
  obtain ⟨t,he,ht⟩ := compareW A f inputP (width n) (by simp [width]) (fun x hx =>
    lt_of_le_of_lt (hd _ (sub (Finset.mem_image_of_mem f hx))) (Nat.lt_succ_sqrt _)) hs zero (fun x _ => hw x)
  refine ⟨t,transE he (reflE he.1) (by
    have := Finset.card_le_card sub; simp [A] at *; omega),congW ht ?_⟩
  intro i j
  constructor
  · rintro ⟨x,hx,y,hy,ne,hp,hq⟩
    cases x <;> cases y <;> simp [inputP] at hp hq <;> subst_vars <;> simp_all [f,A]
    exact Ne.symm ne
  · rintro ⟨hi,hj,ne⟩
    exact ⟨.inl i,by simpa [A],.inr j,by simpa [A],ne,rfl,rfl⟩

lemma finishW {F : Fin n → Fin n → Bool} {p : Pred n} {s : List Gate} {k : ℕ}
    (hs : Good s) (len : s.length ≤ k) (hw : Wire s p) (eq : ∀ i j, p i j ↔ F i j = true) :
    RepSizeAtMost F k := by
  obtain ⟨w,_,hw⟩ := hw
  exact ⟨⟨s,w⟩,hs,len,fun i j => Bool.eq_iff_iff.mpr ((hw i j).trans (eq i j))⟩

noncomputable def label (p : Fin n → Prop) : ℕ := by
  classical
  exact if h : ∃ x, p x then h.choose.val else n

lemma label_le (p : Fin n → Prop) : label p ≤ n := by
  unfold label
  split
  · exact Nat.le_of_lt (Fin.isLt _)
  · rfl

lemma label_eq (p : Fin n → Prop) (uniq : ∀ x y, p x → p y → x = y) (x : Fin n) :
    label p = x.val ↔ p x := by
  classical
  unfold label
  split
  next h =>
    constructor
    · intro e; exact Fin.ext e ▸ h.choose_spec
    · intro hx; exact congrArg Fin.val (uniq _ _ h.choose_spec hx)
  next h => simp [ne_of_gt x.isLt, show ¬ p x from fun hx => h ⟨x,hx⟩]

lemma bounds (R C : Finset (Fin n)) (P : Pred n)
    (row : ∀ i ∈ R, ∀ x y, ¬ P i x → ¬ P i y → x=y)
    (holeC : ∀ i ∈ R, ∀ j, ¬ P i j → j ∈ C)
    (col : ∀ j ∈ C, ∀ x y, x ∉ R → y ∉ R → ¬ P x j → ¬ P y j → x=y)
    (off : ∀ i ∉ R, ∀ j ∉ C, ¬ P i j)
    (F : Fin n → Fin n → Bool) (eq : ∀ i j, P i j ↔ F i j = true) :
    RepSizeAtMost F (4*n+8*width n+16) ∧
    (∀ guard : Option (Fin n), (∀ i j, P i j → guard ≠ some i) →
      (∀ i ∉ R, ∀ j ∈ C, guard ≠ some i → P i j) →
      RepSizeAtMost F (3*n+4*width n+12)) := by
  classical
  let r := fun i => label (fun j => ¬ P i j)
  have rle i : r i ≤ n := label_le _
  have re i (hi : i ∈ R) j : r i = j.val ↔ ¬ P i j := label_eq _ (row i hi) j
  have hs : Good [] := by intro g h; simp at h
  obtain ⟨he,hz⟩ := push (n := n) hs ⟨.or,[]⟩ (by simp)
  let s : List Gate := [⟨.or,[]⟩]
  have zero : Wire s (fun _ _ : Fin n => False) := congW hz (by simp [GateOp.eval])
  have inp (x) : Wire s (inputP x : Pred n) := he.2.2 _ (inputW x)
  have len : s.length = 1 := rfl
  constructor
  · let D := insert (n+1) (R.image r)
    let c := fun j : Fin n => if j.val ∈ R.image r then j.val else n+1
    have dcard : D.card ≤ R.card+1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
    obtain ⟨t,et,wt⟩ := sideW R Finset.univ r c D
      (fun i hi => Finset.mem_insert_of_mem (Finset.mem_image_of_mem r hi))
      (by intro j _; dsimp [c]; split <;> simp_all [D])
      (by intro x hx; rcases Finset.mem_insert.mp hx with rfl|hx
          · omega
          · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx; have := rle i; omega)
      he.1 zero inp
    have same (i j) (hi : i ∈ R) : r i = c j ↔ ¬ P i j := by
      dsimp [c]; split
      · exact re i hi j
      · rename_i hn
        have hh : r i ≠ j.val := fun e => hn (e ▸ Finset.mem_image_of_mem r hi)
        have := rle i
        simp [show r i ≠ n+1 by omega, ← re i hi j, hh]
    let B := Rᶜ
    let q := fun j => label (fun i => i ∈ B ∧ ¬ P i j)
    let E := insert n (B.image Fin.val)
    have qeq j (hj : j ∈ C) i : q j = i.val ↔ i ∈ B ∧ ¬ P i j := by
      apply label_eq
      intro x y hx hy
      exact col j hj x y (Finset.mem_compl.mp hx.1) (Finset.mem_compl.mp hy.1) hx.2 hy.2
    have ecard : E.card ≤ B.card+1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
    obtain ⟨u,eu,wu⟩ := sideW B C Fin.val q E
      (fun i hi => Finset.mem_insert_of_mem (Finset.mem_image_of_mem Fin.val hi))
      (by intro j hj; unfold q label; split
          next h => exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem Fin.val h.choose_spec.1)
          next => exact Finset.mem_insert_self ..)
      (by intro x hx; rcases Finset.mem_insert.mp hx with rfl|hx
          · omega
          · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx; have := i.isLt; omega)
      et.1 (et.2.2 _ zero) (fun x => et.2.2 _ (inp x))
    obtain ⟨v,ev,wv⟩ := binary eu.1 (eu.2.2 _ wt) wu false
    apply finishW ev.1 _ wv
    · intro i j
      apply Iff.trans _ (eq i j)
      by_cases hi : i ∈ R
      · simp [B,hi,same i j hi]
      · by_cases hj : j ∈ C
        · have hb : i ∈ B := Finset.mem_compl.mpr hi
          simp [hi,hb,hj,ne_comm (a := i.val), qeq j hj i]
        · simp [hi,hj,off i hi j hj]
    · have h₁ := et.2.1
      have h₂ := eu.2.1
      have h₃ := ev.2.1
      change t.length ≤ s.length + _ at h₁
      have hB : B.card + R.card = n := by simp [B,Finset.card_compl]; have := Finset.card_le_univ R; simp at this; omega
      have hC := Finset.card_le_univ C
      simp only [Finset.card_univ,Fintype.card_fin] at h₁ hC
      omega
  · intro guard live active
    let U := Finset.univ.filter (fun i => guard ≠ some i)
    let rr := fun i => if i ∈ R then r i else n+2
    let cc := fun j : Fin n => if j ∈ C then j.val else n+2
    obtain ⟨t,et,wt⟩ := sideW U Finset.univ rr cc (Finset.range (n+3))
      (by intro i _; simp only [Finset.mem_range,rr]; have := rle i; split <;> omega)
      (by intro j _; simp only [Finset.mem_range,cc]; have := j.isLt; split <;> omega)
      (by intro x hx; have := Finset.mem_range.mp hx; omega) he.1 zero inp
    apply finishW et.1 _ wt
    · intro i j
      apply Iff.trans _ (eq i j)
      by_cases hg : guard = some i
      · have hn : ¬ P i j := fun hp => live i j hp hg
        simp [U,hg,hn]
      · by_cases hi : i ∈ R
        · by_cases hj : j ∈ C
          · simp [U,hg,rr,cc,hi,hj,re i hi j]
          · have hp : P i j := by by_contra hn; exact hj (holeC i hi j hn)
            have := rle i
            simp [U,hg,rr,cc,hi,hj,hp,show r i ≠ n+2 by omega]
        · by_cases hj : j ∈ C
          · have := j.isLt
            simp [U,hg,rr,cc,hi,hj,active i hi j hj hg,show n+2 ≠ j.val by omega]
          · simp [U,hg,rr,cc,hi,hj,off i hi j hj]
    · have h := et.2.1
      change t.length ≤ s.length + _ at h
      have hu := Finset.card_le_univ U
      simp only [Finset.card_univ,Fintype.card_fin,Finset.card_range] at h hu
      omega

end PEqualNP.Outside.L_lib_2226

open PEqualNP.Outside.L_lib_2226 in
theorem PEqualNP.Outside.L_lib_2226 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n k : ℕ) (a d b e : Fin k → Fin n) (g : Fin k → Option (Fin n)),
  (∀ t, a t ≠ d t ∧ b t ≠ e t ∧ g t ≠ some (a t) ∧ g t ≠ some (d t)) →
  let F := fun (i j : Fin n) => decide (∃ t : Fin k, g t ≠ some i ∧
    ((i = a t ∨ j = b t) ↔ ¬ (i = d t ∨ j = e t)))
  let z := Nat.sqrt (n + 3) + 1
  PEqualNP.Represents.RepSizeAtMost F (4 * n + 8 * z + 16) ∧
    ((∃ guard : Option (Fin n), ∀ t, g t = guard) →
      PEqualNP.Represents.RepSizeAtMost F (3 * n + 4 * z + 12))) := by
  classical
  intro n k a d b e g h
  let P : Pred n := fun i j => ∃ t, g t ≠ some i ∧
    ((i = a t ∨ j = b t) ↔ ¬ (i = d t ∨ j = e t))
  let R := Finset.univ.filter (fun i => ∃ t, i = a t ∨ i = d t)
  let C := Finset.univ.filter (fun j => ∃ t, j = b t ∨ j = e t)
  have miss (i j t) (hr : i = a t ∨ i = d t) (hn : ¬ P i j) :
      j = (if i = a t then e t else b t) := by
    obtain ⟨had,_,hga,hgd⟩ := h t
    rcases hr with rfl | rfl
    · simp only [ite_true]
      by_contra hj
      exact hn ⟨t,hga,by simp [had,hj]⟩
    · simp only [Ne.symm had,ite_false]
      by_contra hj
      exact hn ⟨t,hgd,by simp [Ne.symm had,hj]⟩
  have outside (i : Fin n) (hi : i ∉ R) (t) : i ≠ a t ∧ i ≠ d t := by
    exact ⟨fun he => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,Or.inl he⟩),
      fun he => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,Or.inr he⟩)⟩
  have hit (i j t) (hi : i ∉ R) (hj : j = b t ∨ j = e t) (hg : g t ≠ some i) : P i j := by
    obtain ⟨ha,hd⟩ := outside i hi t
    have hb := (h t).2.1
    refine ⟨t,hg,?_⟩
    rcases hj with rfl | rfl <;> simp [ha,hd,hb,Ne.symm hb]
  obtain ⟨main,common⟩ := bounds R C P (by
    intro i hi x y hx hy
    obtain ⟨t,ht⟩ := (Finset.mem_filter.mp hi).2
    exact (miss i x t ht hx).trans (miss i y t ht hy).symm)
    (by
      intro i hi j hj
      obtain ⟨t,ht⟩ := (Finset.mem_filter.mp hi).2
      have hm := miss i j t ht hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,?_⟩
      split at hm
      · exact Or.inr hm
      · exact Or.inl hm)
    (by
      intro j hj x y hx hy hpx hpy
      obtain ⟨t,ht⟩ := (Finset.mem_filter.mp hj).2
      have ex : g t = some x := by by_contra hn; exact hpx (hit x j t hx ht hn)
      have ey : g t = some y := by by_contra hn; exact hpy (hit y j t hy ht hn)
      exact Option.some.inj (ex.symm.trans ey))
    (by
      intro i hi j hj
      rintro ⟨t,_,ht⟩
      obtain ⟨ha,hd⟩ := outside i hi t
      have hcol : ¬ (j = b t ∨ j = e t) := fun hh =>
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,hh⟩)
      have hb : j ≠ b t := fun hh => hcol (Or.inl hh)
      have he : j ≠ e t := fun hh => hcol (Or.inr hh)
      simp [ha,hd,hb,he] at ht)
    (fun i j => @decide (P i j) (Classical.propDecidable _)) (by simp)
  refine ⟨main,?_⟩
  rintro ⟨guard,hguard⟩
  apply common guard
  · rintro i j ⟨t,hg,_⟩
    simpa only [hguard t] using hg
  · intro i hi j hj hg
    obtain ⟨t,ht⟩ := (Finset.mem_filter.mp hj).2
    exact hit i j t hi ht (by simpa only [hguard t] using hg)
