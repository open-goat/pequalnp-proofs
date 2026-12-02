import PEqualNP.Defs
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.GroupTheory.Perm.Sign

namespace PEqualNP.Outside.L_pcx_587.Local
open Finset
def read {I : Type} [Fintype I] [DecidableEq I]
    (M : Finset (I × I)) (p : Equiv.Perm I) : Int :=
  ∏ i, if (i,p i)∈M then (-1 : Int) else 1
def signBit (b : Bool) : Int := if b then -1 else 1
def term (a b : Int) : Int := if a= -1 ∧ b= -1 then -1 else 1
def agrees {I : Type} [Fintype I] [DecidableEq I]
    (H C : Finset (I × I)) (flip : Bool) (g : Nat) (U V : Fin g → Finset (I × I)) : Prop :=
  ∀ p : Equiv.Perm I, (∀ i,(i,p i)∈H) →
    (Equiv.Perm.sign p : Int)=signBit flip*read C p*∏ a,term (read (U a) p) (read (V a) p)
def correction : Finset (Fin 3 × Fin 3) := {(0,0),(1,1)}
def west : Finset (Fin 3 × Fin 3) := {(0,1)}
def east : Finset (Fin 3 × Fin 3) := {(1,0)}

theorem localIdentity : ∀ p : Equiv.Perm (Fin 3),
    (Equiv.Perm.sign p : Int) = read correction p * term (read west p) (read east p) := by
  decide +kernel

theorem boundary : ∀ p : Equiv.Perm (Fin 3), p 0=0 →
    read west p=1 ∧ read east p=1 := by
  decide +kernel

theorem localNoLinear : ∀ C : Finset (Fin 3 × Fin 3), ∀ flip : Bool,
    ∃ p : Equiv.Perm (Fin 3), (Equiv.Perm.sign p : Int) ≠ signBit flip*read C p := by
  decide +kernel

end PEqualNP.Outside.L_pcx_587.Local

namespace PEqualNP.Outside.L_pcx_587.Rank
open Finset
abbrev F := ZMod 2
abbrev W (g : Nat) := Fin g → Bool → F

def pair {g : Nat} (x y : W g) : F :=
  ∑ i, (x i false * y i true + x i true * y i false)

theorem symm {g : Nat} (x y : W g) : pair x y=pair y x := by
  unfold pair
  apply sum_congr rfl
  intro i _
  ring

theorem alt {g : Nat} (x : W g) : pair x x=0 := by
  unfold pair
  apply sum_eq_zero
  intro i _
  rw [mul_comm (x i true),←two_mul]
  have h : (2:F)=0 := by decide
  rw [h,zero_mul]

def against {g : Nat} (y : W g) : W g →ₗ[F] F where
  toFun x := pair x y
  map_add' x z := by
    simp only [pair,Pi.add_apply]
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  map_smul' c x := by
    simp only [pair,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring

theorem pair_lift {g : Nat} (x y : W g) : against y x=pair x y := rfl

theorem bound {t g : Nat} (x y : Fin t → W g)
    (xy : ∀ i, pair (x i) (y i)=1)
    (cross : ∀ i j, i≠j → ∀ a∈({x i,y i} : Set (W g)), ∀ b∈({x j,y j} : Set (W g)), pair a b=0) :
    t≤g := by
  classical
  let f (i : Bool × Fin t) : W g := if i.1 then x i.2 else y i.2
  have vals (i j : Bool × Fin t) : pair (f i) (f (!j.1,j.2)) = if i=j then 1 else 0 := by
    rcases i with ⟨b,i⟩
    rcases j with ⟨c,j⟩
    by_cases e : i=j
    · subst j
      cases b <;> cases c <;> simp [f,xy,alt,symm (y i) (x i)]
    · rw [if_neg (fun h => e (congrArg Prod.snd h))]
      apply cross i j e
      · cases b <;> simp [f]
      · cases c <;> simp [f]
  have lin : LinearIndependent F f := by
    apply Fintype.linearIndependent_iff.mpr
    intro u zero j
    have h := congrArg (against (f (!j.1,j.2))) zero
    simp only [map_sum,map_smul,pair_lift,map_zero,smul_eq_mul,vals] at h
    simpa using h
  have z := lin.fintype_card_le_finrank
  simp [Module.finrank_pi_fintype] at z
  omega
end PEqualNP.Outside.L_pcx_587.Rank

namespace PEqualNP.Outside.L_pcx_587.Quadratic
open Finset PEqualNP.Outside.L_pcx_587.Rank
def Q {g : Nat} (v : W g) : F := ∑ a,v a false*v a true
theorem qzero {g : Nat} : Q (0 : W g)=0 := by simp [Q]
theorem polar {g : Nat} (x y : W g) : Q (x+y)=Q x+Q y+pair x y := by
  simp only [Q,pair,Pi.add_apply,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

theorem qsum {α : Type} {g : Nat} (S : Finset α) (v : α→W g)
    (orth : ∀ a∈S,∀ b∈S,pair (v a) (v b)=0) :
    Q (∑ a∈S,v a)=∑ a∈S,Q (v a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [qzero]
  | @insert a S an ih =>
    have base := ih (fun x hx y hy => orth x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
    have h : pair (v a) (∑ x∈S, v x)=0 := by
      rw [symm,←pair_lift,map_sum]
      apply sum_eq_zero
      intro x hx
      exact orth x (mem_insert_of_mem hx) a (mem_insert_self _ _)
    rw [sum_insert an,sum_insert an,polar,base,h,add_zero]

theorem obstruction {α : Type} [Fintype α] {g : Nat}
    (v : α → W g) (L target : α → F) (c : F)
    (vz : (∑ a,v a)=0) (lin0 : (∑ a,L a)=0)
    (target1 : (∑ a,target a)=1) (even : (Fintype.card α:F)=0)
    (fit : ∀ a, target a=c+L a+Q (v a)) :
    ∃ a b, pair (v a) (v b)=1 := by
  classical
  by_contra! h
  have z (a b : α) : pair (v a) (v b)=0 := by
    have eq : ∀ x : F, x≠1 → x=0 := by decide
    exact eq _ (h a b)
  have qs := qsum univ v (fun a _ b _ => z a b)
  rw [vz,qzero] at qs
  have total := congrArg (fun f : α→F => ∑ a,f a) (funext fit)
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,even,zero_mul,zero_add,lin0,target1,←qs] at total
  exact one_ne_zero total
end PEqualNP.Outside.L_pcx_587.Quadratic

namespace PEqualNP.Outside.L_pcx_587.PolarBox
open Finset PEqualNP.Outside.L_pcx_587.Rank PEqualNP.Outside.L_pcx_587.Quadratic
theorem pair_add {g : Nat} (a b c : W g) : pair (a+b) c=pair a c+pair b c := by
  rw [←pair_lift,map_add,pair_lift,pair_lift]
theorem pair_add_r {g : Nat} (a b c : W g) : pair a (b+c)=pair a b+pair a c := by
  rw [symm,pair_add,symm b a,symm c a]
theorem cancel (x : F) : x+x=0 := CharTwo.add_self_eq_zero x
theorem rearrange (a b c d e f : F) :
    (a+b+c+d+e+f)+(a+b+d)+(a+c+e)+a=f := by
  calc
    _ = (a+a)+(a+a)+(b+b)+(c+c)+(d+d)+(e+e)+f := by ring
    _ = _ := by simp [cancel]
theorem second {g : Nat} (w x y : W g) :
    Q (w+x+y)+Q (w+x)+Q (w+y)+Q w=pair x y := by
  rw [polar (w+x) y,polar w x,polar w y,pair_add]
  calc
    _ = (Q w+Q x+Q y+pair w x+pair w y+pair x y)+
        (Q w+Q x+pair w x)+(Q w+Q y+pair w y)+Q w := by ring
    _ = _ := rearrange _ _ _ _ _ _

theorem oneState {ι α E : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid E]
    (e : ι→α→E) (base : α) (i : ι) (a : α) :
    (∑ k,e k (Function.update (fun _ => base) i a k))=
      e i a + ∑ k∈(univ : Finset ι).erase i,e k base := by
  have h := sum_erase_add (s := (univ : Finset ι))
    (f := fun k => e k (Function.update (fun _ => base) i a k)) (mem_univ i)
  have same : (∑ j ∈ (univ : Finset ι).erase i,e j (Function.update (fun _ => base) i a j)) =
      ∑ j ∈ (univ : Finset ι).erase i,e j base := by
    apply sum_congr rfl
    intro j hj
    simp [Function.update_of_ne (mem_erase.mp hj).1]
  rw [same,Function.update_self] at h
  rw [←h,add_comm]

theorem twoState {ι α E : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid E]
    (e : ι→α→E) (base : α) {i j : ι} (ne : i≠j) (a b : α) :
    (∑ k,e k (Function.update (Function.update (fun _ => base) i a) j b k))=
      e i a + e j b + ∑ k∈((univ : Finset ι).erase i).erase j,e k base := by
  let s := Function.update (Function.update (fun _ : ι => base) i a) j b
  let f (k : ι) := e k (s k)
  have H := sum_erase_add (s := (univ : Finset ι)) (f := f) (mem_univ i)
  have R : j∈(univ : Finset ι).erase i := by simp [Ne.symm ne]
  have B := sum_erase_add (s := (univ : Finset ι).erase i) (f := f) R
  have fi : f i = e i a := by simp [f,s,Function.update_of_ne ne]
  have fj : f j = e j b := by simp [f,s]
  have same : (∑ k∈((univ : Finset ι).erase i).erase j,f k)=
      ∑ k∈((univ : Finset ι).erase i).erase j,e k base := by
    apply sum_congr rfl
    intro k a
    obtain ⟨u,v⟩ := mem_erase.mp a
    have w := (mem_erase.mp v).1
    simp [f,s,Function.update_of_ne u,Function.update_of_ne w]
  change (∑ j,f j)=_
  rw [←H,←B,same,fi,fj]
  ac_rfl

end PEqualNP.Outside.L_pcx_587.PolarBox

namespace PEqualNP.Outside.L_pcx_587.Product
open Finset PEqualNP.Outside.L_pcx_587.Rank PEqualNP.Outside.L_pcx_587.Quadratic PEqualNP.Outside.L_pcx_587.PolarBox

theorem normalized {α : Type} [Fintype α] {t g : Nat}
    (base : α) (T : α→F) (L : Fin t→α→F) (v : Fin t→α→W g) (c : F)
    (even : (Fintype.card α:F)=0) (odd : ∑ a,T a=1)
    (l0 : ∀ i, ∑ a,L i a=0) (v0 : ∀ i, ∑ a,v i a=0)
    (vb : ∀ i, v i base=0)
    (fit : ∀ x : Fin t→α, (∑ i,T (x i)) = c+(∑ i,L i (x i))+Q (∑ i,v i (x i))) :
    t≤g := by
  classical
  have aux (i : Fin t) : ∃ a b,pair (v i a) (v i b)=1 := by
    let a1 := ∑ k∈(univ : Finset (Fin t)).erase i, L k base
    let a2 := ∑ k∈(univ : Finset (Fin t)).erase i, T base
    apply obstruction (v i) (L i) T (c+a1-a2) (v0 i) (l0 i) odd even
    intro a
    have h := fit (Function.update (fun _ => base) i a)
    rw [oneState (fun _ => T),oneState L,oneState v] at h
    simp only [vb,sum_const_zero,add_zero] at h
    change T a + a2 = c + (L i a+a1)+Q (v i a) at h
    linear_combination h
  have crossed (i j : Fin t) (ne : i≠j) (a b : α) : pair (v i a) (v j b)=0 := by
    let S := ((univ : Finset (Fin t)).erase i).erase j
    let a1 := ∑ k∈S,L k base
    let a2 := ∑ _k∈S,T base
    have h (x y : α) : T x + T y + a2 =
        c+(L i x+L j y+a1)+Q (v i x+v j y) := by
      have u := fit (Function.update (Function.update (fun _ => base) i x) j y)
      rw [twoState (fun _ => T) base ne,twoState L base ne,twoState v base ne] at u
      simpa only [vb,sum_const_zero,add_zero] using u
    have h1 := h a b
    have h2 := h a base
    have h3 := h base b
    have h4 := h base base
    rw [vb j,add_zero] at h2
    rw [vb i,zero_add] at h3
    simp only [vb,add_zero,qzero] at h4
    rw [polar] at h1
    linear_combination -h1+h2+h3-h4
  choose a b ab using aux
  apply bound (fun i=>v i (a i)) (fun i=>v i (b i)) ab
  intro i j ij u hu w hw
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu hw
  rcases hu with rfl|rfl <;> rcases hw with rfl|rfl <;> apply crossed i j ij

end PEqualNP.Outside.L_pcx_587.Product

namespace PEqualNP.Outside.L_pcx_587.Center
open Finset PEqualNP.Outside.L_pcx_587.Rank PEqualNP.Outside.L_pcx_587.Quadratic PEqualNP.Outside.L_pcx_587.PolarBox

theorem self {g : Nat} (x : W g) : x+x=0 := by
  funext a b
  exact cancel (x a b)

theorem sumRight {α : Type} [Fintype α] {g : Nat} (u : W g) (v : α→W g) :
    pair u (∑ a,v a)=∑ a,pair u (v a) := by
  rw [symm,←pair_lift,map_sum]
  apply sum_congr rfl
  intro a _
  rw [pair_lift,symm]

theorem centered {α : Type} [Fintype α] {t g : Nat}
    (base : α) (T : α→F) (L : Fin t→α→F) (v : Fin t→α→W g) (c : F)
    (even : (Fintype.card α:F)=0) (odd : ∑ a,T a=1)
    (l0 : ∀ i, ∑ a,L i a=0) (v0 : ∀ i, ∑ a,v i a=0)
    (fit : ∀ x : Fin t→α, (∑ i,T (x i)) = c+(∑ i,L i (x i))+Q (∑ i,v i (x i))) :
    t≤g := by
  let W0 := ∑ i,v i base
  let w i a := v i a+v i base
  let l i a := L i a+pair W0 (w i a)
  have w0 (i : Fin t) : ∑ a,w i a=0 := by
    funext j b
    have e := congrArg (fun k : W g => k j b) (v0 i)
    change (∑ a,w i a) j b=0
    simp only [Finset.sum_apply,Pi.zero_apply] at e ⊢
    simp [w,Pi.add_apply,sum_add_distrib,e,nsmul_eq_mul,even]
  have lt (i : Fin t) : ∑ a,l i a=0 := by
    simp only [l,sum_add_distrib]
    rw [l0,←sumRight,w0]
    simp [pair]
  have cb (i : Fin t) : w i base=0 := self _
  apply PEqualNP.Outside.L_pcx_587.Product.normalized base T l w (c+Q W0) even odd lt w0 cb
  intro x
  have h : (∑ i,v i (x i))=W0+∑ i,w i (x i) := by
    unfold W0 w
    rw [sum_add_distrib]
    calc
      _ = (∑ i,v i (x i)) + ((∑ i,v i base)+(∑ i,v i base)) := by rw [self,add_zero]
      _ = _ := by ac_rfl
  have r := fit x
  rw [h,polar,sumRight] at r
  simp only [l,sum_add_distrib]
  linear_combination r

end PEqualNP.Outside.L_pcx_587.Center

namespace PEqualNP.Outside.L_pcx_587.Parity
open Finset PEqualNP.Outside.L_pcx_587.Rank PEqualNP.Outside.L_pcx_587.Quadratic PEqualNP.Outside.L_pcx_587.Local
def edgeBit {I : Type} [Fintype I] [DecidableEq I]
    (M : Finset (I × I)) (p : Equiv.Perm I) : F :=
  ∑ i, if (i,p i)∈M then 1 else 0
def signVal {I : Type} [Fintype I] [DecidableEq I] (p : Equiv.Perm I) : F :=
  if Equiv.Perm.sign p=1 then 0 else 1

theorem zeroRow : ∀ (i : Fin 3) (C : Finset (Fin 3)),
    (∑ p : Equiv.Perm (Fin 3), if p i∈C then (1:F) else 0)=0 := by decide +kernel

theorem zeroLin (C : Finset (Fin 3 × Fin 3)) : ∑ p : Equiv.Perm (Fin 3),edgeBit C p=0 := by
  rw [show (∑ p : Equiv.Perm (Fin 3),edgeBit C p) =
      ∑ p : Equiv.Perm (Fin 3),∑ i : Fin 3, if (i,p i)∈C then (1:F) else 0 from rfl, sum_comm]
  apply sum_eq_zero
  intro i _
  simpa using zeroRow i (univ.filter fun j => (i,j)∈C)

theorem oddSign : (∑ p : Equiv.Perm (Fin 3),signVal p)=1 := by decide +kernel
theorem evenCount : (Fintype.card (Equiv.Perm (Fin 3)):F)=0 := by decide +kernel

def localMarks {t : Nat} (M : Finset ((Fin t×Fin 3)×(Fin t×Fin 3))) (i : Fin t) :
    Finset (Fin 3 × Fin 3) := univ.filter fun ab => ((i,ab.1),(i,ab.2))∈M

theorem factorRead {t : Nat} (M : Finset ((Fin t×Fin 3)×(Fin t×Fin 3)))
    (p : Fin t → Equiv.Perm (Fin 3)) :
    edgeBit M (Equiv.prodCongrRight p)=∑ i,edgeBit (localMarks M i) (p i) := by
  rw [edgeBit,Fintype.sum_prod_type]
  simp only [edgeBit,localMarks,mem_filter,mem_univ,true_and]
  rfl

def exp (x : F) : Int := if x=0 then 1 else -1
theorem expInjective : Function.Injective exp := by decide +kernel
theorem expSum : ∀ a b : F, exp (a+b)=exp a*exp b := by decide +kernel
theorem expProduct : ∀ a b : F, exp (a*b)=term (exp a) (exp b) := by decide +kernel
theorem expBool : ∀ b : Bool, exp (if b then 1 else 0)=signBit b := by decide +kernel
theorem expZero : exp 0=1 := by decide

theorem expSums {J : Type} (S : Finset J) (z : J→F) :
    exp (∑ i∈S,z i)=∏ i∈S,exp (z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [expZero]
  | @insert a s h ih => rw [sum_insert h,prod_insert h,expSum,ih]

theorem expRead {I : Type} [Fintype I] [DecidableEq I]
    (M : Finset (I×I)) (p : Equiv.Perm I) : exp (edgeBit M p)=read M p := by
  rw [edgeBit,expSums]
  apply prod_congr rfl
  intro i _
  split <;> decide

theorem expSign {I : Type} [Fintype I] [DecidableEq I] (p : Equiv.Perm I) :
    exp (signVal p)=(Equiv.Perm.sign p:Int) := by
  unfold signVal
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with e|e
  · rw [e]
    decide
  · rw [e]
    decide

theorem factorSign {t : Nat} (p : Fin t → Equiv.Perm (Fin 3)) :
    signVal (Equiv.prodCongrRight p)=∑ i,signVal (p i) := by
  apply expInjective
  rw [expSign,expSums]
  simp only [expSign,Equiv.Perm.sign_prodCongrRight]
  exact map_prod (Units.coeHom Int) _ _

end PEqualNP.Outside.L_pcx_587.Parity

namespace PEqualNP.Outside.L_pcx_587.Lower
open Finset PEqualNP.Outside.L_pcx_587.Rank PEqualNP.Outside.L_pcx_587.Quadratic PEqualNP.Outside.L_pcx_587.Local PEqualNP.Outside.L_pcx_587.Parity
abbrev I (t : Nat) := Fin t×Fin 3
abbrev Board (t : Nat) := Finset (I t × I t)
abbrev S := Equiv.Perm (Fin 3)
theorem zeros {t g : Nat} (U V : Fin g→Board t) (i : Fin t) :
    (∑ p : S, (fun a b => edgeBit (localMarks (if b then V a else U a) i) p : W g))=0 := by
  funext a b
  simp only [sum_apply,Pi.zero_apply]
  exact zeroLin _

theorem lower {t g : Nat} (G C : Board t) (flip : Bool) (U V : Fin g→Board t)
    (complete : ∀ (i : Fin t) (j k : Fin 3), ((i,j),(i,k))∈G)
    (fits : agrees G C flip g U V) : t≤g := by
  let L (i : Fin t) (p : S) := edgeBit (localMarks C i) p
  let v (i : Fin t) (p : S) : W g := fun a b =>
    edgeBit (localMarks (if b then V a else U a) i) p
  apply PEqualNP.Outside.L_pcx_587.Center.centered (Equiv.refl (Fin 3)) signVal L v
    (if flip then 1 else 0) evenCount oddSign (fun i=>zeroLin _) (zeros U V)
  intro p
  let σ := Equiv.prodCongrRight p
  have atG : ∀ i,(i,σ i)∈G := by
    rintro ⟨i,j⟩
    exact complete i j (p i j)
  have h := fits σ atG
  apply expInjective
  rw [←factorSign,expSign,expSum,expSum,expBool]
  have le : (∑ i,L i (p i))=edgeBit C σ := (factorRead C p).symm
  rw [le,expRead,Q,expSums]
  have ve (a : Fin g) (b : Bool) :
      (∑ i,v i (p i)) a b=edgeBit (if b then V a else U a) σ := by
    let eval : W g →+ F := { toFun := fun x => x a b, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hh := map_sum eval (fun i => v i (p i)) univ
    exact hh.trans (factorRead (if b then V a else U a) p).symm
  rw [h]
  apply congrArg (fun q => signBit flip*read C σ*q)
  apply prod_congr rfl
  intro a _
  rw [ve a false,ve a true]
  simp only [Bool.false_eq_true,ite_false,ite_true,expProduct,expRead]
end PEqualNP.Outside.L_pcx_587.Lower

namespace PEqualNP.Outside.L_pcx_587.Wire
open Finset PEqualNP.Outside.L_pcx_587.Local
abbrev I (t : Nat) := Fin t×Fin 3
abbrev Board (t : Nat) := Finset (I t × I t)
def G {t : Nat} (J : Finset (Fin t×Fin t)) : Board t :=
  univ.filter fun e => e.1.1=e.2.1 ∨ (e.1.2=0 ∧ e.2.2=0 ∧ (e.1.1,e.2.1)∈J)

theorem shape {t : Nat} {J : Finset (Fin t×Fin t)} (p : Equiv.Perm (I t)) (h : ∀ a,(a,p a)∈G J)
    (i : Fin t) (j : Fin 3) :
    (p (i,j)).1=i ∨ (j=0 ∧ (p (i,j)).2=0 ∧ (i,(p (i,j)).1)∈J) := by
  rcases (mem_filter.mp (h (i,j))).2 with k|k
  · exact Or.inl k.symm
  · exact Or.inr k

theorem closed {t : Nat} {J : Finset (Fin t×Fin t)} (p : Equiv.Perm (I t)) (h : ∀ a,(a,p a)∈G J)
    (i : Fin t) (fix : (p (i,0)).1=i) :
    ∀ j : Fin 3, ∃ a : Fin 3, p (i,a)=(i,j) := by
  have localRow (a : Fin 3) : (p (i,a)).1=i := by
    by_cases f : a=0
    · simpa [f] using fix
    · rcases shape p h i a with p|p
      · exact p
      · exact (f p.1).elim
  let f (a : Fin 3) := (p (i,a)).2
  have inj : Function.Injective f := by
    intro a b e
    exact congrArg Prod.snd (p.injective (Prod.ext ((localRow a).trans (localRow b).symm) e))
  intro j
  obtain ⟨a,e⟩ := Finite.surjective_of_injective inj j
  exact ⟨a,Prod.ext (localRow a) e⟩

theorem wireInjection {t : Nat} {J : Finset (Fin t×Fin t)}
    (p : Equiv.Perm (I t)) (h : ∀ a,(a,p a)∈G J) :
    Function.Injective (fun i : Fin t => (p (i,0)).1) := by
  intro i j eq
  by_contra ne
  have aa : (p (i,0)).1≠i := by
    intro e
    have eqj : (p (j,0)).1=i := eq.symm.trans e
    obtain ⟨a,ha⟩ := closed p h i e (p (j,0)).2
    have jj : p (j,0)=((i,(p (j,0)).2) : I t) := Prod.ext eqj rfl
    have cc := p.injective (ha.trans jj.symm)
    exact ne (congrArg (fun z : I t=>z.1) cc)
  have bb : (p (j,0)).1≠j := by
    intro e
    have eqi : (p (i,0)).1=j := eq.trans e
    obtain ⟨a,ha⟩ := closed p h j e (p (i,0)).2
    have ii : p (i,0)=((j,(p (i,0)).2) : I t) := Prod.ext eqi rfl
    have cc := p.injective (ii.trans ha.symm)
    exact ne (congrArg (fun z : I t=>z.1) cc)
  rcases shape p h i 0 with hi|hi
  · exact aa hi
  rcases shape p h j 0 with hj|hj
  · exact bb hj
  exact ne (congrArg Prod.fst (p.injective (Prod.ext eq (hi.2.1.trans hj.2.1.symm))))

noncomputable def π {t : Nat} {J : Finset (Fin t×Fin t)}
    (p : Equiv.Perm (I t)) (h : ∀ a,(a,p a)∈G J) : Equiv.Perm (Fin t) :=
  Equiv.ofBijective (fun i => (p (i,0)).1)
    ⟨wireInjection p h,Finite.surjective_of_injective (wireInjection p h)⟩

theorem πlegal {t : Nat} {J : Finset (Fin t×Fin t)} (diag : ∀ i,(i,i)∈J)
    (p : Equiv.Perm (I t)) (h : ∀ a,(a,p a)∈G J) :
    ∀ i,(i,π p h i)∈J := by
  intro i
  change (i,(p (i,0)).1)∈J
  rcases shape p h i 0 with e|e
  · simpa [e] using diag i
  · exact e.2.2

end PEqualNP.Outside.L_pcx_587.Wire

namespace PEqualNP.Outside.L_pcx_587.Decompose
open Finset PEqualNP.Outside.L_pcx_587.Wire
noncomputable section Noncomp
def wire {t : Nat} (q : Equiv.Perm (Fin t)) : Equiv.Perm (I t) :=
  Equiv.prodCongrLeft (fun b => if b=0 then q else Equiv.refl _)
theorem wireSign {t : Nat} (q : Equiv.Perm (Fin t)) : Equiv.Perm.sign (wire q)=Equiv.Perm.sign q := by
  rw [wire,Equiv.Perm.sign_prodCongrLeft]
  rw [prod_eq_single (0 : Fin 3)]
  · simp
  · intro b hb ne
    simp [ne]
  · simp

theorem outgoing {t : Nat} {J : Finset (Fin t×Fin t)}
    (p : Equiv.Perm (I t)) (h : ∀ a,(a,p a)∈G J) {i : Fin t}
    (move : π p h i≠i) : p (i,0)=(π p h i,0) := by
  rcases shape p h i 0 with e|e
  · exact (move e).elim
  · exact Prod.ext rfl e.2.1

theorem noOtherPort {t : Nat} {J : Finset (Fin t×Fin t)}
    (p : Equiv.Perm (I t)) (h : ∀ a,(a,p a)∈G J) {i : Fin t} {a : Fin 3}
    (move : π p h i≠i) (an : a≠0) : p (i,a)≠(i,0) := by
  let k := (π p h).symm i
  have e : π p h k=i := (π p h).apply_symm_apply i
  have ne : k≠i := fun ki => move (ki ▸ e)
  have mv : π p h k≠k := fun j => ne (j.symm.trans e)
  intro fa
  have kk := outgoing p h mv
  have hkk : p (k,0)=((i,0) : I t) := kk.trans (Prod.ext e rfl)
  have eq : p (i,a)=p (k,0) := fa.trans hkk.symm
  exact an (congrArg (fun x : I t=>x.2) (p.injective eq))

def localP {t : Nat} {J : Finset (Fin t×Fin t)}
    (p : Equiv.Perm (I t)) (h : ∀ a,(a,p a)∈G J) : Equiv.Perm (I t) := (wire (π p h)).symm * p

theorem localBlock {t : Nat} {J : Finset (Fin t×Fin t)}
    (p : Equiv.Perm (I t)) (h : ∀ a,(a,p a)∈G J) (i : Fin t) (a : Fin 3) :
    (localP p h (i,a)).1=i := by
  by_cases mv : π p h i=i
  · have belong : (p (i,a)).1=i := by
      by_cases ha : a=0
      · subst a
        exact mv
      · rcases shape p h i a with f|f
        · exact f
        · exact (ha f.1).elim
    have sym : (π p h).symm i=i := (Equiv.symm_apply_eq _).mpr mv.symm
    change ((wire (π p h)).symm (p (i,a))).1=i
    simp only [wire,Equiv.prodCongrLeft_symm]
    change ((if (p (i,a)).2=0 then π p h else Equiv.refl _).symm) (p (i,a)).1=i
    rw [belong]
    split <;> simp [sym]
  · by_cases z : a=0
    · subst a
      change ((wire (π p h)).symm (p (i,0))).1=i
      rw [outgoing p h mv]
      simp [wire]
    · have belong : (p (i,a)).1=i := by
        rcases shape p h i a with f|f
        · exact f
        · exact (z f.1).elim
      have other : (p (i,a)).2≠0 := fun h0 => noOtherPort p h mv z (Prod.ext belong h0)
      change ((wire (π p h)).symm (p (i,a))).1=i
      simp only [wire,Equiv.prodCongrLeft_symm]
      change ((if (p (i,a)).2=0 then π p h else Equiv.refl _).symm) (p (i,a)).1=i
      simpa [other] using belong

def fiber {t : Nat} {J : Finset (Fin t×Fin t)}
    (p : Equiv.Perm (I t)) (h : ∀ a,(a,p a)∈G J) (i : Fin t) : Equiv.Perm (Fin 3) := by
  let f (a : Fin 3) := (localP p h (i,a)).2
  have inj : Function.Injective f := by
    intro a b eq
    have w := (localP p h).injective (Prod.ext ((localBlock p h i a).trans (localBlock p h i b).symm) eq)
    exact congrArg (fun z : I t => z.2) w
  exact Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩

theorem factor {t : Nat} {J : Finset (Fin t×Fin t)}
    (p : Equiv.Perm (I t)) (h : ∀ a,(a,p a)∈G J) :
    p=wire (π p h)*Equiv.prodCongrRight (fiber p h) := by
  have eq : localP p h=Equiv.prodCongrRight (fiber p h) := by
    ext ⟨i,a⟩ : 1
    exact Prod.ext (localBlock p h i a) rfl
  rw [←eq,localP]
  change p=wire (π p h)*((wire (π p h))⁻¹*p)
  rw [mul_inv_cancel_left]

theorem fiberFixed {t : Nat} {J : Finset (Fin t×Fin t)}
    (p : Equiv.Perm (I t)) (h : ∀ a,(a,p a)∈G J) (i : Fin t)
    (m : π p h i≠i) : fiber p h i 0=0 := by
  change ((wire (π p h)).symm (p (i,0))).2=0
  rw [outgoing p h m]
  simp [wire]

end Noncomp
end PEqualNP.Outside.L_pcx_587.Decompose

namespace PEqualNP.Outside.L_pcx_587.Lifts
open Finset PEqualNP.Outside.L_pcx_587.Local PEqualNP.Outside.L_pcx_587.Wire PEqualNP.Outside.L_pcx_587.Decompose

def port {t : Nat} (C : Finset (Fin t×Fin t)) : Board t :=
  univ.filter fun ab => ab.1.2=0 ∧ (ab.1.1,ab.2.1)∈C
def lane {t : Nat} (K : Fin 3×Fin 3→Prop) [DecidablePred K] : Board t :=
  univ.filter fun ab => K (ab.1.2,ab.2.2)
def single {t : Nat} (j : Fin t) (M : Finset (Fin 3×Fin 3)) : Board t :=
  univ.filter fun ab => ab.1.1=j ∧ (ab.1.2,ab.2.2)∈M
def xor {α : Type} [DecidableEq α] (C D : Finset α) := (C\D)∪(D\C)

theorem xorRead {α : Type} [Fintype α] [DecidableEq α]
    (C D : Finset (α×α)) (p : Equiv.Perm α) :
    PEqualNP.Outside.L_pcx_587.Local.read (xor C D) p = PEqualNP.Outside.L_pcx_587.Local.read C p*PEqualNP.Outside.L_pcx_587.Local.read D p := by
  rw [PEqualNP.Outside.L_pcx_587.Local.read,PEqualNP.Outside.L_pcx_587.Local.read,PEqualNP.Outside.L_pcx_587.Local.read,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases C1 : (i,p i)∈C <;> by_cases D1 : (i,p i)∈D <;>
    simp [xor,C1,D1] <;> norm_num

theorem portRead {t : Nat} {J : Finset (Fin t×Fin t)}
    (C : Finset (Fin t×Fin t)) (p : Equiv.Perm (I t)) (h : ∀ a,(a,p a)∈G J) :
    PEqualNP.Outside.L_pcx_587.Local.read (port C) p=PEqualNP.Outside.L_pcx_587.Local.read C (π p h) := by
  rw [PEqualNP.Outside.L_pcx_587.Local.read,Fintype.prod_prod_type,PEqualNP.Outside.L_pcx_587.Local.read]
  apply prod_congr rfl
  intro i _
  rw [prod_eq_single (0 : Fin 3)]
  · simp only [port,mem_filter,mem_univ,true_and]
    rfl
  · intro j _ ne
    simp [port,ne]
  · simp

theorem laneEq {t : Nat} {J : Finset (Fin t×Fin t)}
    (p : Equiv.Perm (I t)) (h : ∀ a,(a,p a)∈G J) (i : Fin t) (a : Fin 3) :
    (p (i,a)).2=fiber p h i a := by rfl

theorem laneRead {t : Nat} {J : Finset (Fin t×Fin t)}
    (C : Finset (Fin 3×Fin 3)) (p : Equiv.Perm (I t)) (h : ∀ a,(a,p a)∈G J) :
    PEqualNP.Outside.L_pcx_587.Local.read (lane (t:=t) (·∈C)) p=∏ i,PEqualNP.Outside.L_pcx_587.Local.read C (fiber p h i) := by
  rw [PEqualNP.Outside.L_pcx_587.Local.read,Fintype.prod_prod_type]
  apply prod_congr rfl
  intro i _
  simp [PEqualNP.Outside.L_pcx_587.Local.read,lane,laneEq p h]

theorem singleRead {t : Nat} {J : Finset (Fin t×Fin t)}
    (j : Fin t) (C : Finset (Fin 3×Fin 3)) (p : Equiv.Perm (I t)) (h : ∀ a,(a,p a)∈G J) :
    PEqualNP.Outside.L_pcx_587.Local.read (single j C) p=PEqualNP.Outside.L_pcx_587.Local.read C (fiber p h j) := by
  rw [PEqualNP.Outside.L_pcx_587.Local.read,Fintype.prod_prod_type,prod_eq_single j]
  · simp [PEqualNP.Outside.L_pcx_587.Local.read,single,laneEq p h]
  · intro i _ ne
    simp [single,ne]
  · simp

theorem mixes (u v x y : Int) (h : (u=1∧v=1)∨(x=1∧y=1)) :
    term (u*x) (v*y)=term u v*term x y := by
  rcases h with ⟨hu,hv⟩|⟨hx,hy⟩
  · simp [term,hu,hv]
  · simp [term,hx,hy]
end PEqualNP.Outside.L_pcx_587.Lifts

namespace PEqualNP.Outside.L_pcx_587.Upper
open Finset PEqualNP.Outside.L_pcx_587.Local PEqualNP.Outside.L_pcx_587.Wire PEqualNP.Outside.L_pcx_587.Decompose PEqualNP.Outside.L_pcx_587.Lifts

theorem upper {t : Nat} (J C : Finset (Fin t×Fin t)) (flip : Bool)
    (U V : Fin t→Finset (Fin t×Fin t))
    (diag : ∀ i,(i,i)∈J) (ok : agrees J C flip t U V)
    (safe : ∀ p : Equiv.Perm (Fin t), (∀ i,(i,p i)∈J) → ∀ i,
      p i=i → PEqualNP.Outside.L_pcx_587.Local.read (U i) p=1 ∧ PEqualNP.Outside.L_pcx_587.Local.read (V i) p=1) :
    ∃ C' : Board t, ∃ U' V' : Fin t→Board t, agrees (G J) C' flip t U' V' := by
  refine ⟨xor (port C) (lane (·∈correction)),
    fun i=>xor (port (U i)) (single i west),
    fun i=>xor (port (V i)) (single i east),?_⟩
  intro p h
  let q := π p h
  let f := fiber p h
  have permissions := πlegal diag p h
  have signs : (Equiv.Perm.sign p:Int)=
      (Equiv.Perm.sign q:Int)*∏ i,(Equiv.Perm.sign (f i):Int) := by
    have a := congrArg (fun x : Equiv.Perm (I t) => (Equiv.Perm.sign x:Int)) (factor p h)
    rw [map_mul,Units.val_mul,wireSign,Equiv.Perm.sign_prodCongrRight] at a
    exact a.trans (congrArg (fun z : Int => (Equiv.Perm.sign q:Int)*z) (map_prod (Units.coeHom Int) _ _))
  have b := ok q permissions
  have lprod : (∏ i,(Equiv.Perm.sign (f i):Int))=
      (∏ i,PEqualNP.Outside.L_pcx_587.Local.read correction (f i))*(∏ i,term (PEqualNP.Outside.L_pcx_587.Local.read west (f i)) (PEqualNP.Outside.L_pcx_587.Local.read east (f i))) := by
    simp only [localIdentity,prod_mul_distrib]
  rw [xorRead,portRead C p h,laneRead correction p h]
  have per (i : Fin t) :
      term (PEqualNP.Outside.L_pcx_587.Local.read (xor (port (U i)) (single i west)) p)
           (PEqualNP.Outside.L_pcx_587.Local.read (xor (port (V i)) (single i east)) p)
      = term (PEqualNP.Outside.L_pcx_587.Local.read (U i) q) (PEqualNP.Outside.L_pcx_587.Local.read (V i) q) *
        term (PEqualNP.Outside.L_pcx_587.Local.read west (f i)) (PEqualNP.Outside.L_pcx_587.Local.read east (f i)) := by
    rw [xorRead,xorRead,portRead _ p h,portRead _ p h,singleRead _ _ p h,singleRead _ _ p h]
    apply mixes
    by_cases fx : q i=i
    · exact Or.inl (safe q permissions i fx)
    · exact Or.inr (boundary (f i) (fiberFixed p h i fx))
  simp only [per,prod_mul_distrib]
  rw [signs,b,lprod]
  ring
end PEqualNP.Outside.L_pcx_587.Upper

namespace PEqualNP.Outside.L_pcx_587.Pad
open Finset PEqualNP.Outside.L_pcx_587.Local PEqualNP.Outside.L_pcx_587.Wire

theorem pad {t g : Nat} (G0 C : Board t) (flip : Bool) (U V : Fin t→Board t)
    (tg : t≤g) (ok : agrees G0 C flip t U V) :
    ∃ U' V' : Fin g→Board t, agrees G0 C flip g U' V' := by
  let up (A : Fin t→Board t) (i : Fin g) : Board t := if h:i.val<t then A ⟨i.val,h⟩ else ∅
  let f : Fin t→Fin g := Fin.castLE tg
  have fi : Function.Injective f := fun _ _ e => Fin.ext (congrArg (fun x : Fin g => x.val) e)
  refine ⟨up U,up V,?_⟩
  intro p hp
  have H := ok p hp
  rw [H]
  congr 1
  let T (i : Fin g) := term (PEqualNP.Outside.L_pcx_587.Local.read (up U i) p) (PEqualNP.Outside.L_pcx_587.Local.read (up V i) p)
  change (∏ i : Fin t,term (PEqualNP.Outside.L_pcx_587.Local.read (U i) p) (PEqualNP.Outside.L_pcx_587.Local.read (V i) p))=∏ a,T a
  rw [← Finset.prod_subset (Finset.subset_univ (univ.image f)) (f:=T)]
  · rw [Finset.prod_image]
    · apply prod_congr rfl
      intro i _
      have z : (f i).val<t := i.isLt
      simp [T,up,f]
    · exact fun a _ b _ h => fi h
  · intro i _ ni
    have h : ¬ i.val<t := by
      intro h
      exact ni (mem_image.mpr ⟨⟨i.val,h⟩,mem_univ _,Fin.ext rfl⟩)
    simp [T,up,h,PEqualNP.Outside.L_pcx_587.Local.read,term]
end PEqualNP.Outside.L_pcx_587.Pad
theorem PEqualNP.Outside.L_pcx_587 :
letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
let read := fun {I : Type} [Fintype I] [DecidableEq I]
  (M : Finset (I × I)) (π : Equiv.Perm I) =>
    ∏ i, if (i,π i) ∈ M then (-1 : ℤ) else 1
let agrees := fun {I : Type} [Fintype I] [DecidableEq I]
  (H C : Finset (I × I)) (flip : Bool) (k : ℕ) (U V : Fin k → Finset (I × I)) =>
  ∀ π : Equiv.Perm I, (∀ i, (i,π i) ∈ H) →
    (Equiv.Perm.sign π : ℤ) = (if flip then -1 else 1) * read C π *
      ∏ a, if read (U a) π = -1 ∧ read (V a) π = -1 then -1 else 1
∀ (t : ℕ) (J C : Finset (Fin t × Fin t)) (flip : Bool)
  (U V : Fin t → Finset (Fin t × Fin t)),
  (∀ i, (i,i) ∈ J) → agrees J C flip t U V →
  (∀ π : Equiv.Perm (Fin t), (∀ i, (i,π i) ∈ J) → ∀ i,
    π i = i → read (U i) π = 1 ∧ read (V i) π = 1) →
  let I := Fin t × Fin 3
  let G := Finset.univ.filter (fun e : I × I =>
    e.1.1 = e.2.1 ∨ (e.1.2 = 0 ∧ e.2.2 = 0 ∧ (e.1.1,e.2.1) ∈ J))
  ∀ g : ℕ, (∃ (C' : Finset (I × I)) (flip' : Bool)
    (U' V' : Fin g → Finset (I × I)), agrees G C' flip' g U' V') ↔ t ≤ g := by
  classical
  dsimp only
  intro t J C flip U V diag ok safe g
  constructor
  · rintro ⟨A,b,X,Y,h⟩
    exact PEqualNP.Outside.L_pcx_587.Lower.lower (PEqualNP.Outside.L_pcx_587.Wire.G J) A b X Y
      (fun i j k => Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩) (by
        unfold PEqualNP.Outside.L_pcx_587.Local.agrees PEqualNP.Outside.L_pcx_587.Local.signBit PEqualNP.Outside.L_pcx_587.Local.read PEqualNP.Outside.L_pcx_587.Local.term PEqualNP.Outside.L_pcx_587.Wire.G
        convert h)
  · intro tg
    have ok' : PEqualNP.Outside.L_pcx_587.Local.agrees J C flip t U V := by
      unfold PEqualNP.Outside.L_pcx_587.Local.agrees PEqualNP.Outside.L_pcx_587.Local.signBit PEqualNP.Outside.L_pcx_587.Local.read PEqualNP.Outside.L_pcx_587.Local.term
      convert ok
    have safe' : ∀ p : Equiv.Perm (Fin t), (∀ i,(i,p i)∈J) → ∀ i,
        p i=i → PEqualNP.Outside.L_pcx_587.Local.read (U i) p=1 ∧ PEqualNP.Outside.L_pcx_587.Local.read (V i) p=1 := by
      unfold PEqualNP.Outside.L_pcx_587.Local.read
      convert safe
    obtain ⟨A,X,Y,h⟩ := PEqualNP.Outside.L_pcx_587.Upper.upper J C flip U V diag ok' safe' 
    obtain ⟨X',Y',xy⟩ := PEqualNP.Outside.L_pcx_587.Pad.pad (PEqualNP.Outside.L_pcx_587.Wire.G J) A flip X Y tg h
    refine ⟨A,flip,X',Y',?_⟩
    unfold PEqualNP.Outside.L_pcx_587.Local.agrees PEqualNP.Outside.L_pcx_587.Local.signBit PEqualNP.Outside.L_pcx_587.Local.read PEqualNP.Outside.L_pcx_587.Local.term PEqualNP.Outside.L_pcx_587.Wire.G at xy
    convert xy
