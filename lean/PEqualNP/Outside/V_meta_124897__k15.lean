import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenGoat PEqualNP/Outside/V_meta_125166__k14.lean (PR 141645),
PEqualNP/Outside/V_meta_125361__k14.lean (PR 142044, Junko Tambo),
PEqualNP/Outside/V_meta_124847__k14.lean (PR 142075, Uwe Schwarz),
and PEqualNP/Outside/V_meta_124827__k15.lean (PR 158057, Apache-2.0),
using the ONE-NOT-POR-SWAR-COVER OPT3 exact notBudget<=1 checker.
-/
namespace PEqualNP.Outside.V_meta_124897__k15_aux
open Bool renaming rec → a0a
open Nat renaming succ → a0b
open Or renaming inr → a0c
open Or renaming inl → a0d
open Nat renaming beq_eq → a0e
open Nat renaming sub → a0f
open Finset renaming mem_insert → a0g
open Nat renaming ble_eq → a0h
open List renaming mem_map → a0i
open List renaming mem_toFinset → a0j
open Finset renaming mem_filter → a0k
open List renaming mem_cons → a0l
open Finset renaming mem_singleton → a0m
open Finset renaming card_insert_of_notMem → a0n
open Nat renaming or_comm → a0o
open Nat renaming testBit_xor → a0p
open List renaming any_nil → a0q
open List renaming length_cons → a0r
open List renaming append_assoc → a0s
open List renaming reverse_cons → a0t
open List renaming nodup_cons → a0u
open Finset renaming mem_union_right → a0v
open List renaming any_eq_true → a0w
open Finset renaming mem_union_left → a0x
open Nat renaming and_comm → a0y
open List renaming rec → a0z
open List renaming toFinset_card_of_nodup → a00
open List renaming getElem_mem → a01
open List renaming length_map → a02
open Nat renaming and_assoc → a03
open List renaming map_cons → a04
open List renaming getD_eq_getElem?_getD → a05
open Bool renaming not_eq_true' → a06
open Nat renaming and_self → a07
open List renaming all_eq_true → a08
open Nat renaming pow_succ → a09
open Nat renaming mul_comm → a1a
open Nat renaming or_assoc → a1b
open List renaming contains_iff_mem → a1c
open Finset renaming card_singleton → a1d
open List renaming mem_append → a1e
open List renaming mem_filter → a1f
open List renaming getElem?_eq_getElem → a1g
open Finset renaming insert_subset_insert → a1h
open Nat renaming le_of_not_lt → a1i
open List renaming range → a1j
open Finset renaming card_union_le → a1k
open Finset renaming mem_insert_self → a1l
open Nat renaming div_lt_of_lt_mul → a1m
open Bool renaming eq_false_iff → a1n
open Finset renaming card_insert_le → a1o
open Finset renaming mem_insert_of_mem → a1p
open Finset renaming disjoint_left → a1q
open Nat renaming or_zero → a1r
open Bool renaming or_false → a1s
open List renaming sum_cons → a1t
open Bool renaming and_false → a1u
open Nat renaming zero_lt_succ → a1v
open Finset renaming mem_erase → a1w
open List renaming mem_cons_of_mem → a1x
open Nat renaming le_one_iff_eq_zero_or_eq_one → a1y
open Nat renaming mul → a1z
open List renaming any_map → a10
open Function renaming comp_def → a11
open Finset renaming mem_union → a12
open Nat renaming lt_of_succ_lt_succ → a13
open Nat renaming pow → a14
open Nat renaming zero_testBit → a15
open Finset.Subset renaming refl → a16
open List renaming toFinset_cons → a17
open Finset renaming subset_union_right → a18
open Finset renaming mem_singleton_self → a19
open Finset renaming insert_eq_of_mem → a2a
open Nat renaming succ_lt_succ → a2b
open List renaming mem_flatMap → a2c
open List renaming cons_append → a2d
open List renaming any_eq_false → a2e
open Bool renaming and_self → a2f
open Finset renaming singleton_subset_iff → a2g
open List renaming eq_nil_of_length_eq_zero → a2h
open List renaming nil_append → a2i
open Bool renaming toNat_true → a2j
open List renaming all_append → a2k
open Nat renaming testBit_mod_two_pow → a2l
open Nat renaming testBit_div_two_pow → a2m
open List renaming getD_cons_zero → a2n
open List renaming getD_cons_succ → a2o
open Finset renaming filter_insert → a2p
open Nat renaming xor_assoc → a2q
open Bool renaming and_assoc → a2r
open Bool renaming and_left_comm → a2s
open Finset renaming empty_subset → a2t
open Finset renaming disjoint_empty_right → a2u
open Bool renaming or_true → a2v
open Finset renaming mem_image_of_mem → a2w
open List renaming Sublist → a2x
open Nat renaming le_succ_of_le → a2y
open Finset renaming insert_erase → a2z
open Finset renaming union_subset_union_right → a20
open Finset renaming insert_comm → a21
open List renaming length_append → a22
open List renaming append_of_mem → a23
open Nat renaming testBit_shiftRight → a24
open Finset renaming pair_comm → a25
open Finset renaming notMem_empty → a26
open List renaming getElem?_map → a27
open Finset renaming disjoint_right → a28
open Finset renaming card_eq_zero → a29
open Finset renaming singleton_injective → a3a
open Finset renaming card_pair → a3b
open List renaming reverse_nil → a3c
open List renaming perm_middle → a3d
open List renaming getElem?_eq_none → a3e
open List renaming mem_sublists → a3f
open Bool renaming noConfusion → a3g
open List renaming mem_append_right → a3h
open Nat (land lor xor beq ble shiftRight)
lemma ac:(false=true)=False:=Bool.false_eq_true
lemma ad(a b:Bool):((a||b)=true)=(a=true∨b=true):=Bool.or_eq_true a b
lemma ae{a b:Bool}:((a&&b)=true)↔(a=true∧b=true):=Bool.and_eq_true_iff
lemma af(a b:Bool):((a&&b)=true)=(a=true∧b=true):=Bool.and_eq_true a b
lemma ag:(!true)=false:=rfl
lemma ah:(!false)=true:=rfl
lemma ai(b:Bool):(true&&b)=b:=Bool.true_and b
lemma aj(b:Bool):(false&&b)=false:=Bool.false_and b
lemma ak(b:Bool):(true||b)=true:=Bool.true_or b
lemma al(b:Bool):(false||b)=b:=Bool.false_or b
lemma an(b:Bool):(b&&true)=b:=Bool.and_true b
lemma ao{α:Type*}{l1 l2:List α}{p:α→Bool}:(l1++l2).any p=(l1.any p||l2.any p):=List.any_append
lemma ap(x y i:ℕ):(x&&&y).testBit i=(x.testBit i&&y.testBit i):=Nat.testBit_and x y i
lemma aq(x y i:ℕ):(x|||y).testBit i=(x.testBit i||y.testBit i):=Nat.testBit_or x y i
lemma ar{x y:ℕ}(h:∀i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma au(n i:ℕ):(2^n-1).testBit i=decide (i<n):=Nat.testBit_two_pow_sub_one n i
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def j2:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>j2 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,j2 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,j2 k (nu - 1) (insert z av))
def k9:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>k9 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,k9 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,k9 u (un - 1) (insert z av0) av)
def Eo (isU:Bool) (A:Finset α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def o9 (isU:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A e:Finset α,Eo bop uop isU A z/\z ∉ s/\s=A ∪ e/\s'=insert z e
def i1:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (o9 bop uop false s z s'/\i1 nu zs s') \/
   (0 < nu/\o9 bop uop true s z s'/\i1 (nu - 1) zs s')
variable {bop uop goal}
theorem A8 {k nu1 nu2:ℕ} {av:Finset α} (h:j2 bop uop goal k nu1 av) (e:nu1 <= nu2) :
  j2 bop uop goal k nu2 av:=by
 induction k generalizing nu1 nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact a0d (ih skip e)
  . exact a0c (a0d ⟨a,ha,b,hb,f,z,hz,ih tail e⟩)
  . exact a0c (a0c ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem M4 {k n nu1 nu2:ℕ} {av:Finset α} (h:j2 bop uop goal k nu1 av)
  (f:k <= n) (e:nu1 <= nu2):j2 bop uop goal n nu2 av:=by
 have h1:j2 bop uop goal k nu2 av:=A8 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact a0d ih
theorem C9 {k nu:ℕ} {av1 av2:Finset α} (h:j2 bop uop goal k nu av1) (e:av1 ⊆ av2) :
  j2 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact e h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact a0d (ih skip e)
  . exact a0c (a0d ⟨a,e ha,b,e hb,i,z,hz,ih tail (a1h z e)⟩)
  . exact a0c (a0c ⟨f,a,e ha,z,hz,ih tail (a1h z e)⟩)
theorem T7 {u un:ℕ} {av0 av1 av2:Finset α}
  (h:k9 bop uop u un av0 av1) (e:av2 ⊆ av1):k9 bop uop u un av0 av2:=by
 induction u generalizing un av0 with
 | zero=>exact e.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact a0d (ih skip)
  . exact a0c (a0d ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact a0c (a0c ⟨f,a,ha,z,hz,ih tail⟩)
theorem Dm {u un m mn:ℕ} {av0 av:Finset α}
  (hr:k9 bop uop u un av0 av) (hb:j2 bop uop goal m mn av) :
  j2 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using A8 (C9 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add];rcases hr with skip | ⟨a,ha,b,hb',f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact a0d (ih skip)
  . exact a0c (a0d ⟨a,ha,b,hb',f,z,hz,ih tail⟩)
  . have e:un - 1+mn=un+mn - 1:=by omega
    exact a0c (a0c ⟨by omega,a,ha,z,hz,e ▸ ih tail⟩)
theorem Cy {u un:ℕ} {av0 av:Finset α} (h:k9 bop uop u un av0 av) :
 k9 bop uop (u+1) un av0 av:=a0d h
theorem Da {u un:ℕ} {av0 av:Finset α} (h:k9 bop uop u un av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (i:a≠b) (hz:z ∈ bop a b) :
  k9 bop uop (u+1) un av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact a0c (a0d ⟨a,h ha,b,h hb,i,z,hz,a1h z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨e,x,hx,w,hw,tail⟩
  . exact a0d (ih skip)
  . exact a0c (a0d ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . exact a0c (a0c ⟨e,x,hx,w,hw,ih tail⟩)
theorem Db {u un:ℕ} {av0 av:Finset α} (h:k9 bop uop u un av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  k9 bop uop (u+1) (un+1) av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact a0c (a0c ⟨a1v un,a,h ha,z,hz,a1h z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,e,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact a0d (ih skip)
  . exact a0c (a0d ⟨x,hx,y,hy,e,w,hw,ih tail⟩)
  . have f:(un - 1)+1=un:=by omega
    exact a0c (a0c ⟨a1v un,x,hx,w,hw,by simpa [f] using ih tail⟩)
theorem Cw {u un:ℕ} {av0 s s':Finset α} {z:α} {isU:Bool}
  (hr:k9 bop uop u un av0 s) (hs:o9 bop uop isU s z s') :
  k9 bop uop (u+1) (un+isU.toNat) av0 s':=by
 rcases hs with ⟨A,h,i,_,e,rfl⟩;have f:h ⊆ s:=e ▸ a18
 cases isU with
 | false =>
  rcases i with ⟨a,b,j,rfl,hz⟩;have ha:a ∈ s:=e ▸ a0x _ (by simp);have hb:b ∈ s:=e ▸ a0x _ (by simp);simpa using T7 (Da hr ha hb j hz) (a1h z f)
 | true =>
  rcases i with ⟨a,rfl,hz⟩;have ha:a ∈ s:=e ▸ a0x _ (by simp);simpa using T7 (Db hr ha hz) (a1h z f)
theorem Cx {nu1 nu2:ℕ} {zs:List α} {s:Finset α}
  (h:i1 bop uop goal nu1 zs s) (i:nu1 <= nu2) :
  i1 bop uop goal nu2 zs s:=by
 induction zs generalizing nu1 nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',a0d ⟨f,ih e i⟩⟩
  . exact ⟨s',a0c ⟨by omega,f,ih e (by omega)⟩⟩
theorem Dj {k nu:ℕ} {av:Finset α} (h:j2 bop uop goal k nu av) :
  ∃ zs:List α,zs.length <= k/\∃ s ⊆ av,i1 bop uop goal nu zs s:=by
 induction k generalizing nu av with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},a2g.mpr h,rfl⟩
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,o,z,hz,tail⟩ | ⟨n,a,ha,z,hz,tail⟩
  . obtain ⟨zs,f,s,hs,l⟩:=ih skip;exact ⟨zs,a2y f,s,hs,l⟩
  . obtain ⟨zs,f,t,ht,l⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,a2y f,t,sub,l⟩
    . have j:z ∈ t:=by
       by_contra hn;apply sub;intro u hu
       rcases a0g.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have i:z ∉ av:=fun hh=>sub ((a2a hh) ▸ ht);let e:=t.erase z
      have m:e ⊆ av:=by
       intro u hu;have hu':=a1w.mp hu;exact (a0g.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:=({a,b}:Finset α) ∪ e;have hs:s ⊆ av:=Finset.union_subset (Finset.insert_subset ha (a2g.mpr hb)) m
      refine ⟨z::zs,Nat.succ_le_succ f,s,hs,insert z e,
       a0d ⟨⟨{a,b},e,⟨a,b,o,rfl,hz⟩,fun hm=>i (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa [e,a2z j] using l
  . obtain ⟨zs,f,t,ht,l⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,a2y f,t,sub,Cx l (by omega)⟩
    . have j:z ∈ t:=by
       by_contra hn;apply sub;intro u hu
       rcases a0g.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have i:z ∉ av:=fun hh=>sub ((a2a hh) ▸ ht);let e:=t.erase z
      have m:e ⊆ av:=by
       intro u hu;have hu':=a1w.mp hu;exact (a0g.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:={a} ∪ e;have hs:s ⊆ av:=Finset.union_subset (a2g.mpr ha) m
      refine ⟨z::zs,Nat.succ_le_succ f,s,hs,insert z e,
       a0c ⟨n,⟨{a},e,⟨a,rfl,hz⟩,fun hm=>i (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa [e,a2z j] using l
theorem Cr {nu:ℕ} {zs:List α} {s:Finset α} (h:i1 bop uop goal nu zs s) :
  j2 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact a19 goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,f,k,_,e,rfl⟩,j⟩ | ⟨l,⟨A,f,k,_,e,rfl⟩,j⟩⟩
  . have hb:=ih j;have i:insert z f ⊆ insert z s:=a1h z (e ▸ a18);rcases k with ⟨a,b,m,rfl,hz⟩
    exact a0c (a0d ⟨a,e ▸ a0x _ (by simp),
     b,e ▸ a0x _ (by simp),m,z,hz,C9 hb i⟩)
  . have hb:=ih j;have i:insert z f ⊆ insert z s:=a1h z (e ▸ a18);rcases k with ⟨a,rfl,hz⟩;exact a0c (a0c ⟨l,a,e ▸ a0x _ (by simp),z,hz,C9 hb i⟩)
theorem m4 {nu:ℕ} {zs:List α} {s:Finset α} (h:i1 bop uop goal nu zs s) :
  s.card <= zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp [h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,_,rfl,_⟩,f,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,e,⟨a,rfl,_⟩,f,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (a0v _ hm);have ht:=ih j;rw [a0n i] at ht;have hu:=a1k ({a,b}:Finset α) e;have h1:=a1o a {b};simp only [a1d] at h1;simp only [a0r];omega
  . have i:z ∉ e:=fun hm=>f (a0v _ hm);have ht:=ih j;rw [a0n i] at ht;have hu:=a1k ({a}:Finset α) e;simp only [a1d,a0r] at hu ⊢;omega
theorem Sd (D:α->Prop) (hd:D goal)
  (j:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (i:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:i1 bop uop goal nu zs s):∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,f,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,e⟩ |
            ⟨_,⟨A,f,⟨a,rfl,hz⟩,_,rfl,rfl⟩,e⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih e;rcases a0g.mp hw with rfl | hw
    . rcases j a b w hz hD with ha | hb
      . exact ⟨a,a0x _ (by simp),ha⟩
      . exact ⟨b,a0x _ (by simp),hb⟩
    . exact ⟨w,a0v _ hw,hD⟩
  . obtain ⟨w,hw,hD⟩:=ih e;rcases a0g.mp hw with rfl | hw
    . exact ⟨a,a0x _ (by simp),i a w hz hD⟩
    . exact ⟨w,a0v _ hw,hD⟩
theorem Se (D:α->Prop) (hd:D goal)
  (f:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:i1 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,i⟩ | ⟨e,_,_⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih i;rcases a0g.mp hw with rfl | hw
    . rcases f a b w hz hD with ha | hb
      . exact ⟨a,a0x _ (by simp),ha⟩
      . exact ⟨b,a0x _ (by simp),hb⟩
    . exact ⟨w,a0v _ hw,hD⟩
  . exact absurd e (Nat.not_lt_zero 0)
theorem U3 (D:α->Prop) (hd:D goal)
  (k:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:i1 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,_,rfl,hz⟩,f,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,e,⟨a,rfl,_⟩,f,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (a0v _ hm);have ht:=m4 j;rw [a0n i] at ht;have hu:=a1k ({a,b}:Finset α) e;have h1:=a1o a {b};simp only [a1d] at h1
    have hcard':(insert z e).card=zs.length+1:=by
     rw [a0n i];simp only [a0r] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih j hcard';rcases a0g.mp hw with rfl | hw
    . rcases k a b w hz hD with ha | hb
      . exact ⟨a,a0x _ (by simp),ha⟩
      . exact ⟨b,a0x _ (by simp),hb⟩
    . exact ⟨w,a0v _ hw,hD⟩
  . have i:z ∉ e:=fun hm=>f (a0v _ hm);have ht:=m4 j;rw [a0n i] at ht;have hu:=a1k ({a}:Finset α) e;simp only [a1d,a0r] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def G0 (isU:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A e:Finset ℕ,Eo bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ e/\s'=insert z e
def l6:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (G0 bop uop false ls s z s'/\l6 nu z zs s') \/
   (0 < nu/\G0 bop uop true ls s z s'/\l6 (nu - 1) z zs s')
variable {bop uop goal}
theorem m3 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:l6 bop uop goal nu ls zs s) :
  i1 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,hz,hs,hs'⟩,f⟩ | ⟨j,⟨A,e,i,_,hz,hs,hs'⟩,f⟩⟩
  . exact ⟨s',a0d ⟨⟨A,e,i,hz,hs,hs'⟩,ih f⟩⟩
  . exact ⟨s',a0c ⟨j,⟨A,e,i,hz,hs,hs'⟩,ih f⟩⟩
theorem Sk {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:l6 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  l6 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,k,l,f,hs,rfl⟩,j⟩ | ⟨_,⟨A,e,k,_,f,hs,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (hs ▸ a0v _ hm);have ht:=m4 (m3 j);rw [a0n i] at ht;rcases k with ⟨a,b,m,rfl,hz⟩;have hu:=a1k ({a,b}:Finset ℕ) e;have h1:=a1o a {b};simp only [a1d] at h1
    have hcard':(insert z e).card=zs.length+1:=by
     rw [a0n i];rw [hs] at hc;simp only [a0r] at hc;omega
    exact ⟨insert z e,a0d ⟨⟨{a,b},e,⟨a,b,m,rfl,hz⟩,l,f,hs,rfl⟩,ih j hcard'⟩⟩
  . have i:z ∉ e:=fun hm=>f (hs ▸ a0v _ hm);have ht:=m4 (m3 j);rw [a0n i] at ht;rcases k with ⟨a,rfl,_⟩;have hu:=a1k ({a}:Finset ℕ) e;rw [hs] at hc;simp only [a1d,a0r] at hu hc;omega
lemma Tj {isU1 isU2:Bool} {s0 s1 g2:Finset ℕ} {z1 z2:ℕ}
  (h1:o9 bop uop isU1 s0 z1 s1) (h2:o9 bop uop isU2 s1 z2 g2)
  (v:¬ G0 bop uop isU2 z1 s1 z2 g2) :
  (∃ s' ⊆ s0,o9 bop uop isU1 s' z1 g2) \/
  (z2 < z1/\∃ sm,o9 bop uop isU2 s0 z2 sm/\o9 bop uop isU1 sm z1 g2):=by
 rcases h1 with ⟨A1,r1,t,k,hs0,hs1⟩;rcases h2 with ⟨A2,r2,s,j,hs1',u⟩;have z:z1≠z2:=fun he=>j (hs1 ▸ he ▸ a1l _ _)
 have o:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  v ⟨A2,r2,s,hc,j,hs1',u⟩
 have i:z1 ∉ A2:=fun hm=>o (a0c (a0d hm))
 have z0:z2 < z1:=by
  have hle:z2 <= z1:=a1i (fun h=>o (a0c (a0c h)));omega
 have q:z1 ∈ r2:=by
  have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ a1l _ _;exact (a12.mp hm).resolve_left i
 let Q:=r2.erase z1;have r:z1 ∉ Q:=Finset.notMem_erase z1 r2;have f:r2=insert z1 Q:=(a2z q).symm;have n:z1 ∉ r1:=fun hm=>k (hs0 ▸ a0v _ hm)
 have e:r1=A2 ∪ Q:=by
  ext x
  have y:x ∈ insert z1 r1<->x ∈ insert z1 (A2 ∪ Q):=by
   have:insert z1 r1=A2 ∪ insert z1 Q:=by rw [<- hs1,hs1',<- f]
   rw [this,Finset.union_insert]
  by_cases hx:x=z1
  . subst hx;simp [n,i,r]
  . simpa [a0g,hx] using y
 by_cases m:z2 ∈ s0
 . left;have l:z2 ∉ r1:=fun hm=>j (hs1 ▸ a1p hm);have p:z2 ∈ A1:=(a12.mp (hs0 ▸ m)).resolve_right l;refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,t,?_,?_,?_⟩
   . rw [hs0,e];exact a20 a18
   . intro hm;exact k (hs0 ▸ (a20 (e ▸ a18)) hm)
   . ext x;simp only [a12,a0g];constructor
     . rintro (h | h)
       . exact a0d h
       . exact a0c (a0c h)
     . rintro (h | rfl | h)
       . exact a0d h
       . exact a0d p
       . exact a0c h
   . rw [u,f,a21]
 . right
   refine ⟨z0,insert z2 (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,s,m,?_,rfl⟩,
    ⟨A1,insert z2 Q,t,?_,?_,?_⟩⟩
   . rw [hs0,e];ext x;simp only [a12];tauto
   . intro hm;rcases a0g.mp hm with he | hm'
     . exact z he
     . exact k (hs0 ▸ (a20 (e ▸ a18)) hm')
   . rw [Finset.union_insert]
   . rw [u,f,a21]
def D5:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\D5 xs ys)
 | _,_=>False
lemma Sj (pfx:List ℕ) {xs ys:List ℕ} (h:D5 xs ys) :
  D5 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact a0c ⟨rfl,ih⟩
lemma Tv:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ D5 ys xs:=by
 intro t;induction t with
 | zero =>
  intro P ⟨xs,f,hP⟩;have hx:xs=[]:=a2h f;subst hx;exact ⟨[],rfl,hP,fun ys j _=>by rw [a2h j];exact id⟩
 | succ t ih =>
  intro P n
  classical
  have e:∃ a:ℕ,∃ tl:List ℕ,tl.length=t/\P (a::tl):=by
   rcases n with ⟨xs,f,hP⟩
   cases xs with
   | nil=>simp at f
   | cons a tl=>exact ⟨a,tl,a0b.inj f,hP⟩
  let a0:=Nat.find e;have ha0:∃ tl:List ℕ,tl.length=t/\P (a0::tl):=Nat.find_spec e;obtain ⟨tl0,i,k,h⟩:=ih (fun tl=>P (a0::tl)) ha0;refine ⟨a0::tl0,by simp [i],k,fun ys j m l=>?_⟩
  cases ys with
  | nil=>simp at j
  | cons b yt =>
   rcases l with hlt | ⟨rfl,hlex'⟩
   . exact Nat.find_min e hlt ⟨yt,a0b.inj j,m⟩
   . exact h yt (a0b.inj j) m hlex'
def q3 (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ):ℕ->List ℕ->Finset ℕ->Finset ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (o9 bop uop false s0 z sm/\q3 bop uop un zs sm s) \/
   (0 < un/\o9 bop uop true s0 z sm/\q3 bop uop (un - 1) zs sm s)
lemma Su {u1 u2:ℕ} {p q:List ℕ} {s0 s1 g2:Finset ℕ}
  (h1:q3 bop uop u1 p s0 s1) (h2:q3 bop uop u2 q s1 g2) :
  q3 bop uop (u1+u2) (p++q) s0 g2:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,a0d ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,a0c ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Tk {un:ℕ} {isU:Bool} {p:List ℕ} {s0 s1 g2:Finset ℕ} {z:ℕ}
  (h1:q3 bop uop un p s0 s1) (h2:o9 bop uop isU s1 z g2) :
  q3 bop uop (un+isU.toNat) (p++[z]) s0 g2:=by
 apply Su h1
 cases isU with
 | false=>exact ⟨g2,a0d ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨g2,a0c ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Rw {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:q3 bop uop u1 p s0 s1) (h2:i1 bop uop goal u2 q s1) :
  i1 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,a0d ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,a0c ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Sg {un:ℕ} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (j:s0 ⊆ av0) (h:q3 bop uop un p s0 s) :
  k9 bop uop p.length un av0 s:=by
 have go:∀ (p:List ℕ) (u un0 un1:ℕ) (s1 g2:Finset ℕ),
   k9 bop uop u un0 av0 s1->q3 bop uop un1 p s1 g2 ->
   k9 bop uop (u+p.length) (un0+un1) av0 g2:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 g2 hr e;rcases e with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 g2 hr e;rcases e with ⟨sm,⟨i,f⟩ | ⟨hpos,i,f⟩⟩
   . have hr':=Cw hr i;have res:=ih (u+1) un0 un1 sm g2 (by simpa using hr') f;simpa [a0r,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=Cw hr i;have res:=ih (u+1) (un0+1) (un1 - 1) sm g2 (by simpa using hr') f;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw [k] at res;simpa [a0r,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s j h
lemma Ry:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (s_cur s:Finset ℕ),
  q3 bop uop un (L++[z1]) s_cur s ->
  ∃ (isU1:Bool) (u_prev:ℕ) (s_prev:Finset ℕ),
   u_prev+isU1.toNat=un/\q3 bop uop u_prev L s_cur s_prev/\o9 bop uop isU1 s_prev z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 s_cur s hr;simp only [a2i] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨k,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,s_cur,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,s_cur,by simp only [a2j];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 s_cur s hr;rcases hr with ⟨sm,⟨j,e⟩ | ⟨k,j,e⟩⟩
  . obtain ⟨isU1,u_prev,s_prev,h,f,i⟩:=ihp un z1 sm s e;exact ⟨isU1,u_prev,s_prev,h,⟨sm,a0d ⟨j,f⟩⟩,i⟩
  . obtain ⟨isU1,u_prev,s_prev,h,f,i⟩:=ihp (un - 1) z1 sm s e;exact ⟨isU1,u_prev+1,s_prev,by omega,⟨sm,a0c ⟨a1v _,j,by simpa using f⟩⟩,i⟩
lemma Sr {nu_tot t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (q:∀ zs,zs.length < t->∀ s ⊆ av0,¬ i1 bop uop goal nu_tot zs s)
  (p:∀ ys,ys.length=t->(∃ s' ⊆ av0,i1 bop uop goal nu_tot ys s')->¬ D5 ys full_zs) :
  ∀ (sfx:List ℕ) (pfx:List ℕ) (un_pfx nu_sfx:ℕ) (s:Finset ℕ),
   un_pfx+nu_sfx <= nu_tot ->
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   q3 bop uop un_pfx pfx s0 s ->
   i1 bop uop goal nu_sfx sfx s ->
   l6 bop uop goal nu_sfx (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx un_pfx nu_sfx s _ _ _ _ zb;exact zb
 | cons z2 sfx ih =>
  intro pfx un_pfx nu_sfx s hsum f l n zb
  have mk_step:∀ (isU2:Bool) (nu_tl:ℕ) (s_next:Finset ℕ),
    isU2.toNat+nu_tl <= nu_sfx ->
    o9 bop uop isU2 s z2 s_next ->
    i1 bop uop goal nu_tl sfx s_next ->
    G0 bop uop isU2 (pfx.getLastD 0) s z2 s_next /\
    l6 bop uop goal nu_tl z2 sfx s_next:=by
   intro isU2 nu_tl s_next hnu2 i e
   have zd:G0 bop uop isU2 (pfx.getLastD 0) s z2 s_next:=by
    cases z0:pfx.reverse with
    | nil =>
     have hp:pfx=[]:=List.reverse_eq_nil_iff.mp z0;subst hp;rcases i with ⟨A,zi,zo,hz,hs,hs'⟩;exact ⟨A,zi,zo,a0d rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:pfx=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse z0;simpa using this
     have zg:pfx.getLastD 0=z1:=by rw [hp];simp
     rw [zg]
     by_contra zm
     obtain ⟨isU1,u_prev,s_prev,hu_eq,k,zj⟩ :=
      Ry prev_rev.reverse un_pfx z1 s0 s (hp ▸ n)
     rcases Tj zj i zm with ⟨s',hs'sub,h⟩ | ⟨zp,sm,v,u⟩
     . have zc:k9 bop uop prev_rev.reverse.length u_prev av0 s' :=
        T7 (Sg hs0 k) hs'sub
       have m:i1 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,a0d ⟨h,by simpa using e⟩⟩
        | true=>exact ⟨s_next,a0c ⟨by simp only [a2j];omega,h,by simpa using e⟩⟩
       have zh:j2 bop uop goal (1+sfx.length) (isU1.toNat+nu_tl) s':=by
        simpa [Nat.add_comm] using Cr m
       have z:j2 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) nu_tot av0 :=
        A8 (Dm zc zh) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zk,za⟩:=Dj z
       have zf:zs'.length < t:=by
        rw [<- f,hp] at l;simp only [a22,a0r,List.length_nil] at l;omega
       exact q zs' zf s_w zk za
     . let ys:=prev_rev.reverse++(z2::z1::sfx)
       have o:i1 bop uop goal (isU2.toNat+(isU1.toNat+nu_tl)) (z2::z1::sfx) s_prev:=by
        have h1:i1 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) sm:=by
         cases isU1 with
         | false=>exact ⟨s_next,a0d ⟨u,by simpa using e⟩⟩
         | true=>exact ⟨s_next,a0c ⟨by simp only [a2j];omega,u,by simpa using e⟩⟩
        cases isU2 with
        | false=>exact ⟨sm,a0d ⟨v,by simpa using h1⟩⟩
        | true=>exact ⟨sm,a0c ⟨by simp only [a2j];omega,v,by simpa using h1⟩⟩
       have y:i1 bop uop goal nu_tot ys s0 :=
        Cx (Rw k o) (by omega)
       have x:ys.length=t:=by
        rw [<- f,hp] at l;simp only [ys,a22,a0r,List.length_nil] at l ⊢;omega
       have zn:D5 ys full_zs:=by
        have zq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [<- f,hp];simp
        rw [zq];exact Sj prev_rev.reverse (a0d zp)
       exact p ys x ⟨s0,hs0,y⟩ zn
   have hreach':q3 bop uop (un_pfx+isU2.toNat) (pfx++[z2]) s0 s_next:=Tk n i;have heq':(pfx++[z2])++sfx=full_zs:=by simpa [a0s] using f
   have hlast':(pfx++[z2]).getLastD 0=z2:=by simp
   have j:=ih (pfx++[z2]) (un_pfx+isU2.toNat) nu_tl s_next (by omega) heq' l hreach' e;rw [hlast'] at j;exact ⟨zd,j⟩
  rcases zb with ⟨s_next,⟨i,e⟩ | ⟨zl,i,e⟩⟩
  . obtain ⟨ze,r⟩:=mk_step false nu_sfx s_next (by simp) i e;exact ⟨s_next,a0d ⟨ze,r⟩⟩
  . obtain ⟨ze,r⟩:=mk_step true (nu_sfx - 1) s_next (by simp;omega) i e;exact ⟨s_next,a0c ⟨zl,ze,r⟩⟩
theorem Tn {k nu:ℕ} {av0:Finset ℕ} (h:j2 bop uop goal k nu av0) :
  ∃ zs:List ℕ,zs.length <= k/\∃ s ⊆ av0,l6 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,q,s0,hs0,m⟩:=Dj h
 have l:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,i1 bop uop goal nu zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,m⟩
 let t:=Nat.find l;have o:t <= k:=le_trans (Nat.find_min' l ⟨zs0,rfl,s0,hs0,m⟩) q;have j:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,i1 bop uop goal nu zs s:=Nat.find_spec l
 have f:∀ zs,zs.length < t->∀ s ⊆ av0,¬ i1 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min l r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,e,⟨s,hs,n⟩,i⟩ :=
  Tv t (fun xs=>∃ s ⊆ av0,i1 bop uop goal nu xs s) j
 refine ⟨zs,e ▸ o,s,hs,?_⟩;have p:=Sr hs f i zs [] 0 nu s (by omega) rfl e ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
theorem Vp {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [<- List.take_append_drop c L,a2k,h1,h2];rfl
theorem We {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [<- List.take_append_drop c (L.drop s),a2k,h1,h2'];rfl
theorem t5 {β:Type} {L:List β} {f:β->Bool} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 Vp L f c h1 h2
theorem i4 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 We L f s c h1 h2
theorem a5 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Vr {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(a0l.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem L3 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=a00 hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Ej {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (f:a≠b) :
  ∃ l0 l1 e,ws=l0++(a::(l1++(b::e)))\/ws=l0++(b::(l1++(a::e))):=by
 induction ws with
 | nil=>simp at ha
 | cons x xs ih =>
  simp only [a0l] at ha hb;rcases ha with rfl | ha'
  . rcases hb with rfl | hb'
    . exact absurd rfl f
    . obtain ⟨l1,e,rfl⟩:=a23 hb';exact ⟨[],l1,e,a0d rfl⟩
  . rcases hb with rfl | hb'
    . obtain ⟨l1,e,rfl⟩:=a23 ha';exact ⟨[],l1,e,a0c rfl⟩
    . obtain ⟨l0,l1,e,h | h⟩:=ih ha' hb'
      . exact ⟨x::l0,l1,e,a0d (by simp [h])⟩
      . exact ⟨x::l0,l1,e,a0c (by simp [h])⟩
end Lists
section BitPacked
lemma i2 (a b:ℕ):land a b=a&&&b:=rfl
lemma g9 (a b:ℕ):lor a b=a|||b:=rfl
lemma q4 (a b:ℕ):xor a b=a^^^b:=rfl
theorem d7 {α:Type} (f t:α) (c:Bool) :
  (a0a (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def b6 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma M9 (x l:ℕ):b6 x l=(x/64^l) % 64:=by
 unfold b6;have f:(63:ℕ)=2^6 - 1:=by decide
 have e:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,f,Nat.and_two_pow_sub_one_eq_mod,e]
lemma m8 (x:ℕ):b6 x 0=x % 64:=by rw [M9];simp
lemma m7 (x l:ℕ):b6 x (l+1)=b6 (x/64) l:=by
 rw [M9,M9,Nat.div_div_eq_div_mul,a09,a1a]
lemma t7 (x y l:ℕ):b6 (x&&&y) l=b6 x l&&&b6 y l:=by
 unfold b6;apply ar;intro r;simp only [ap,a24]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma o8 (x y l:ℕ):b6 (x|||y) l=b6 x l|||b6 y l:=by
 unfold b6;apply ar;intro r;simp only [ap,aq,a24]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma T9:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b6 x l+b6 y l < 64) ->
  x+y < 64^L/\∀ l < L,b6 (x+y) l=b6 x l+b6 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have k:y=0:=by simp at hy;omega
  subst m k;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=a1m (by simpa [a09,a1a] using hx);have hy':y/64 < 64^L:=a1m (by simpa [a09,a1a] using hy);have h0:x % 64+y % 64 < 64:=by simpa [m8] using e 0 (a1v L)
  have f:∀ l < L,b6 (x/64) l+b6 (y/64) l < 64:=fun l hl=>by
   simpa [m7] using e (l+1) (a2b hl)
  obtain ⟨hlt',h⟩:=ih (x/64) (y/64) hx' hy' f;have j:(x+y)/64=x/64+y/64:=by omega
  have i:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [a09,a1a]
    omega
  . cases l with
    | zero=>rw [m8,m8,m8,i]
    | succ l=>rw [m7,m7,m7,j];exact h l (a13 hl)
lemma k7:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b6 y l <= b6 x l) ->
  x - y < 64^L/\∀ l < L,b6 (x - y) l=b6 x l - b6 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have o:x=0:=by simp at hx;omega
  have n:y=0:=by simp at hy;omega
  subst o n;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy j;have hx':x/64 < 64^L:=a1m (by simpa [a09,a1a] using hx);have hy':y/64 < 64^L:=a1m (by simpa [a09,a1a] using hy);have h0:y % 64 <= x % 64:=by simpa [m8] using j 0 (a1v L)
  have e:∀ l < L,b6 (y/64) l <= b6 (x/64) l:=fun l hl=>by
   simpa [m7] using j (l+1) (a2b hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e
  have hge_div:y/64 <= x/64:=by
   by_contra p
   have q:x/64 < y/64:=Nat.lt_of_not_le p
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,b6 b l <= b6 a l)->b <= a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=a1m (by simpa [a09,a1a] using ha);have hb':b/64 < 64^k:=a1m (by simpa [a09,a1a] using hb);have hhd:b % 64 <= a % 64:=by simpa [m8] using h 0 (a1v k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [m7] using h (l+1) (a2b hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' e) (Nat.not_le_of_gt q)
  have m:(x - y)/64=x/64 - y/64:=by omega
  have i:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [m8,m8,m8,i]
  | succ l=>rw [m7,m7,m7,m];exact f l (a13 hl)
def g3:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g3 L
def j9 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*j9 K rest
lemma x3:∀ (L x:ℕ),x < 64^L ->
  (x&&&g3 L=g3 L<->∀ l < L,32 <= b6 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have j:x=0:=by simp at hx;omega
  subst j;simp [g3]
 | succ L ih =>
  intro x hx;have hx':x/64 < 64^L:=a1m (by simpa [a09,a1a] using hx)
  have f:∀ a b:ℕ,(a&&&b=b)<->(a % 64&&&b % 64=b % 64/\(a/64)&&&(b/64)=b/64):=by
   intro a b;constructor
   . intro h;constructor
     . apply ar;intro r;have e:(64:ℕ)=2^6:=by decide
       rw [ap,e,a2l,a2l]
       by_cases hr:r < 6
       . simp only [hr,decide_true,ai];rw [<- ap,h]
       . simp [hr]
     . apply ar;intro r;have e:(64:ℕ)=2^6:=by decide
       rw [ap,e,a2m,a2m,<- ap,h]
   . rintro ⟨hlo,hhi⟩
     apply ar;intro r
     by_cases hr:r < 6
     . have e:(64:ℕ)=2^6:=by decide
       have h1:=congrArg (fun n=>n.testBit r) hlo;rw [ap,e,a2l,a2l] at h1;simp only [hr,decide_true,ai] at h1;rw [ap];exact h1
     . have e:(64:ℕ)=2^6:=by decide
       have hr':r=(r - 6)+6:=by omega
       have h1:=congrArg (fun n=>n.testBit (r - 6)) hhi;rw [ap,e,a2m,a2m] at h1;rw [hr',ap];exact h1
  rw [f];unfold g3;have hm:(32+64*g3 L) % 64=32:=by omega
  have hd:(32+64*g3 L)/64=g3 L:=by omega
  rw [hm,hd,ih (x/64) hx'];have i:∀ v < 64,(v&&&32=32<->32 <= v):=by decide
  rw [i (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,k⟩ l hl
    cases l with
    | zero=>rw [m8];exact h0
    | succ l=>rw [m7];exact k l (a13 hl)
  . intro h;exact ⟨by simpa [m8] using h 0 (a1v L),
     fun l hl=>by simpa [m7] using h (l+1) (a2b hl)⟩
lemma L6 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K <= 30) (i:∀ p ∈ lanes,1 <= p.2/\p.2 <= 19+K) :
  j9 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,b6 (j9 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [j9],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=i p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>i q (a1x _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold j9;refine ⟨?_,fun l hl=>?_⟩
  . simp only [a0r,a09,a1a];omega
  . cases l with
    | zero=>rw [m8];simp only [a2n];omega
    | succ l =>
     rw [m7];have h:((32+K - p.2)+64*j9 K e)/64=j9 K e:=by omega
     rw [h];simpa [a2o] using f l (a13 hl)
lemma r3 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma W6 {u v:ℕ} (hu:u <= 1) (hv:v <= 1):(u|||v) <= 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma N1 {u v:ℕ} (hu:u <= 1) (hv:v <= 1):(u&&&v) <= 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Ua {x y:ℕ} (hx:x <= 1) (hy:y <= 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Tb {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1) :
  ((aa|||ab)&&&(ba|||bb)) <= ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Tm {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1) :
  ((aa|||ab)&&&(ba|||bb)) <= ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Ub {u v x y:ℕ} (h1:u <= 1) (h2:v <= 1) (h3:x <= 1) (h4:y <= 1) :
  ((u|||x)|||(v&&&y)) <= 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Ug {u v x y:ℕ} (h1:u <= 1) (h2:v <= 1) (h3:x <= 1) (h4:y <= 1) :
  ((u&&&x)|||(v|||y)) <= 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma q7 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have e:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def l9:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*l9 n
lemma Dl (L:ℕ):l9 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold l9;rw [a09,a1a];omega
lemma K9 (L l:ℕ) (hl:l < L):b6 (l9 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold l9
  cases l with
  | zero=>rw [m8];omega
  | succ l =>
   rw [m7];have e:(1+64*l9 L)/64=l9 L:=by omega
   rw [e];exact ih l (a13 hl)
lemma Rx (L:ℕ):g3 L=32*l9 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold g3 l9;rw [ih];omega
lemma Td (L:ℕ):shiftRight (g3 L) 5=l9 L:=by
 change (g3 L)>>>5=l9 L;rw [Nat.shiftRight_eq_div_pow,Rx];have e:(2:ℕ)^5=32:=by decide
 rw [e,Nat.mul_div_cancel_left _ (by decide)]
lemma M6 (x y l:ℕ):b6 (x^^^y) l=b6 x l^^^b6 y l:=by
 unfold b6;apply ar;intro r;simp only [ap,a0p,a24]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma Du {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have e:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma De:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b6 x l=b6 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=a1m (by simpa [a09,a1a] using hx);have hy':y/64 < 64^L:=a1m (by simpa [a09,a1a] using hy);have h0:x % 64=y % 64:=by simpa [m8] using e 0 (a1v L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa [m7] using e (l+1) (a2b hl))
  omega
lemma Uh {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d <= 1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases a1y.mp h1 with rfl | rfl <;>
 rcases a1y.mp h2 with rfl | rfl <;>
 rcases a1y.mp h3 with rfl | rfl <;>
 rcases a1y.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Uo {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d <= 1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases a1y.mp h1 with rfl | rfl <;>
 rcases a1y.mp h2 with rfl | rfl <;>
 rcases a1y.mp h3 with rfl | rfl <;>
 rcases a1y.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma V1 (a b:ℕ):a <= a|||b:=by
 have go:∀ k x y:ℕ,x < 2^k->y < 2^k->(x|||y)=x+(y&&&(x^^^(x|||y))):=by
  intro k;induction k with
  | zero=>intro x y hx hy;simp at hx hy;subst hx hy;rfl
  | succ k ih =>
   intro x y hx hy;have hx':x/2 < 2^k:=a1m (by simpa [a09,a1a] using hx);have hy':y/2 < 2^k:=a1m (by simpa [a09,a1a] using hy);have hih:=ih (x/2) (y/2) hx' hy'
   have hd1:(x|||y)/2=(x/2)|||(y/2):=by
    apply ar;intro r;simp only [Nat.testBit_div_two,aq]
   have hd2:(y&&&(x^^^(x|||y)))/2=(y/2)&&&((x/2)^^^((x/2)|||(y/2))):=by
    apply ar;intro r;simp only [Nat.testBit_div_two,ap,a0p,aq]
   have h1:∀ n:ℕ,n % 2=(n.testBit 0).toNat:=by
    intro n;rw [Nat.testBit_zero];rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
   have hm:(x|||y) % 2=x % 2+(y&&&(x^^^(x|||y))) % 2:=by
    rw [h1,h1,h1,aq,ap,a0p,aq]
    cases x.testBit 0 <;> cases y.testBit 0 <;> decide
   omega
 have e:max a b < 2^(max a b+1) :=
  Nat.lt_trans (Nat.lt_succ_self (max a b)) (Nat.lt_two_pow_self)
 have h:=go (max a b+1) a b
  (lt_of_le_of_lt (le_max_left a b) e)
  (lt_of_le_of_lt (le_max_right a b) e)
 omega
lemma U8 (a b:ℕ):a&&&b <= a:=by
 have h:a=(a&&&b)|||a:=by
  apply ar;intro r;simp only [aq,ap]
  cases a.testBit r <;> cases b.testBit r <;> rfl
 conv_rhs=>rw [h]
 exact V1 (a&&&b) a
lemma Df (a b:ℕ):a&&&b <= b:=by
 rw [a0y];exact U8 b a
end BitPacked
section MaskOps
def e6 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def f1 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def i9 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Eg (M a b:ℕ):e6 M a b=e6 M b a:=by
 simp [e6,a0y,a0o,a25]
lemma q2 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply ar;intro r;simp only [ap]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma q8 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply ar;intro r;simp only [ap,aq]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma G1 {M M':ℕ} (e:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply ar;intro r;have hm:=congrArg (fun n=>n.testBit r) e;simp only [ap,a0p] at hm ⊢;revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma x6 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply ar;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only [ap,aq] at hm ⊢;revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma Dc {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:i9 M' av (a&&&M')) (hb:i9 M' av (b&&&M'))
  (hz:z ∈ e6 M a b) :
  i9 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e6 M' a' b'):=by
 simp only [e6,a0k,a0g,a0m] at hz
 by_cases h0:z&&&M'=0
 . exact a0d (a0d h0)
 . by_cases h1:z&&&M'=M'
   . exact a0d (a0c (a0d h1))
   . rcases hz.1 with rfl | rfl
     . rw [q2] at h0 h1 ⊢;rcases ha with ha0 | ha1 | f
       . simp [ha0] at h0
       . left;rw [ha1,a0y,q2];simpa [a07] using hb
       . rcases hb with hb0 | hb1 | e
         . simp [hb0] at h0
         . left;rw [hb1,a03,a07];exact a0c (a0c f)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,a07];exact a0c (a0c e)
           . exact a0c ⟨a&&&M',f,b&&&M',e,he,
              a0k.mpr ⟨by simp,h0,h1⟩⟩
     . rw [q8] at h0 h1 ⊢;rcases ha with ha0 | ha1 | f
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,a0o,x6 (by rw [a03,a07])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | e
         . left;rw [hb0,a1r];exact a0c (a0c f)
         . rw [hb1,x6 (by rw [a03,a07])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact a0c (a0c e)
           . exact a0c ⟨a&&&M',f,b&&&M',e,he,
              a0k.mpr ⟨by simp,h0,h1⟩⟩
lemma Dd {M M':ℕ} (e:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:i9 M' av (a&&&M')) (hz:z ∈ f1 M a) :
  i9 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ f1 M' a'):=by
 simp only [f1,a0k,a0m] at hz;rcases hz with ⟨rfl,_⟩;rw [G1 e];rcases ha with ha0 | ha1 | f
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact a0d (a0d h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact a0d (a0c (a0d h1))
     . exact a0c ⟨a&&&M',f,a0k.mpr ⟨a19 _,h0,h1⟩⟩
def f0 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma r4 (M' w:ℕ):f0 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold f0;simp
theorem Cq {M M' target:ℕ} (za:M'&&&M=M')
  (ze:target&&&M'≠0) (zd:target&&&M'≠M') :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ),
   i1 (e6 M) (f1 M) target nu zs s ->
   (∀ w ∈ s,i9 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>f0 M' w=true)).card <= zs.length /\
    j2 (e6 M') (f1 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z1 o;change s={target} at z1;subst z1
  have zg:f0 M' target=false:=by
   cases h:f0 M' target
   . rfl
   . rcases (r4 M' target).mp h with h0 | h1
     . exact absurd h0 ze
     . exact absurd h1 zd
  have zh:({target}:Finset ℕ).filter (fun w=>f0 M' w=true)=∅:=by
   ext x;simp only [a0k,a0m,a26,iff_false,not_and]
   rintro rfl;simp [zg]
  refine ⟨0,by simp [zh],?_⟩;rcases o target (a19 _) with h0 | h1 | hm
  . exact absurd h0 ze
  . exact absurd h1 zd
  . exact hm
 | cons z zs ih =>
  intro nu s av z1 o
  rcases z1 with ⟨s',⟨⟨A,e,⟨a,b,hab,rfl,hz⟩,y,hs,rfl⟩,v⟩ |
            ⟨zf,⟨A,e,⟨a,rfl,hz⟩,y,hs,rfl⟩,v⟩⟩
  . have zb:z ∉ e:=fun hm=>y (hs ▸ a0v _ hm)
    have f:∀ w ∈ e,i9 M' av (w&&&M'):=fun w hw =>
     o w (hs ▸ a0v _ hw)
    have r:a ∈ s:=hs ▸ a0x _ (by simp);have z2:b ∈ s:=hs ▸ a0x _ (by simp);have l:=o a r;have q:=o b z2
    have i:(s.filter (fun w=>f0 M' w=true)).card <=
      (e.filter (fun w=>f0 M' w=true)).card +
      (if f0 M' a=true then 1 else 0)+(if f0 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=a1k (({a,b}:Finset ℕ).filter (fun w=>f0 M' w=true))
      (e.filter (fun w=>f0 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>f0 M' w=true)).card <=
       (if f0 M' a=true then 1 else 0)+(if f0 M' b=true then 1 else 0):=by
      rw [a2p,Finset.filter_singleton]
      split_ifs
      . exact le_trans (a1o _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z e).filter (fun w=>f0 M' w=true)).card =
      (e.filter (fun w=>f0 M' w=true)).card+(if f0 M' z=true then 1 else 0):=by
     rw [a2p]
     split_ifs with hf
     . rw [a0n (fun hm=>zb (a0k.mp hm).1)]
     . simp
    have t:f0 M' a=true->f0 M' b=true->f0 M' z=true:=by
     intro k n;rw [r4] at k n ⊢;simp only [e6,a0k,a0g,a0m] at hz;rcases hz.1 with rfl | rfl
     . rw [q2];rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
     . rw [q8];rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
    by_cases u:f0 M' a=true\/f0 M' b=true\/f0 M' z=true
    . have j:i9 M' av (z&&&M'):=by
       rcases u with k | n | z0
       . rcases (r4 M' a).mp k with h0 | h1
         . simp only [e6,a0k,a0g,a0m] at hz;rcases hz.1 with rfl | rfl
           . rw [q2,h0];left;simp
           . rw [q8,h0,Nat.zero_or];exact q
         . simp only [e6,a0k,a0g,a0m] at hz;rcases hz.1 with rfl | rfl
           . rw [q2,h1,a0y,a03,a07];exact q
           . rw [q8,h1,a0o,x6 (by rw [a03,a07])];right;left;rfl
       . rcases (r4 M' b).mp n with h0 | h1
         . simp only [e6,a0k,a0g,a0m] at hz;rcases hz.1 with rfl | rfl
           . rw [q2,h0];left;simp
           . rw [q8,h0,a1r];exact l
         . simp only [e6,a0k,a0g,a0m] at hz;rcases hz.1 with rfl | rfl
           . rw [q2,h1,a03,a07];exact l
           . rw [q8,h1,x6 (by rw [a03,a07])];right;left;rfl
       . rcases (r4 M' z).mp z0 with h0 | h1
         . exact a0d h0
         . exact a0c (a0d h1)
      have hinv':∀ w ∈ insert z e,i9 M' av (w&&&M'):=fun w hw =>
       (a0g.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z e) av v hinv';refine ⟨m',?_,hb'⟩;simp only [a0r]
      cases k:f0 M' a <;> cases n:f0 M' b
      . simp only [k,n,ac,↓reduceIte] at i hcard_s';omega
      . simp only [k,n,ac,↓reduceIte] at i hcard_s';omega
      . simp only [k,n,ac,↓reduceIte] at i hcard_s';omega
      . have z0:=t k n;simp only [k,n,z0,↓reduceIte] at i hcard_s';omega
    . push Not at u
      obtain ⟨k,n,z0⟩:=u;have hfa':f0 M' a=false:=a1n.mpr k;have hfb':f0 M' b=false:=a1n.mpr n;have hfz':f0 M' z=false:=a1n.mpr z0;simp only [hfa',hfb',hfz',ac,↓reduceIte,Nat.add_zero] at i hcard_s';rcases Dc av l q hz with j | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z e,i9 M' av (w&&&M'):=fun w hw =>
         (a0g.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z e) av v hinv';exact ⟨m',by simp only [a0r];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z e,i9 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases a0g.mp hw with rfl | hw'
         . exact a0c (a0c (a1l _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact a0d h0
           . exact a0c (a0d h1)
           . exact a0c (a0c (a1p hm))
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z e) (insert (z&&&M') av) v hinv'
        exact ⟨m'+1,by simp only [a0r];omega,
         a0c (a0d ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have zb:z ∉ e:=fun hm=>y (hs ▸ a0v _ hm)
    have f:∀ w ∈ e,i9 M' av (w&&&M'):=fun w hw =>
     o w (hs ▸ a0v _ hw)
    have r:a ∈ s:=hs ▸ a0x _ (by simp);have l:=o a r;have zc:z=M^^^a:=(a0m.mp (a0k.mp hz).1)
    have p:f0 M' z=f0 M' a:=by
     rw [zc,Bool.eq_iff_iff,r4,r4,G1 za];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [<- a2q] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [<- a2q] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have i:(s.filter (fun w=>f0 M' w=true)).card <=
      (e.filter (fun w=>f0 M' w=true)).card+(if f0 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=a1k (if f0 M' a=true then {a} else ∅)
      (e.filter (fun w=>f0 M' w=true))
     split_ifs at hu ⊢ <;> simp only [a1d,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z e).filter (fun w=>f0 M' w=true)).card =
      (e.filter (fun w=>f0 M' w=true)).card+(if f0 M' a=true then 1 else 0):=by
     rw [a2p,p]
     split_ifs with hf
     . rw [a0n (fun hm=>zb (a0k.mp hm).1)]
     . simp
    by_cases k:f0 M' a=true
    . have j:i9 M' av (z&&&M'):=by
       rcases (r4 M' z).mp (p ▸ k) with h0 | h1
       . exact a0d h0
       . exact a0c (a0d h1)
      have hinv':∀ w ∈ insert z e,i9 M' av (w&&&M'):=fun w hw =>
       (a0g.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) av v hinv';exact ⟨m',by simp only [a0r];omega,A8 hb' (by omega)⟩
    . rcases Dd za av l hz with j | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z e,i9 M' av (w&&&M'):=fun w hw =>
         (a0g.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) av v hinv';exact ⟨m',by simp only [a0r];omega,A8 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z e,i9 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases a0g.mp hw with rfl | hw'
         . exact a0c (a0c (a1l _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact a0d h0
           . exact a0c (a0d h1)
           . exact a0c (a0c (a1p hm))
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) (insert (z&&&M') av) v hinv'
        exact ⟨m'+1,by simp only [a0r];omega,
         a0c (a0c ⟨zf,a',ha',z&&&M',hz',hb'⟩)⟩
end MaskOps
section Encoding
def u4:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*u4 l
theorem W1 (l:List Bool) (i:ℕ):(u4 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [u4]
 | cons b l ih =>
  cases i with
  | zero=>simp only [u4,Nat.testBit_zero,a2n];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,a2o,<- ih i];congr 1;simp only [u4];cases b
   . simp
   . simp;omega
lemma O5 (w p:ℕ):beq (land w (a14 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only [ah,beq_iff_eq];apply ar;intro k;rw [Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp [hb]
   . simp [hk]
 . simp only [ag,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw [Nat.testBit_and,Nat.testBit_two_pow] at this;simp [hb] at this
def p7 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 a0z (motive:=fun _=>ℕ) 0 (fun pq _ ih=>a0a (motive:=fun _=>ℕ) (Nat.add 1 (a1z 2 ih)) (a1z 2 ih) (beq (land w (a14 2 pq.1)) 0)) pairs
def p6 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 a0z (motive:=fun _=>ℕ) 0 (fun pq _ ih=>a0a (motive:=fun _=>ℕ) (Nat.add 1 (a1z 2 ih)) (a1z 2 ih) (beq (land w (a14 2 pq.2)) 0)) pairs
lemma Zu (pairs:List (ℕ×ℕ)) (w:ℕ):p7 pairs w=u4 (pairs.map fun pq=>w.testBit pq.1):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change a0a (motive:=fun _=>ℕ) (Nat.add 1 (a1z 2 (p7 tl w))) (a1z 2 (p7 tl w)) (beq (land w (a14 2 pq.1)) 0)=_;rw [O5,ih,a04,u4];cases w.testBit pq.1 <;> simp
lemma Zt (pairs:List (ℕ×ℕ)) (w:ℕ):p6 pairs w=u4 (pairs.map fun pq=>w.testBit pq.2):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change a0a (motive:=fun _=>ℕ) (Nat.add 1 (a1z 2 (p6 tl w))) (a1z 2 (p6 tl w)) (beq (land w (a14 2 pq.2)) 0)=_;rw [O5,ih,a04,u4];cases w.testBit pq.2 <;> simp
lemma Ds {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [a05,a27];by_cases h:r < l.length <;> simp [h]
lemma o6 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (p7 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [Zu,W1,Ds]
lemma o5 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (p6 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [Zt,W1,Ds]
lemma Wl (pairs:List (ℕ×ℕ)) (a b:ℕ):p7 pairs (a&&&b)=p7 pairs a&&&p7 pairs b:=by
 apply ar;intro r;rw [ap,o6,o6,o6]
 split_ifs <;> simp
lemma Xh (pairs:List (ℕ×ℕ)) (a b:ℕ):p7 pairs (a|||b)=p7 pairs a|||p7 pairs b:=by
 apply ar;intro r;rw [aq,o6,o6,o6]
 split_ifs <;> simp
lemma Wj (pairs:List (ℕ×ℕ)) (a b:ℕ):p6 pairs (a&&&b)=p6 pairs a&&&p6 pairs b:=by
 apply ar;intro r;rw [ap,o5,o5,o5]
 split_ifs <;> simp
lemma Wr (pairs:List (ℕ×ℕ)) (a b:ℕ):p6 pairs (a|||b)=p6 pairs a|||p6 pairs b:=by
 apply ar;intro r;rw [aq,o5,o5,o5]
 split_ifs <;> simp
lemma Wm {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  p7 pairs (M^^^a)=(2^pairs.length - 1)^^^p7 pairs a:=by
 apply ar;intro r;rw [a0p,au,o6,o6]
 by_cases hr:r < pairs.length
 . simp [hr,a0p,hM _ (a01 hr)]
 . simp [hr]
lemma Wk {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  p6 pairs (M^^^a)=(2^pairs.length - 1)^^^p6 pairs a:=by
 apply ar;intro r;rw [a0p,au,o5,o5]
 by_cases hr:r < pairs.length
 . simp [hr,a0p,hM _ (a01 hr)]
 . simp [hr]
def G4 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def W3 (pq:ℕ×ℕ):Bool :=
 beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def r7 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&target.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>W3 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!W3 (p,q)).map fun q=>(p,q))
lemma U7 (M target:ℕ) (cells:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ r7 M target cells<->pq ∈ G4 M target cells:=by
 simp only [r7,G4,a1e,a2c,a0i,a1f];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:W3 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma V6 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ r7 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq e;rw [U7] at e;simp only [G4,a2c,a0i,a1f,af,a06] at e;rcases e with ⟨p,⟨_,j,h⟩,q,⟨_,i,f⟩,rfl⟩;exact ⟨j,h,i,f⟩
end Encoding
structure J where
 tt:ℕ
 lo:ℕ
 hi:ℕ
 s0:ℕ
 s1:ℕ
 a0:ℕ
 a:ℕ
 b:ℕ
 c:ℕ
 nc:ℕ
 deriving DecidableEq
structure h8 where
 ls:ℕ
 pz:ℕ
 ws:List J
 deriving DecidableEq
inductive l8 where
 | nil:l8
 | cons:J->ℕ->l8->l8
inductive d9 where
 | nil:d9
 | cons:J->ℕ->ℕ->d9->d9
section FastEval
def e2 (n:ℕ) (f:ℕ->Bool):Bool:=f n
def K8 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
theorem a7 (n:ℕ) (f:ℕ->Bool):e2 n f=f n:=rfl
theorem y7 {α:Type} (n:ℕ) (f:ℕ->α):K8 n f=f n:=rfl
def b8 (x y:Bool):Bool:=a0a (motive:=fun _=>Bool) y true x
theorem d6 (x y:Bool):b8 x y=(x||y):=by cases x <;> rfl
lemma f9 {c t:Bool} (h:a0a (motive:=fun _=>Bool) false t c=true) :
 c=true/\t=true:=by cases c <;> simp_all
lemma g8 {c t:Bool} (hc:c=true) (ht:t=true) :
 a0a (motive:=fun _=>Bool) false t c=true:=by rw [hc];exact ht
def h7 (ls a b s:ℕ):Bool :=
 a0a (motive:=fun _=>Bool)
  (a0a (motive:=fun _=>Bool)
   (a0a (motive:=fun _=>Bool)
    (a0a (motive:=fun _=>Bool) true false (ble s ls))
    true (beq b ls))
   true (beq a ls))
  true (beq ls 0)
def y6 (ls a s:ℕ):Bool :=
 a0a (motive:=fun _=>Bool)
  (a0a (motive:=fun _=>Bool)
   (a0a (motive:=fun _=>Bool) true false (ble s ls))
   true (beq a ls))
  true (beq ls 0)
theorem Wn (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):h7 ls a b s=true:=by
 unfold h7;simp only [d7];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [a0e]
 . subst h;simp [a0e]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=a0h.mp hb;omega
   split_ifs <;> simp_all
theorem Vz (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):y6 ls a s=true:=by
 unfold y6;simp only [d7];rcases h with rfl | h | hlt
 . simp
 . subst h;simp [a0e]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=a0h.mp hb;omega
   split_ifs <;> simp_all
theorem m5 (ls a b s:ℕ):h7 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold h7;simp only [d7]
 by_cases h0:beq ls 0=true
 . simp [h0,a0e.mp h0]
 . simp only [h0,ac,↓reduceIte];have h0':ls≠0:=fun he=>h0 (a0e.mpr he)
   by_cases ha:beq a ls=true
   . simp [ha,a0e.mp ha]
   . simp only [ha,ac,↓reduceIte];have ha':a≠ls:=fun he=>ha (a0e.mpr he)
     by_cases hb:beq b ls=true
     . simp [hb,a0e.mp hb]
     . simp only [hb,ac,↓reduceIte];have hb':b≠ls:=fun he=>hb (a0e.mpr he)
       cases e:ble s ls
       . have f:ls < s:=by
          by_contra hge
          have:ble s ls=true:=a0h.mpr (by omega);rw [this] at e;cases e
         simp [h0',ha',hb',f]
       . have hle:s <= ls:=a0h.mp e;simp [h0',ha',hb',show ¬ ls < s by omega]
def e4 (d:Bool) (w:J):ℕ:=a0a (motive:=fun _=>ℕ) w.s0 w.s1 d
def b7 (d:Bool) (ws:List J):ℕ :=
 a0z (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e4 d w) ih) ws
theorem y3 (d:Bool):b7 d []=0:=rfl
theorem m0 (d:Bool) (w:J) (ws:List J):b7 d (w::ws)=(e4 d w)|||b7 d ws:=rfl
theorem x7 (d:Bool) (l1 l2:List J):b7 d (l1++l2)=b7 d l1|||b7 d l2:=by
 induction l1 with
 | nil=>simp [y3]
 | cons x xs ih=>simp [m0,ih,a1b]
theorem V2 (d:Bool) (l:List J):b7 d l.reverse=b7 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw [a0t,x7,ih,m0,m0,y3,a1r,a0o]
theorem k8 (d:Bool) (ws:List J) (r:ℕ) :
  (b7 d ws).testBit r=ws.any (fun w=>(e4 d w).testBit r):=by
 induction ws with
 | nil=>simp [y3]
 | cons w ws ih=>simp [m0,ih]
def b5 (ws:List J):ℕ :=
 a0z (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def a9 (ws:List J):ℕ :=
 a0z (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def D8 (d:Bool):List J->List ℕ
 | []=>[]
 | _::tl =>
  let e:=D8 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,g2::_=>lor (e4 d w2) g2::e
  | _,[]=>[0]
theorem Us (d:Bool):∀ ws:List J,
  D8 d ws=match ws with | []=>[] | _::tl=>b7 d tl::D8 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold D8
   simp only [ih];rfl
theorem l5 (ws:List J):b5 ws=b7 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (b5 ws)=lor w.s0 (b7 false ws);rw [ih]
theorem k0 (ws:List J):a9 ws=b7 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (a9 ws)=lor w.s1 (b7 true ws);rw [ih]
def p5:List J->l8
 | []=>.nil
 | w::tl=>.cons w (b5 tl) (p5 tl)
def e5:List J->d9
 | []=>.nil
 | w::tl=>.cons w (a9 tl) (b5 tl) (e5 tl)
noncomputable def D4 (l:l8):List J :=
 l8.rec (motive:=fun _=>List J) [] (fun w _ _ ih=>w::ih) l
noncomputable def e8 (l:d9):List J :=
 d9.rec (motive:=fun _=>List J) [] (fun w _ _ _ ih=>w::ih) l
theorem U6 (ws:List J):D4 (p5 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::D4 (p5 tl)=w::tl;rw [ih]
theorem i5 (ws:List J):e8 (e5 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::e8 (e5 tl)=w::tl;rw [ih]
def N8 (ws:List J) (k:ℕ->d9->Bool):Bool :=
 a0z (motive:=fun _=>(ℕ->ℕ->d9->Bool)->Bool)
  (fun k=>k 0 0 .nil)
  (fun w _ ih k =>
   ih fun suf0 suf1 tl =>
    let nsuf0:=lor w.s0 suf0;
    let nsuf1:=lor w.s1 suf1;
     k nsuf0 nsuf1 (.cons w suf1 suf0 tl))
  ws (fun suf0 _ l2=>k suf0 l2)
theorem Ei (ws:List J) (k:ℕ->d9->Bool) :
  N8 ws k=k (b5 ws) (e5 ws):=by
 have go:∀ (l:List J) (k2:ℕ->ℕ->d9->Bool),
   a0z (motive:=fun _=>(ℕ->ℕ->d9->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun suf0 suf1 tl =>
      let nsuf0:=lor w.s0 suf0;
      let nsuf1:=lor w.s1 suf1;
       k nsuf0 nsuf1 (.cons w suf1 suf0 tl))
    l k2=k2 (b5 l) (a9 l) (e5 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;change _=_;rw [ih];simp only [a7];rfl
 exact go ws (fun suf0 _ l2=>k suf0 l2)
def N7 (ws:List J) (k:ℕ->l8->Bool):Bool :=
 a0z (motive:=fun _=>(ℕ->l8->Bool)->Bool)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun suf0 tl=>let ns:=lor w.s0 suf0;k ns (.cons w suf0 tl))
  ws k
theorem N2 (ws:List J):∀ k,N7 ws k=k (b5 ws) (p5 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change N7 tl _=_;rw [ih];simp only [a7];rfl
def f3:List J->ℕ
 | []=>0
 | w::tl=>w.s1|||f3 tl
def g0:List J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f3 tl)|||g0 tl
lemma M5 (l1 l2:List J):f3 (l1++l2)=f3 l1|||f3 l2:=by
 induction l1 with
 | nil=>simp [f3]
 | cons w tl ih=>simp [f3,ih,a1b]
lemma W0 (l1 l2:List J):g0 (l1++l2)=(f3 l1&&&f3 l2)|||g0 l1|||g0 l2:=by
 induction l1 with
 | nil=>simp [f3,g0]
 | cons w tl ih =>
  simp only [a2d,g0,f3,M5,ih];apply ar;intro r;simp only [aq,ap]
  cases w.s1.testBit r <;> cases (f3 tl).testBit r <;> cases (f3 l2).testBit r <;> cases (g0 tl).testBit r <;> cases (g0 l2).testBit r <;> rfl
lemma V7 (l:List J):f3 l.reverse=f3 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [a0t,M5,ih];simp [f3,a0o]
lemma Ea (l:List J):g0 l.reverse=g0 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw [a0t,W0,V7,ih];simp only [f3,g0,a1r,Nat.and_zero];rw [a0y,a0o]
lemma Eb (ws:List J) (r:ℕ) :
  (f3 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp [f3]
 | cons w tl ih=>simp [f3,ih]
lemma L4 (ws:List J) (r:ℕ) :
  (g0 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 f w2 e h1 h2;simp only [g0,aq,ap,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases a0l.mp f with rfl | hw1' <;> rcases a0l.mp e with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f3 tl).testBit r=true:=by
     rw [Eb,a0w];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw [h1] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exfalso
    have hs:(f3 tl).testBit r=true:=by
     rw [Eb,a0w];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw [h2] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def v4 (ws:List J) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 a0z (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d)
  (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1)))
  ws s d
lemma A9 (ws:List J):∀ s d k,
  v4 ws s d k=k (s|||f3 ws) (d|||(s&&&f3 ws)|||g0 ws):=by
 induction ws with
 | nil=>intro s d k;simp [v4,f3,g0]
 | cons w tl ih =>
  intro s d k;change v4 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw [ih];congr 1
  . simp only [f3,g9,a1b]
  . simp only [f3,g0,g9,i2];apply ar;intro r;simp only [aq,ap]
    cases s.testBit r <;> cases w.s1.testBit r <;> cases d.testBit r <;> cases (f3 tl).testBit r <;> cases (g0 tl).testBit r <;> rfl
noncomputable def W2 (ws:d9) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 d9.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d)
  (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1)))
  ws s d
lemma Dz (ws:d9):∀ s d k,W2 ws s d k=v4 (e8 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def D7 (once:ℕ) (w:J):Bool :=
 beq (land once w.s0) 0||beq (land once w.a0) 0
def v6 (once:ℕ) (w:J):ℕ :=
 if beq (land once w.s0) 0 then
  (if beq (land once w.a0) 0 then w.s1 else w.a0)
 else w.s0
def m1 (once:ℕ):List J->ℕ
 | []=>0
 | w::tl=>v6 once w|||m1 once tl
lemma U9 (once:ℕ) (l1 l2:List J) :
  m1 once (l1++l2)=m1 once l1|||m1 once l2:=by
 induction l1 with
 | nil=>simp [m1]
 | cons w tl ih=>simp [m1,ih,a1b]
lemma Di (once:ℕ) (l:List J):m1 once l.reverse=m1 once l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [a0t,U9,ih];simp [m1,a0o]
lemma Tq (once:ℕ) (ws:List J) (r:ℕ) :
  (m1 once ws).testBit r=ws.any (fun w=>(v6 once w).testBit r):=by
 induction ws with
 | nil=>simp [m1]
 | cons w tl ih=>simp [m1,ih]
def p3 (once:ℕ) (ws:List J) (cov:ℕ) (k:ℕ->Bool):Bool :=
 a0z (motive:=fun _=>ℕ->Bool) k
  (fun w _ ih cov =>
   a0a (motive:=fun _=>Bool)
    (a0a (motive:=fun _=>Bool) false (ih (lor cov w.s0)) (beq (land once w.a0) 0))
    (a0a (motive:=fun _=>Bool) (ih (lor cov w.a0)) (ih (lor cov w.s1)) (beq (land once w.a0) 0))
    (beq (land once w.s0) 0))
  ws cov
lemma V8 (once:ℕ) (ws:List J):∀ cov k,
  p3 once ws cov k=(ws.all (D7 once)&&k (cov|||m1 once ws)):=by
 induction ws with
 | nil=>intro cov k;simp [p3,m1]
 | cons w tl ih =>
  intro cov k
  change a0a (motive:=fun _=>Bool)
   (a0a (motive:=fun _=>Bool) false (p3 once tl (lor cov w.s0) k) (beq (land once w.a0) 0))
   (a0a (motive:=fun _=>Bool) (p3 once tl (lor cov w.a0) k) (p3 once tl (lor cov w.s1) k) (beq (land once w.a0) 0))
   (beq (land once w.s0) 0)=_
  simp only [d7,ih,List.all_cons,D7,v6,m1,g9,a1b]
  cases beq (land once w.s0) 0 <;> cases beq (land once w.a0) 0 <;> simp
noncomputable def y2 (once:ℕ) (ws:d9) (cov:ℕ) (k:ℕ->Bool):Bool :=
 d9.rec (motive:=fun _=>ℕ->Bool) k
  (fun w _ _ _ ih cov =>
   a0a (motive:=fun _=>Bool)
    (a0a (motive:=fun _=>Bool) false (ih (lor cov w.s0)) (beq (land once w.a0) 0))
    (a0a (motive:=fun _=>Bool) (ih (lor cov w.a0)) (ih (lor cov w.s1)) (beq (land once w.a0) 0))
    (beq (land once w.s0) 0))
  ws cov
lemma Dy (once:ℕ) (ws:d9):∀ cov k,y2 once ws cov k=p3 once (e8 ws) cov k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro cov k
  change a0a (motive:=fun _=>Bool)
   (a0a (motive:=fun _=>Bool) false (y2 once tl (lor cov w.s0) k) (beq (land once w.a0) 0))
   (a0a (motive:=fun _=>Bool) (y2 once tl (lor cov w.a0) k) (y2 once tl (lor cov w.s1) k) (beq (land once w.a0) 0))
   (beq (land once w.s0) 0)=_
  simp only [ih];rfl
def p4 (m60:ℕ) (ws:List J):Bool :=
 v4 ws 0 0 fun _ d =>
  let once:=xor m60 d;
   p3 once ws 0 fun cov=>beq cov m60
lemma V9 (m60:ℕ) (ws:List J) :
  p4 m60 ws=(ws.all (D7 (m60^^^g0 ws))&&beq (m1 (m60^^^g0 ws) ws) m60):=by
 unfold p4;rw [A9,V8];simp [q4]
noncomputable def C8 (m60 zs0 zs1 za0:ℕ) (e:J) (h i:List J) (f:d9):Bool :=
 v4 h (lor zs1 e.s1) (land zs1 e.s1) fun s1 d1 =>
 v4 i s1 d1 fun g2 d2 =>
 W2 f g2 d2 fun _ d3 =>
 let once:=xor m60 d3;
  let go (cov0:ℕ):Bool :=
   a0a (motive:=fun _=>Bool)
    (a0a (motive:=fun _=>Bool) false
     (p3 once h (lor cov0 e.s0) fun c1 =>
      p3 once i c1 fun c2 =>
      y2 once f c2 fun c3=>beq c3 m60)
     (beq (land once e.a0) 0))
    (a0a (motive:=fun _=>Bool)
     (p3 once h (lor cov0 e.a0) fun c1 =>
      p3 once i c1 fun c2 =>
      y2 once f c2 fun c3=>beq c3 m60)
     (p3 once h (lor cov0 e.s1) fun c1 =>
      p3 once i c1 fun c2 =>
      y2 once f c2 fun c3=>beq c3 m60)
     (beq (land once e.a0) 0))
    (beq (land once e.s0) 0)
  a0a (motive:=fun _=>Bool)
   (a0a (motive:=fun _=>Bool) false (go zs0) (beq (land once za0) 0))
   (a0a (motive:=fun _=>Bool) (go za0) (go zs1) (beq (land once za0) 0))
   (beq (land once zs0) 0)
noncomputable def M0 (m60 zs0 zs1 za0:ℕ) (f h:List J) (e:d9):Bool :=
 v4 f zs1 0 fun s1 d1 =>
 v4 h s1 d1 fun g2 d2 =>
 W2 e g2 d2 fun _ d3 =>
  let once:=xor m60 d3;
   let go (cov0:ℕ):Bool :=
    p3 once f cov0 fun c1 =>
    p3 once h c1 fun c2 =>
    y2 once e c2 fun c3=>beq c3 m60
   a0a (motive:=fun _=>Bool)
    (a0a (motive:=fun _=>Bool) false (go zs0) (beq (land once za0) 0))
    (a0a (motive:=fun _=>Bool) (go za0) (go zs1) (beq (land once za0) 0))
    (beq (land once zs0) 0)
def u7 (m60 e zs0 za0 ks0 ka0:ℕ):Bool :=
 let T2:=lor e zs0;
  b8 (beq (lor T2 ks0) m60)
  (b8 (beq (lor T2 ka0) m60)
   (let o1:=lor e za0;
    b8 (beq (lor o1 ks0) m60)
      (beq (lor o1 ka0) m60)))
def g5 (f h e:List J):List J:=f.reverse++(h.reverse++e)
lemma x2 (m60:ℕ) (nw e:J) (h i:List J) (f:d9) :
  C8 m60 nw.s0 nw.s1 nw.a0 e h i f =
   p4 m60 (nw::e::g5 h i (e8 f)):=by
 unfold C8;rw [A9,A9,Dz,A9,V9]
 have j :
   ((((land nw.s1 e.s1|||(lor nw.s1 e.s1&&&f3 h)|||g0 h) |||
    ((lor nw.s1 e.s1|||f3 h)&&&f3 i)|||g0 i) |||
    (((lor nw.s1 e.s1|||f3 h)|||f3 i)&&&f3 (e8 f))|||g0 (e8 f))) =
   g0 (nw::e::g5 h i (e8 f)):=by
  simp only [g5,g0,f3,W0,M5,Ea,V7,i2,g9];apply ar;intro r;simp only [aq,ap]
  cases nw.s1.testBit r <;> cases e.s1.testBit r <;> cases (f3 h).testBit r <;>
  cases (g0 h).testBit r <;> cases (f3 i).testBit r <;> cases (g0 i).testBit r <;>
  cases (f3 (e8 f)).testBit r <;> cases (g0 (e8 f)).testBit r <;> rfl
 rw [show xor m60 _=m60^^^g0 (nw::e::g5 h i (e8 f)) from congrArg (m60^^^·) j]
 set once:=m60^^^g0 (nw::e::g5 h i (e8 f))
 simp only [d7,Dy,V8,g5,List.all_cons,a2k,List.all_reverse,
  D7,v6,m1,U9,Di,g9,a1b,a2r]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 cases beq (land once e.s0) 0 <;> cases beq (land once e.a0) 0 <;>
 simp [a1b]
lemma L5 (m60:ℕ) (nw:J) (f h:List J) (e:d9) :
  M0 m60 nw.s0 nw.s1 nw.a0 f h e =
   p4 m60 (nw::g5 f h (e8 e)):=by
 unfold M0;rw [A9,A9,Dz,A9,V9]
 have i :
   ((((0|||(nw.s1&&&f3 f)|||g0 f) |||
    ((nw.s1|||f3 f)&&&f3 h)|||g0 h) |||
    (((nw.s1|||f3 f)|||f3 h)&&&f3 (e8 e))|||g0 (e8 e))) =
   g0 (nw::g5 f h (e8 e)):=by
  simp only [g5,g0,f3,W0,M5,Ea,V7,i2,g9];apply ar;intro r;simp only [aq,ap,a15]
  cases nw.s1.testBit r <;> cases (f3 f).testBit r <;> cases (g0 f).testBit r <;>
  cases (f3 h).testBit r <;> cases (g0 h).testBit r <;>
  cases (f3 (e8 e)).testBit r <;> cases (g0 (e8 e)).testBit r <;> rfl
 rw [show xor m60 _=m60^^^g0 (nw::g5 f h (e8 e)) from congrArg (m60^^^·) i]
 set once:=m60^^^g0 (nw::g5 f h (e8 e))
 simp only [d7,Dy,V8,g5,List.all_cons,a2k,List.all_reverse,
  D7,v6,m1,U9,Di,g9,a1b,a2r]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 simp [a1b]
def B3 (z:ℕ) (ws:List J):Bool :=
 a0z (motive:=fun _=>Bool) false
  (fun x _ ih=>a0a (motive:=fun _=>Bool) ih true (beq z x.tt))
  ws
theorem Xi (z:ℕ) (ws:List J):B3 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change a0a (motive:=fun _=>Bool) (B3 z xs) true (beq z x.tt)=_;rw [d7,ih,a04,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw [hq];cases z==x.tt <;> simp
def q9 (e z:ℕ) (ws:List J):Bool :=
 a0a (motive:=fun _=>Bool)
  (a0a (motive:=fun _=>Bool)
   (a0a (motive:=fun _=>Bool) true false (B3 z ws))
   false (beq z e))
  false (beq z 0)
def j4 (z:ℕ) (ws:List J):Bool :=
 a0a (motive:=fun _=>Bool)
  (a0a (motive:=fun _=>Bool) true false (B3 z ws))
  false (beq z 0)
def j5 (e z:ℕ) (ws:List J):Bool :=
 a0a (motive:=fun _=>Bool)
  (a0a (motive:=fun _=>Bool) true false (B3 z ws))
  false (beq z e)
theorem Dt {e z:ℕ} {ws:List J} (h0:z≠0) (h1:z≠e) (hm:z ∉ ws.map J.tt) :
  q9 e z ws=true:=by
 unfold q9;simp only [d7,Xi]
 have b0:beq z 0=false:=by
  cases h:beq z 0
  . rfl
  . exact absurd (a0e.mp h) h0
 have b1:beq z e=false:=by
  cases h:beq z e
  . rfl
  . exact absurd (a0e.mp h) h1
 have bm:(ws.map J.tt).contains z=false:=by
  cases h:(ws.map J.tt).contains z
  . rfl
  . exact absurd (a1c.mp h) hm
 simp only [b0,b1,bm,ac,↓reduceIte]
theorem Sh {e z:ℕ} {ws:List J} (h:q9 e z ws=true) :
  j4 z ws=true:=by
 unfold q9 at h;unfold j4;simp only [d7] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:B3 z ws <;> simp_all
theorem Sn {e z:ℕ} {ws:List J} (h:q9 e z ws=true) :
  j5 e z ws=true:=by
 unfold q9 at h;unfold j5;simp only [d7] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:B3 z ws <;> simp_all
def d8 (xs acc:List J) (k:List J->Bool):Bool :=
 a0z (motive:=fun _=>List J->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem j3 (xs:List J):∀ acc k,d8 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change d8 xs (x::acc) k=_;rw [ih];simp
def r6 (target:ℕ) (ws:List J):Bool :=
 a0z (motive:=fun _=>Bool) false
  (fun a t _=>a0z (motive:=fun _=>Bool) (beq a.tt target) (fun _ _ _=>false) t) ws
theorem Ee (target:ℕ) (ws:List J):r6 target ws=(ws.map J.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [r6];rfl
  | cons _ _=>simp [r6]
def r8 (nb:Bool) (target e:ℕ) (ws:List J):Bool :=
 a0z (motive:=fun _=>Bool) false
  (fun a t _=>a0z (motive:=fun _=>Bool)
   (b8 (beq a.tt target) (a0a (motive:=fun _=>Bool) false (beq a.tt e) nb))
   (fun b t2 _=>a0z (motive:=fun _=>Bool)
    (b8 (beq (land a.tt b.tt) target) (beq (lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def v8 (nb:Bool) (f target e:ℕ) (ws:List J):Bool :=
 a0z (motive:=fun _=>Bool) false
  (fun a t _=>a0z (motive:=fun _=>Bool)
   (b8 (beq a.tt target) (a0a (motive:=fun _=>Bool) false (beq a.tt e) nb))
   (fun b t2 _=>a0z (motive:=fun _=>Bool)
    (let ab:=land a.tt b.tt;
     let aob:=lor a.tt b.tt;
      b8 (beq a.tt target)
      (b8 (beq b.tt target)
      (b8 (beq ab target)
      (b8 (beq aob target)
       (a0a (motive:=fun _=>Bool) false
        (b8 (beq ab e)
        (b8 (beq aob e)
         (let na:=xor f a.tt;
         let nbw:=xor f b.tt;
          b8 (beq (land na b.tt) target)
          (b8 (beq (lor na b.tt) target)
          (b8 (beq (land a.tt nbw) target)
             (beq (lor a.tt nbw) target))))))
        nb)))))
    (fun c t3 _=>a0z (motive:=fun _=>Bool)
     (let ab:=land a.tt b.tt;
      let aob:=lor a.tt b.tt;
       b8 (beq a.tt target)
       (b8 (beq b.tt target)
       (b8 (beq c.tt target)
       (b8 (beq (land ab c.tt) target)
       (b8 (beq (lor aob c.tt) target)
       (b8 (beq (lor ab c.tt) target)
       (b8 (beq (land aob c.tt) target)
       (b8 (beq (lor (land a.tt c.tt) b.tt) target)
       (b8 (beq (land (lor a.tt c.tt) b.tt) target)
       (b8 (beq (lor (land b.tt c.tt) a.tt) target)
         (beq (land (lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def g1 (ws:List J):ℕ :=
 a0z (motive:=fun _=>ℕ) 0 (fun _ _ ih=>a0b ih) ws
theorem u3 (ws:List J):g1 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change g1 _+1=_+1;rw [ih]
def g6 (e tt zlo zhi zs0 zs1 za0:ℕ) (a b:J) (k:J->Bool):Bool :=
 let x:=lor a.a b.a;
 let y:=land a.b b.b;
 let zc:=lor x y;
 let znc:=xor e zc;
  k ⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
def g7 (e tt zlo zhi zs0 zs1 za0:ℕ) (a b:J) (k:J->Bool):Bool :=
 let x:=land a.a b.a;
 let y:=lor a.b b.b;
 let zc:=lor x y;
 let znc:=xor e zc;
  k ⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
def B1 (k m60 e i ls pz:ℕ) (allowKeep:Bool) (h:ℕ->ℕ->List J->Bool) (ws:List J) :
  List J->List J->Bool :=
 fun rem f =>
  a0z (motive:=fun _=>List J->Bool) (fun _=>false)
   (fun a j ih f =>
    b8
     (a0a (motive:=fun _=>Bool) false
      (let tt:=xor k a.tt;
       a0a (motive:=fun _=>Bool) false
        (let pz0:=a0f pz a.c;
         a0a (motive:=fun _=>Bool) false
          (a0a (motive:=fun _=>Bool) false
           (let baseZ0:=lor (lor (b5 f) (b5 j)) a.a0;
            let zlo:=xor m60 a.lo;
            let zhi:=xor m60 a.hi;
             d8 f j fun r =>
              let nw:J:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
              b8
               (a0a (motive:=fun _=>Bool) false (h tt pz0 (nw::r)) (beq baseZ0 m60))
               (a0a (motive:=fun _=>Bool) false
                (let pza:=a0f pz0 a.c;
                 a0a (motive:=fun _=>Bool) false
                  (a0a (motive:=fun _=>Bool) false (h tt pza (nw::a::r)) (beq (lor baseZ0 a.s0) m60))
                  (beq (land pza e) e))
                allowKeep))
           (q9 k tt ws))
          (beq (land pz0 e) e))
        (y6 ls a.tt tt))
      (beq (lor i a.s1) m60))
     (ih (a::f)))
   rem f
noncomputable def F9 (m60 f e pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pm0 suf0:ℕ) (j k:List J) (h:l8) (tt:ℕ):Bool :=
 let pz0:=a0f pz (lor (land a.a b.nc) (land b.a a.nc));
  a0a (motive:=fun _=>Bool) false
   (let zlo:=land a.lo b.lo;
    let zhi:=land a.hi b.hi;
    let zs1:=xor zlo zhi;
    let zs0:=land zlo zs1;
     a0a (motive:=fun _=>Bool) false
      (a0a (motive:=fun _=>Bool) false
       (let za0:=xor zs1 zs0;
        g6 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d8 k (D4 h) fun m=>d8 j m fun r=>i tt pz0 (nw::r))
       (j4 tt ws))
      (beq (lor (lor pm0 suf0) zs0) m60))
   (beq (land pz0 f) f)
noncomputable def G2 (j m60 f e pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pm0 suf0:ℕ) (k l:List J) (h:l8) (tt:ℕ):Bool :=
 let pz0:=a0f pz (lor (land a.b b.nc) (land b.b a.nc));
  a0a (motive:=fun _=>Bool) false
   (let zlo:=lor a.lo b.lo;
    let zhi:=lor a.hi b.hi;
    let zs1:=xor zlo zhi;
    let zs0:=land zlo zs1;
     a0a (motive:=fun _=>Bool) false
      (a0a (motive:=fun _=>Bool) false
       (let za0:=xor zs1 zs0;
        g7 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d8 l (D4 h) fun m=>d8 k m fun r=>i tt pz0 (nw::r))
       (j5 j tt ws))
      (beq (lor (lor pm0 suf0) zs0) m60))
   (beq (land pz0 f) f)
noncomputable def G3 (m m60 h e ls pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem:l8) (f:List J) (pre0:ℕ):Bool :=
 l8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a _ l ih f pre0 =>
   b8
    (l8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 i ih2 k pm0 =>
      b8 (let tt:=land a.tt b.tt;a0a (motive:=fun _=>Bool) false (F9 m60 h e pz j ws a b pm0 suf0 f k i tt) (h7 ls a.tt b.tt tt))
      (b8 (let tt:=lor a.tt b.tt;a0a (motive:=fun _=>Bool) false (G2 m m60 h e pz j ws a b pm0 suf0 f k i tt) (h7 ls a.tt b.tt tt))
       (ih2 (b::k) (lor pm0 b.s0))))
     l [] pre0)
    (ih (a::f) (lor pre0 a.s0)))
  rem f pre0
noncomputable def D2 (q m60 e f j sz pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J)
  (n:Bool) (a b:J) (pm0 suf0:ℕ) (o p:List J) (l:l8) (tt pz0 zlo zhi:ℕ):Bool :=
 let zs1:=xor zlo zhi;
 let zs0:=land zlo zs1;
 let h:=lor (lor pm0 suf0) zs0;
  let mkC (k:J->List J->Bool):Bool :=
   a0a (motive:=fun _=>Bool) false
    (let za0:=xor zs1 zs0;
     a0a (motive:=fun _=>Bool)
      (g6 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
       d8 p (D4 l) fun m=>d8 o m fun r=>k nw r)
      (g7 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
       d8 p (D4 l) fun m=>d8 o m fun r=>k nw r)
      n)
    (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 q tt ws) n)
  b8 (a0a (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pz0 (nw::r)) (beq h m60))
  (b8
   (a0a (motive:=fun _=>Bool) false
    (let pza:=a0f pz0 a.c;
     a0a (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pza (nw::a::r)) (beq (land pza e) e))
    (beq (lor h a.s0) m60))
  (b8
   (a0a (motive:=fun _=>Bool) false
    (let pzb:=a0f pz0 b.c;
     a0a (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pzb (nw::b::r)) (beq (land pzb e) e))
    (beq (lor h b.s0) m60))
   (a0a (motive:=fun _=>Bool) false
    (let pzab:=a0f (a0f pz0 a.c) b.c;
     a0a (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pzab (nw::a::b::r)) (beq (land pzab e) e))
    (ble (a0b sz) j))))
noncomputable def M7 (l m60 e f h sz ls pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem:l8) (i:List J) (pre0:ℕ):Bool :=
 l8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a _ n ih i pre0 =>
   b8
    (l8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 j ih2 m pm0 =>
      b8
       (let tt:=land a.tt b.tt;
        a0a (motive:=fun _=>Bool) false
         (let pz0:=a0f pz (lor (land a.a b.nc) (land b.a a.nc));
          a0a (motive:=fun _=>Bool) false
           (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
            D2 l m60 e f h sz pz k ws false a b pm0 suf0 i m j tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h7 ls a.tt b.tt tt))
      (b8
       (let tt:=lor a.tt b.tt;
        a0a (motive:=fun _=>Bool) false
         (let pz0:=a0f pz (lor (land a.b b.nc) (land b.b a.nc));
          a0a (motive:=fun _=>Bool) false
           (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
            D2 l m60 e f h sz pz k ws true a b pm0 suf0 i m j tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h7 ls a.tt b.tt tt))
       (ih2 (b::m) (lor pm0 b.s0))))
     n [] pre0)
    (ih (a::i) (lor pre0 a.s0)))
  rem i pre0
noncomputable def B0 (ls:ℕ)
  (j k:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d9->ℕ->Bool)
  (l2:d9):Bool :=
 let inFree (a:J) (e:List J) (rem:d9) (pre1 pre0:ℕ):Bool :=
  d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    b8 (let tt:=land a.tt b.tt;j a b pm1 suf1 pm0 suf0 e h f tt)
    (b8 (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt)
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0))))
   rem [] pre1 pre0
 let inLt (a:J) (e:List J) (rem:d9) (pre1 pre0:ℕ):Bool :=
  d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    b8
     (a0a (motive:=fun _=>Bool)
      (let tt:=lor a.tt b.tt;
       a0a (motive:=fun _=>Bool) (k a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
      (b8 (let tt:=land a.tt b.tt;j a b pm1 suf1 pm0 suf0 e h f tt)
         (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt))
      (beq b.tt ls))
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0)))
   rem [] pre1 pre0
 let inGt (a:J) (e:List J) (rem:d9) (pre1 pre0:ℕ):Bool :=
  d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    b8
     (a0a (motive:=fun _=>Bool)
      (a0a (motive:=fun _=>Bool)
       (let tt:=land a.tt b.tt;
        a0a (motive:=fun _=>Bool) (j a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
       false (ble b.tt ls))
      (let tt:=land a.tt b.tt;j a b pm1 suf1 pm0 suf0 e h f tt)
      (beq b.tt ls))
    (b8 (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt)
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0))))
   rem [] pre1 pre0
 let inLtNE (a:J) (e:List J) (rem:d9) (pre1 pre0:ℕ):Bool :=
  d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    b8
     (let tt:=lor a.tt b.tt;
      a0a (motive:=fun _=>Bool) (k a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0)))
   rem [] pre1 pre0
 let inGtNE (a:J) (e:List J) (rem:d9) (pre1 pre0:ℕ):Bool :=
  d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    b8
     (a0a (motive:=fun _=>Bool)
      (let tt:=land a.tt b.tt;
       a0a (motive:=fun _=>Bool) (j a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
      false (ble b.tt ls))
    (b8 (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt)
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0))))
   rem [] pre1 pre0
 a0a (motive:=fun _=>Bool)
  (d9.rec (motive:=fun _=>Bool) false
   (fun a _ _ i _ =>
    a0a (motive:=fun _=>Bool)
     (d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
      (fun a _ _ i ih e pre1 pre0 =>
       b8
        (a0a (motive:=fun _=>Bool)
         (a0a (motive:=fun _=>Bool)
          (inGt a e i pre1 pre0) (inLt a e i pre1 pre0) (ble a.tt ls))
         (inFree a e i pre1 pre0)
         (beq a.tt ls))
        (ih (a::e) (lor pre1 a.s1) (lor pre0 a.s0)))
      l2 [] 0 0)
     (b8 (inFree a [] i 0 0)
      (d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
       (fun a2 _ _ l ih e pre1 pre0 =>
        b8
         (a0a (motive:=fun _=>Bool)
          (inGtNE a2 e l pre1 pre0) (inLtNE a2 e l pre1 pre0) (ble a2.tt ls))
         (ih (a2::e) (lor pre1 a2.s1) (lor pre0 a2.s0)))
       i [a] a.s1 a.s0))
     (beq a.tt ls))
   l2)
  (d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun a _ _ i ih e pre1 pre0 =>
    b8 (inFree a e i pre1 pre0) (ih (a::e) (lor pre1 a.s1) (lor pre0 a.s0)))
   l2 [] 0 0)
  (beq ls 0)
noncomputable def H1 (q m60 h e p ls pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J) (l2:d9):Bool :=
 let bOneG (l:Bool) (a b:J) (pm1 suf1:ℕ) (i j:List J) (f:d9) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let n:=lor pm1 suf1;
  let o:=lor n zs1;
   b8
    (a0a (motive:=fun _=>Bool) false
     (a0a (motive:=fun _=>Bool) false
      (let zs0:=land zlo zs1;
       let za0:=xor zs1 zs0;
        a0a (motive:=fun _=>Bool)
         (g6 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
          d8 j (e8 f) fun m=>d8 i m fun r=>k tt pz0 (nw::r))
         (g7 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
          d8 j (e8 f) fun m=>d8 i m fun r=>k tt pz0 (nw::r))
         l)
      (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 q tt ws) l))
     (beq o m60))
   (b8
    (a0a (motive:=fun _=>Bool) false
     (let pza:=a0f pz0 a.c;
      a0a (motive:=fun _=>Bool) false
       (let zs0:=land zlo zs1;
        let za0:=xor zs1 zs0;
         a0a (motive:=fun _=>Bool) false
          (a0a (motive:=fun _=>Bool) false
           (a0a (motive:=fun _=>Bool) false
            (a0a (motive:=fun _=>Bool)
             (g6 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d8 j (e8 f) fun m=>d8 i m fun r=>k tt pza (nw::a::r))
             (g7 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d8 j (e8 f) fun m=>d8 i m fun r=>k tt pza (nw::a::r))
             l)
            (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 q tt ws) l))
           (C8 m60 zs0 zs1 za0 a i j f))
          (u7 m60 n zs0 za0 a.s0 a.a0))
       (beq (land pza h) h))
     (beq (lor o a.s1) m60))
   (b8
    (a0a (motive:=fun _=>Bool) false
     (let pzb:=a0f pz0 b.c;
      a0a (motive:=fun _=>Bool) false
       (let zs0:=land zlo zs1;
        let za0:=xor zs1 zs0;
         a0a (motive:=fun _=>Bool) false
          (a0a (motive:=fun _=>Bool) false
           (a0a (motive:=fun _=>Bool) false
            (a0a (motive:=fun _=>Bool)
             (g6 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d8 j (e8 f) fun m=>d8 i m fun r=>k tt pzb (nw::b::r))
             (g7 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d8 j (e8 f) fun m=>d8 i m fun r=>k tt pzb (nw::b::r))
             l)
            (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 q tt ws) l))
           (C8 m60 zs0 zs1 za0 b i j f))
          (u7 m60 n zs0 za0 b.s0 b.a0))
       (beq (land pzb h) h))
     (beq (lor o b.s1) m60))
    (a0a (motive:=fun _=>Bool) false
     (let zs0:=land zlo zs1;
      a0a (motive:=fun _=>Bool) false
       (let pzab:=a0f (a0f pz0 a.c) b.c;
        a0a (motive:=fun _=>Bool) false
         (a0a (motive:=fun _=>Bool) false
          (let za0:=xor zs1 zs0;
           a0a (motive:=fun _=>Bool)
            (g6 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
             d8 j (e8 f) fun m=>d8 i m fun r=>k tt pzab (nw::a::b::r))
            (g7 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
             d8 j (e8 f) fun m=>d8 i m fun r=>k tt pzab (nw::a::b::r))
            l)
          (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 q tt ws) l))
         (beq (land pzab h) h))
       (beq (lor p zs0) m60))
     (beq (lor p zs1) m60))))
 let s (a b:J) (pm1 suf1 _ _:ℕ) (i j:List J) (f:d9) (tt:ℕ):Bool :=
  let pz0:=a0f pz (lor (land a.a b.nc) (land b.a a.nc));
   a0a (motive:=fun _=>Bool) false
    (let zlo:=land a.lo b.lo;
     let zhi:=land a.hi b.hi;
      bOneG false a b pm1 suf1 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 let t (a b:J) (pm1 suf1 _ _:ℕ) (i j:List J) (f:d9) (tt:ℕ):Bool :=
  let pz0:=a0f pz (lor (land a.b b.nc) (land b.b a.nc));
   a0a (motive:=fun _=>Bool) false
    (let zlo:=lor a.lo b.lo;
     let zhi:=lor a.hi b.hi;
      bOneG true a b pm1 suf1 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 B0 ls s t l2
noncomputable def H0 (o m60 h e ls pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J) (l2:d9):Bool :=
 let bOneG (l:Bool) (a b:J) (pm1 suf1 pm0 suf0:ℕ) (i j:List J) (f:d9) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let zs0:=land zlo zs1;
  let base0:=lor (lor pm0 suf0) zs0;
   b8
    (let n:=lor pm1 suf1;
     a0a (motive:=fun _=>Bool) false
      (let za0:=xor zs1 zs0;
       a0a (motive:=fun _=>Bool) false
        (a0a (motive:=fun _=>Bool) false
         (a0a (motive:=fun _=>Bool) false
          (a0a (motive:=fun _=>Bool)
           (g6 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            d8 j (e8 f) fun m=>d8 i m fun r=>k tt pz0 (nw::r))
           (g7 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            d8 j (e8 f) fun m=>d8 i m fun r=>k tt pz0 (nw::r))
           l)
          (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 o tt ws) l))
         (M0 m60 zs0 zs1 za0 i j f))
        (b8 (beq (lor n zs0) m60) (beq (lor n za0) m60)))
      (beq (lor n zs1) m60))
   (b8
    (a0a (motive:=fun _=>Bool) false
     (let pza:=a0f pz0 a.c;
      a0a (motive:=fun _=>Bool) false
       (a0a (motive:=fun _=>Bool) false
        (let za0:=xor zs1 zs0;
         a0a (motive:=fun _=>Bool)
          (g6 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d8 j (e8 f) fun m=>d8 i m fun r=>k tt pza (nw::a::r))
          (g7 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d8 j (e8 f) fun m=>d8 i m fun r=>k tt pza (nw::a::r))
          l)
        (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 o tt ws) l))
       (beq (land pza h) h))
     (beq (lor base0 a.s0) m60))
    (a0a (motive:=fun _=>Bool) false
     (let pzb:=a0f pz0 b.c;
      a0a (motive:=fun _=>Bool) false
       (a0a (motive:=fun _=>Bool) false
        (let za0:=xor zs1 zs0;
         a0a (motive:=fun _=>Bool)
          (g6 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d8 j (e8 f) fun m=>d8 i m fun r=>k tt pzb (nw::b::r))
          (g7 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d8 j (e8 f) fun m=>d8 i m fun r=>k tt pzb (nw::b::r))
          l)
        (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 o tt ws) l))
       (beq (land pzb h) h))
     (beq (lor base0 b.s0) m60)))
 let p (a b:J) (pm1 suf1 pm0 suf0:ℕ) (i j:List J) (f:d9) (tt:ℕ):Bool :=
  let pz0:=a0f pz (lor (land a.a b.nc) (land b.a a.nc));
   a0a (motive:=fun _=>Bool) false
    (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
     bOneG false a b pm1 suf1 pm0 suf0 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 let q (a b:J) (pm1 suf1 pm0 suf0:ℕ) (i j:List J) (f:d9) (tt:ℕ):Bool :=
  let pz0:=a0f pz (lor (land a.b b.nc) (land b.b a.nc));
   a0a (motive:=fun _=>Bool) false
    (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
     bOneG true a b pm1 suf1 pm0 suf0 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 B0 ls p q l2
noncomputable def H2 (s m60 e h ls pz:ℕ) (chkS4:Bool) (i:ℕ->ℕ->List J->Bool) (ws:List J) (l2:d9):Bool :=
 let bOneG (o:Bool) (a b:J) (pm1 suf1:ℕ) (l n:List J) (f:d9) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let j:=lor (lor pm1 suf1) zs1;
   let mkC (k:J->List J->Bool):Bool :=
    a0a (motive:=fun _=>Bool) false
     (let zs0:=land zlo zs1;
      let za0:=xor zs1 zs0;
       a0a (motive:=fun _=>Bool)
        (g6 h tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d8 n (e8 f) fun m=>d8 l m fun r=>k nw r)
        (g7 h tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d8 n (e8 f) fun m=>d8 l m fun r=>k nw r)
        o)
     (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 s tt ws) o)
   b8 (a0a (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pz0 (nw::r)) (beq j m60))
   (b8
    (a0a (motive:=fun _=>Bool) false
     (let pza:=a0f pz0 a.c;
      a0a (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pza (nw::a::r)) (beq (land pza e) e))
     (beq (lor j a.s1) m60))
   (b8
    (a0a (motive:=fun _=>Bool) false
     (let pzb:=a0f pz0 b.c;
      a0a (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pzb (nw::b::r)) (beq (land pzb e) e))
     (beq (lor j b.s1) m60))
    (let pzab:=a0f (a0f pz0 a.c) b.c;
     a0a (motive:=fun _=>Bool) false
      (mkC fun nw r =>
       a0a (motive:=fun _=>Bool)
        (i tt pzab (nw::a::b::r))
        (a0a (motive:=fun _=>Bool) false (i tt pzab (nw::a::b::r)) (p4 m60 (nw::a::b::r)))
        chkS4)
      (beq (land pzab e) e))))
 let p (a b:J) (pm1 suf1 _ _:ℕ) (l n:List J) (f:d9) (tt:ℕ):Bool :=
  let pz0:=a0f pz (lor (land a.a b.nc) (land b.a a.nc));
   a0a (motive:=fun _=>Bool) false
    (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
     bOneG false a b pm1 suf1 l n f tt pz0 zlo zhi)
    (beq (land pz0 e) e)
 let q (a b:J) (pm1 suf1 _ _:ℕ) (l n:List J) (f:d9) (tt:ℕ):Bool :=
  let pz0:=a0f pz (lor (land a.b b.nc) (land b.b a.nc));
   a0a (motive:=fun _=>Bool) false
    (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
     bOneG true a b pm1 suf1 l n f tt pz0 zlo zhi)
    (beq (land pz0 e) e)
 B0 ls p q l2
noncomputable def N0 (k target m60 i f nk:ℕ)
  (h:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool :=
 let sz:=g1 ws;
  let e:=a0b nk;
   b8 (r6 target ws)
    (a0a (motive:=fun _=>Bool) false
     (N7 ws fun j l0 =>
      a0a (motive:=fun _=>Bool) false
       (a0a (motive:=fun _=>Bool)
        (M7 k m60 i f e sz ls pz h ws l0 [] 0)
        (G3 k m60 i f ls pz h ws l0 [] 0)
        (beq sz (a0b e)))
       (beq j m60))
     (ble sz (a0b e)))
noncomputable def N3 (j target m60 i h nk:ℕ)
  (k next1:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool :=
 let sz:=g1 ws;
  let f:=a0b nk;
   b8 (r6 target ws)
    (a0a (motive:=fun _=>Bool) false
     (a0a (motive:=fun _=>Bool)
      (a0a (motive:=fun _=>Bool)
       (a0a (motive:=fun _=>Bool)
        (N8 ws fun e l2 =>
         b8 (H2 j m60 i h ls pz (beq (a0b (a0b sz)) f) next1 ws l2)
           (B1 j m60 i e ls pz true k ws ws []))
        (N8 ws fun e l2 =>
         b8 (H1 j m60 i h e ls pz next1 ws l2)
           (B1 j m60 i e ls pz true k ws ws []))
        (beq (a0b sz) f))
       (N8 ws fun e l2 =>
        b8 (H0 j m60 i h ls pz next1 ws l2)
          (B1 j m60 i e ls pz false k ws ws []))
       (beq sz f))
      (N7 ws fun e l0 =>
       a0a (motive:=fun _=>Bool) false
        (G3 j m60 i h ls pz k ws l0 [] 0)
        (beq e m60))
      (beq sz (a0b f)))
     (ble sz (a0b f)))
noncomputable def t9 (i target f m60 h:ℕ) :
  ℕ->(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool) :=
 let e:=shiftRight h 5;
  Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
   (fun _ _ ws=>r6 target ws,fun _ _ ws=>r6 target ws)
   (fun k ih =>
    Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
     (fun _ _ ws=>r8 false target f ws,fun _ _ ws=>r8 true target f ws)
     (fun k1 _ =>
      Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
       (fun _ _ ws=>v8 false i target f ws,fun _ _ ws=>v8 true i target f ws)
       (fun k2 _ =>
        Prod.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
         (fun ih0 ih1 =>
          (N0 i target m60 h e (a0b (a0b k2)) ih0,
           N3 i target m60 h e (a0b (a0b k2)) ih0 ih1))
         ih)
       k1)
     k)
noncomputable def i7 (h target e m60 f:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List J):Bool :=
 if nb then (t9 h target e m60 f k).2 ls pz ws
 else (t9 h target e m60 f k).1 ls pz ws
theorem L8 (f target h m60 e k:ℕ) :
  t9 f target h m60 e (k+3) =
   (N0 f target m60 e (shiftRight e 5) (k+2)
    (t9 f target h m60 e (k+2)).1,
    N3 f target m60 e (shiftRight e 5) (k+2)
    (t9 f target h m60 e (k+2)).1
    (t9 f target h m60 e (k+2)).2):=by
 rfl
def y5 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List J):List h8 :=
 if chkT then (if beq (b7 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if p4 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
def j0 (l m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J)
  (a b:J) (sa sb pmCut:ℕ) (r k:List J) (h:Bool):List h8 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !h7 ls a.tt b.tt tt then [] else
 let pz0:=if h then a0f pz (lor (land a.b b.nc) (land b.b a.nc))
       else a0f pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land pz0 f) f then [] else
 if !(if h then j5 l tt ws else j4 tt ws) then [] else
 let x:=if h then land a.a b.a else lor a.a b.a
 let y:=if h then lor a.b b.b else land a.b b.b
 let zc:=lor x y
 let j:=shiftRight f 5
 let znc:=xor j zc
 let zlo:=if h then lor a.lo b.lo else land a.lo b.lo
 let zhi:=if h then lor a.hi b.hi else land a.hi b.hi
 let zs1:=xor zlo zhi
 let zs0:=land zlo zs1
 let za0:=xor zs1 zs0
 let nw:J:=⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
 let other:=lor pmCut (b7 d k)
 let i:=lor other (if d then zs1 else zs0)
 (if ble (a0f sz 1) e&&beq i m60 &&
   (!(d&&beq sz e)||(beq (lor other zs0) m60||beq (lor other za0) m60))
  then y5 m60 false (d&&beq sz e) tt pz0 (nw::r) else []) ++
 (let pza:=a0f pz0 a.c
  if ble sz e&&beq (land pza f) f &&
   ((d&&beq sz e)||beq (lor i sa) m60) &&
   (!(d&&beq (a0b sz) e)||u7 m60 other zs0 za0 a.s0 a.a0)
  then y5 m60 (d&&beq sz e) (d&&beq (a0b sz) e) tt pza (nw::a::r) else []) ++
 (let pzb:=a0f pz0 b.c
  if ble sz e&&beq (land pzb f) f &&
   ((d&&beq sz e)||beq (lor i sb) m60) &&
   (!(d&&beq (a0b sz) e)||u7 m60 other zs0 za0 b.s0 b.a0)
  then y5 m60 (d&&beq sz e) (d&&beq (a0b sz) e) tt pzb (nw::b::r) else []) ++
 (let pzab:=a0f (a0f pz0 a.c) b.c
  if ble (a0b sz) e&&beq (land pzab f) f
  then y5 m60 (d&&beq (a0b sz) e) (d&&beq (a0b (a0b sz)) e) tt pzab (nw::a::b::r) else [])
def j1 (i m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J) (a:J) (sa:ℕ) (j:List J) :
  List J->List J->ℕ->List h8
 | [],_,_=>[]
 | b::h,k,pmCut =>
  let sb:=e4 d b
  let r:=g5 j k h
  j0 i m60 f d e sz ls pz ws a b sa sb pmCut r h false ++
  j0 i m60 f d e sz ls pz ws a b sa sb pmCut r h true ++
  j1 i m60 f d e sz ls pz ws a sa j h (b::k) (lor pmCut sb)
def i0 (h m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List h8
 | [],_,_=>[]
 | a::rest,i,preCut =>
  let sa:=e4 d a
  j1 h m60 f d e sz ls pz ws a sa i rest [] preCut ++
  i0 h m60 f d e sz ls pz ws rest (a::i) (lor preCut sa)
def D1 (i m60 e:ℕ) (f sz ls pz:ℕ) (ws:List J) (a:J) (h:ℕ) (r j:List J):List h8 :=
 let tt:=xor i a.tt
 if !y6 ls a.tt tt then [] else
 let pz0:=a0f pz a.c
 if !beq (land pz0 e) e then [] else
 if !q9 i tt ws then [] else
 let zlo:=xor m60 a.lo
 let zhi:=xor m60 a.hi
 let nw:J:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor h (b7 false j)) a.a0
 (if ble sz f&&beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=a0f pz0 a.c
  if ble (a0b sz) f&&beq (land pza e) e&&beq (lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def r9 (i m60 h:ℕ) (f sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List h8
 | [],_,_=>[]
 | a::post,j,e =>
  D1 i m60 h f sz ls pz ws a e (j.reverse++post) post ++
  r9 i m60 h f sz ls pz ws post (a::j) (lor e a.s0)
def k5 (h m60 f nk:ℕ) (p:Bool×h8):List (Bool×h8) :=
 let sz:=g1 p.2.ws
 let e:=a0b nk
 if !p.1||beq sz (a0b e) then
  if beq (b7 false p.2.ws) m60 then
   (i0 h m60 f false e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (i0 h m60 f true e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (r9 h m60 f e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma j7 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
lemma j8 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List J) (f:h8->Bool) :
  (y5 m60 chkT chkS ls pz c).any f =
   if chkT then (beq (b7 false c) m60&&f ⟨ls,pz,c⟩)
   else if chkS then (p4 m60 c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold y5;cases chkT <;> cases chkS <;> cases beq (b7 false c) m60 <;> cases p4 m60 c <;> simp
lemma L1 (nw a b:J) (f h e:List J) :
  b7 false (nw::a::b::g5 f h e) =
   lor (b5 (f.reverse++a::(h.reverse++b::e))) nw.s0:=by
 simp only [g5,l5,m0,x7,V2,e4,d7,g9];apply ar;intro r;simp only [aq]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;> cases b.s0.testBit r <;>
 cases (b7 false f).testBit r <;> cases (b7 false h).testBit r <;> cases (b7 false e).testBit r <;> rfl
lemma x4 (nw a:J) (f h e:List J) :
  b7 false (nw::a::g5 f h e) =
   lor (lor (lor (lor (b5 f) (b5 h)) (b5 e)) nw.s0) a.s0:=by
 simp only [g5,l5,m0,x7,V2,e4,d7,g9];apply ar;intro r;simp only [aq]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;>
 cases (b7 false f).testBit r <;> cases (b7 false h).testBit r <;> cases (b7 false e).testBit r <;> rfl
theorem Tl (p m60 f e ls pz:ℕ) (m:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pm0:ℕ) (n o i:List J) :
  (a0a (motive:=fun _=>Bool) false
   (F9 m60 f (shiftRight f 5) pz m ws a b pm0 (b5 i) n o (p5 i) (land a.tt b.tt))
   (h7 ls a.tt b.tt (land a.tt b.tt))) =
  (j0 p m60 f false e (a0b e) ls pz ws a b a.s0 b.s0 pm0 (g5 n o i) i false).any
   (fun s=>m s.ls s.pz s.ws):=by
 unfold F9 g6 j0 g5;simp only [a7,d7,j3,U6,l5,j8,aj,ac,↓reduceIte];have l:ble (a0f (a0b e) 1) e=true:=a0h.mpr (by change e.succ - 1 <= e;omega)
 have k:ble (a0b e) e=false:=by
  cases h:ble (a0b e) e
  . rfl
  . have:=a0h.mp h;omega
 have j:ble (a0b (a0b e)) e=false:=by
  cases h:ble (a0b (a0b e)) e
  . rfl
  . have:=a0h.mp h;omega
 cases h7 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only [↓reduceIte,ag,ac]
   cases beq (land (a0f pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
   . simp
   . simp only [↓reduceIte,ag,ac]
     cases j4 (land a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,ag,ac,l,k,j,
        ai,aj,ah,ak,al,an,
        ao,a0q,a1s,j7,j8]
       cases beq (lor (lor pm0 (b7 false i)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) m60 <;> simp
theorem Ts (m m60 f e ls pz:ℕ) (n:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pm0:ℕ) (o p i:List J) :
  (a0a (motive:=fun _=>Bool) false
   (G2 m m60 f (shiftRight f 5) pz n ws a b pm0 (b5 i) o p (p5 i) (lor a.tt b.tt))
   (h7 ls a.tt b.tt (lor a.tt b.tt))) =
  (j0 m m60 f false e (a0b e) ls pz ws a b a.s0 b.s0 pm0 (g5 o p i) i true).any
   (fun s=>n s.ls s.pz s.ws):=by
 unfold G2 g7 j0 g5;simp only [a7,d7,j3,U6,l5,j8,aj,ac,↓reduceIte];have l:ble (a0f (a0b e) 1) e=true:=a0h.mpr (by change e.succ - 1 <= e;omega)
 have k:ble (a0b e) e=false:=by
  cases h:ble (a0b e) e
  . rfl
  . have:=a0h.mp h;omega
 have j:ble (a0b (a0b e)) e=false:=by
  cases h:ble (a0b (a0b e)) e
  . rfl
  . have:=a0h.mp h;omega
 cases h7 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only [↓reduceIte,ag,ac]
   cases beq (land (a0f pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
   . simp
   . simp only [↓reduceIte,ag,ac]
     cases j5 m (lor a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,ag,ac,l,k,j,
        ai,aj,ah,ak,al,an,
        ao,a0q,a1s,j7,j8]
       cases beq (lor (lor pm0 (b7 false i)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m60 <;> simp
theorem L9 (k m60 e f ls pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J) :
  ∀ rem i pre0,
   G3 k m60 e (shiftRight e 5) ls pz h ws (p5 rem) i pre0 =
    (i0 k m60 e false f (a0b f) ls pz ws rem i pre0).any (fun s=>h s.ls s.pz s.ws):=by
 have m:∀ a i rem l pm0,
   l8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
    (fun b suf0 j ih2 l pm0 =>
     b8 (e2 (land a.tt b.tt) fun tt=>a0a (motive:=fun _=>Bool) false (F9 m60 e (shiftRight e 5) pz h ws a b pm0 suf0 i l j tt) (h7 ls a.tt b.tt tt))
     (b8 (e2 (lor a.tt b.tt) fun tt=>a0a (motive:=fun _=>Bool) false (G2 k m60 e (shiftRight e 5) pz h ws a b pm0 suf0 i l j tt) (h7 ls a.tt b.tt tt))
      (ih2 (b::l) (lor pm0 b.s0))))
    (p5 rem) l pm0 =
   (j1 k m60 e false f (a0b f) ls pz ws a a.s0 i rem l pm0).any (fun s=>h s.ls s.pz s.ws):=by
  intro a i rem;induction rem with
  | nil=>intro _ _;rfl
  | cons b j ih =>
   intro l pm0
   change b8 (e2 (land a.tt b.tt) fun tt=>a0a false (F9 m60 e (shiftRight e 5) pz h ws a b pm0 (b5 j) i l (p5 j) tt) (h7 ls a.tt b.tt tt))
    (b8 (e2 (lor a.tt b.tt) fun tt=>a0a false (G2 k m60 e (shiftRight e 5) pz h ws a b pm0 (b5 j) i l (p5 j) tt) (h7 ls a.tt b.tt tt))
     _)=_
   rw [d6,d6,ih];simp only [j1,e4,ao];rw [Bool.or_assoc];congr 1
   . rw [a7];simpa only [g5,a0s] using Tl k m60 e f ls pz h ws a b pm0 i l j
   . congr 1;rw [a7];simpa only [g5,a0s] using Ts k m60 e f ls pz h ws a b pm0 i l j
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a n ih =>
  intro i pre0
  conv_lhs=>unfold G3
  change b8 _ (G3 k m60 e (shiftRight e 5) ls pz h ws (p5 n) (a::i) (lor pre0 a.s0))=_;rw [d6,ih];simp only [i0,e4,ao];congr 1;exact m a i n [] pre0
theorem Dr (j m60 e f sz ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (r:sz <= f) :
  ∀ rem k pre0,
   M7 j m60 e (shiftRight e 5) f sz ls pz m ws (p5 rem) k pre0 =
    (i0 j m60 e false f sz ls pz ws rem k pre0).any (fun s=>m s.ls s.pz s.ws):=by
 have q:ble (a0f sz 1) f=true:=a0h.mpr (by change sz - 1 <= f;omega);have p:ble sz f=true:=a0h.mpr r
 have o:∀ (i:Bool) (a b:J) (pm0:ℕ) (k l h:List J),
   (a0a (motive:=fun _=>Bool) false
    (e2 (a0f pz (if i then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
     a0a (motive:=fun _=>Bool) false
      (e2 (if i then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
       e2 (if i then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
        D2 j m60 e (shiftRight e 5) f sz pz m ws i a b pm0 (b5 h) k l (p5 h)
         (if i then lor a.tt b.tt else land a.tt b.tt) pz0 zlo zhi)
      (beq (land pz0 e) e))
    (h7 ls a.tt b.tt (if i then lor a.tt b.tt else land a.tt b.tt))) =
   (j0 j m60 e false f sz ls pz ws a b a.s0 b.s0 pm0 (g5 k l h) h i).any (fun s=>m s.ls s.pz s.ws):=by
  intro i a b pm0 k l h;unfold D2 g6 g7 j0 g5
  simp only [a7,d7,j3,d6,U6,l5,q,p,
   aj,ai,ah,ak,al,an]
  cases i <;> simp only [↓reduceIte,ac]
  . cases h7 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only [↓reduceIte,ag,ac]
      cases beq (land (a0f pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
      . simp
      . simp only [↓reduceIte,ag,ac]
        cases j4 (land a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,ag,ac,ao,j7,j8,Bool.or_assoc];have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,a2r];congr 1;congr 1
          . rw [a2s]
          . congr 1
            . rw [a2s]
  . cases h7 ls a.tt b.tt (lor a.tt b.tt)
    . simp
    . simp only [↓reduceIte,ag,ac]
      cases beq (land (a0f pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
      . simp
      . simp only [↓reduceIte,ag,ac]
        cases j5 j (lor a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,ag,ac,ao,j7,j8,Bool.or_assoc];have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,a2r];congr 1;congr 1
          . rw [a2s]
          . congr 1
            . rw [a2s]
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a n ih =>
  intro k pre0
  conv_lhs=>unfold M7
  change b8 _ (M7 j m60 e (shiftRight e 5) f sz ls pz m ws (p5 n) (a::k) (lor pre0 a.s0))=_;rw [d6,ih];simp only [i0,e4,ao];congr 1;clear ih
  have t:∀ rem2 l pm0,
    l8.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 h ih2 l pm0 =>
      b8
       (e2 (land a.tt b.tt) fun tt =>
        a0a (motive:=fun _=>Bool) false
         (e2 (a0f pz (lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
          a0a (motive:=fun _=>Bool) false
           (e2 (land a.lo b.lo) fun zlo=>e2 (land a.hi b.hi) fun zhi =>
            D2 j m60 e (shiftRight e 5) f sz pz m ws false a b pm0 suf0 k l h tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h7 ls a.tt b.tt tt))
      (b8
       (e2 (lor a.tt b.tt) fun tt =>
        a0a (motive:=fun _=>Bool) false
         (e2 (a0f pz (lor (land a.b b.nc) (land b.b a.nc))) fun pz0 =>
          a0a (motive:=fun _=>Bool) false
           (e2 (lor a.lo b.lo) fun zlo=>e2 (lor a.hi b.hi) fun zhi =>
            D2 j m60 e (shiftRight e 5) f sz pz m ws true a b pm0 suf0 k l h tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h7 ls a.tt b.tt tt))
       (ih2 (b::l) (lor pm0 b.s0))))
     (p5 rem2) l pm0 =
    (j1 j m60 e false f sz ls pz ws a a.s0 k rem2 l pm0).any (fun s=>m s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b h ih2 =>
    intro l pm0;change b8 (e2 (land a.tt b.tt) _) (b8 (e2 (lor a.tt b.tt) _) _)=_;rw [d6,d6,ih2];simp only [j1,e4,ao,a0s];congr 1
    . rw [a7];have hF:=o false a b pm0 k l h;simp only [ac,↓reduceIte,g5,a0s] at hF;exact hF
    . congr 1;rw [a7];have hT:=o true a b pm0 k l h;simp only [ac,↓reduceIte,g5,a0s] at hT;exact hT
  exact t n [] pre0
theorem V5 (j m60 e k f sz ls pz:ℕ) (allowKeep:Bool)
  (l:ℕ->ℕ->List J->Bool) (ws:List J)
  (r:sz <= f) (t:allowKeep=ble (a0b sz) f) :
  ∀ rem i,
   B1 j m60 e k ls pz allowKeep l ws rem i=true ->
    (r9 j m60 e f sz ls pz ws rem i (b5 i)).any (fun s=>l s.ls s.pz s.ws)=true:=by
 have o:ble sz f=true:=a0h.mpr r;intro rem;induction rem with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro i h;change b8 _ (B1 j m60 e k ls pz allowKeep l ws m (a::i))=true at h;rw [d6,ad] at h;simp only [r9,ao,ad];rcases h with h1 | h2
  . left;unfold D1;simp only [a7,d7,j3,d6,l5] at h1
    by_cases hw:beq (lor k a.s1) m60=true
    . simp only [hw,↓reduceIte,a7,d7] at h1
      by_cases hp:y6 ls a.tt (xor j a.tt)=true
      . simp only [hp,↓reduceIte,a7,d7] at h1
        by_cases hg:beq (land (a0f pz a.c) e) e=true
        . simp only [hg,↓reduceIte,a7,d7] at h1
          by_cases hf:q9 j (xor j a.tt) ws=true
          . simp only [hf,↓reduceIte,a7,d7,j3,d6,l5,ad] at h1
            simp only [hp,hg,hf,ag,ac,↓reduceIte,ao,
             j7,List.any_cons,a0q,a1s,o,ai,
             <- t,l5,ad]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (b7 false i) (b7 false m)) a.a0) m60=true
              . simp only [hb,↓reduceIte] at hd;exact ae.mpr ⟨hb,hd⟩
              . simp only [hb,↓reduceIte] at hd;cases hd
            . right
              by_cases ha:allowKeep=true
              . simp only [ha,↓reduceIte,a7,d7] at hk
                by_cases n:beq (land (a0f (a0f pz a.c) a.c) e) e=true
                . simp only [n,↓reduceIte,a7,d7] at hk
                  by_cases p:beq (lor (lor (lor (b7 false i) (b7 false m)) a.a0) a.s0) m60=true
                  . simp only [p,↓reduceIte] at hk;exact ae.mpr ⟨ae.mpr ⟨ae.mpr ⟨ha,n⟩,p⟩,hk⟩
                  . simp only [p,↓reduceIte] at hk;cases hk
                . simp only [n,↓reduceIte] at hk;cases hk
              . simp only [ha,↓reduceIte] at hk;cases hk
          . simp only [hf,↓reduceIte] at h1;cases h1
        . simp only [hg,↓reduceIte] at h1;cases h1
      . simp only [hp,↓reduceIte] at h1;cases h1
    . simp only [hw,↓reduceIte] at h1;cases h1
  . right
    have q:b5 (a::i)=lor (b5 i) a.s0:=by
     change a.s0|||b5 i=b5 i|||a.s0;exact a0o _ _
    rw [<- q];exact ih (a::i) h2
noncomputable abbrev S3 (h j:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d9->ℕ->Bool) (a:J) (i:List J) (l:d9) (e:List J) (pm1 pm0:ℕ):Bool :=
 d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   b8 (e2 (land a.tt b.tt) fun tt=>h a b pm1 suf1 pm0 suf0 i e f tt)
   (b8 (e2 (lor a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0)))) l e pm1 pm0
noncomputable abbrev Bw (ls:ℕ) (j h:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d9->ℕ->Bool) (a:J) (i:List J) (l:d9) (e:List J) (pm1 pm0:ℕ):Bool :=
 d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   b8 (a0a (motive:=fun _=>Bool)
    (e2 (lor a.tt b.tt) fun tt=>a0a (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls))
    (b8 (e2 (land a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (e2 (lor a.tt b.tt) fun tt=>h a b pm1 suf1 pm0 suf0 i e f tt))
    (beq b.tt ls)) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0))) l e pm1 pm0
noncomputable abbrev Bv (ls:ℕ) (h j:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d9->ℕ->Bool) (a:J) (i:List J) (l:d9) (e:List J) (pm1 pm0:ℕ):Bool :=
 d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   b8 (a0a (motive:=fun _=>Bool)
    (a0a (motive:=fun _=>Bool) (e2 (land a.tt b.tt) fun tt=>a0a (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls)) false (ble b.tt ls))
    (e2 (land a.tt b.tt) fun tt=>h a b pm1 suf1 pm0 suf0 i e f tt) (beq b.tt ls))
   (b8 (e2 (lor a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0)))) l e pm1 pm0
noncomputable abbrev X9 (ls:ℕ) (h:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d9->ℕ->Bool) (a:J) (i:List J) (l:d9) (e:List J) (pm1 pm0:ℕ):Bool :=
 d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   b8 (e2 (lor a.tt b.tt) fun tt=>a0a (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls))
   (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0))) l e pm1 pm0
noncomputable abbrev X8 (ls:ℕ) (h j:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d9->ℕ->Bool) (a:J) (i:List J) (l:d9) (e:List J) (pm1 pm0:ℕ):Bool :=
 d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   b8 (a0a (motive:=fun _=>Bool) (e2 (land a.tt b.tt) fun tt=>a0a (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls)) false (ble b.tt ls))
   (b8 (e2 (lor a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0)))) l e pm1 pm0
noncomputable abbrev Lm (f i:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d9->ℕ->Bool) (l:d9) (e:List J) (pre1 pre0:ℕ):Bool :=
 d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ h ih e pre1 pre0=>b8 (S3 f i a e h [] pre1 pre0) (ih (a::e) (lor pre1 a.s1) (lor pre0 a.s0))) l e pre1 pre0
noncomputable abbrev Ln (ls:ℕ) (e i:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d9->ℕ->Bool) (l:d9) (f:List J) (pre1 pre0:ℕ):Bool :=
 d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ h ih f pre1 pre0 =>
   b8 (a0a (motive:=fun _=>Bool)
    (a0a (motive:=fun _=>Bool) (Bv ls e i a f h [] pre1 pre0) (Bw ls e i a f h [] pre1 pre0) (ble a.tt ls))
    (S3 e i a f h [] pre1 pre0) (beq a.tt ls)) (ih (a::f) (lor pre1 a.s1) (lor pre0 a.s0))) l f pre1 pre0
noncomputable abbrev Lo (ls:ℕ) (i h:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d9->ℕ->Bool) (l:d9) (f:List J) (pre1 pre0:ℕ):Bool :=
 d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a2 _ _ e ih f pre1 pre0 =>
   b8 (a0a (motive:=fun _=>Bool) (X8 ls i h a2 f e [] pre1 pre0) (X9 ls h a2 f e [] pre1 pre0) (ble a2.tt ls))
   (ih (a2::f) (lor pre1 a2.s1) (lor pre0 a2.s0))) l f pre1 pre0
theorem V4 (z m60 p l sz ls pz:ℕ) (t:ℕ->ℕ->List J->Bool) (ws:List J)
  (q v:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d9->ℕ->Bool)
  (z2:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   h7 ls a.tt b.tt (land a.tt b.tt)=true ->
   q a b (lor (a9 e) (a9 f)) (a9 i) (lor (b5 e) (b5 f)) (b5 i) e f (e5 i) (land a.tt b.tt)=true ->
   (j0 z m60 p true l sz ls pz ws a b a.s1 b.s1 (lor (a9 e) (a9 f)) (g5 e f i) i false).any (fun s=>t s.ls s.pz s.ws)=true)
  (zg:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   h7 ls a.tt b.tt (lor a.tt b.tt)=true ->
   v a b (lor (a9 e) (a9 f)) (a9 i) (lor (b5 e) (b5 f)) (b5 i) e f (e5 i) (lor a.tt b.tt)=true ->
   (j0 z m60 p true l sz ls pz ws a b a.s1 b.s1 (lor (a9 e) (a9 f)) (g5 e f i) i true).any (fun s=>t s.ls s.pz s.ws)=true) :
  B0 ls q v (e5 ws)=true ->
   (i0 z m60 p true l sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true:=by
 have n:∀ (x:J) (xs:List J),lor (a9 xs) x.s1=a9 (x::xs):=fun x xs=>by
  change a9 xs|||x.s1=x.s1|||a9 xs;exact a0o _ _
 have u:∀ (x:J) (xs:List J),lor (b5 xs) x.s0=b5 (x::xs):=fun x xs=>by
  change b5 xs|||x.s0=x.s0|||b5 xs;exact a0o _ _
 have k:∀ (e f:List J) (b:J),lor (lor (a9 e) (a9 f)) b.s1=lor (a9 e) (a9 (b::f)):=fun e f b=>by
  change (a9 e|||a9 f)|||b.s1=a9 e|||(b.s1|||a9 f);rw [a1b,a0o (a9 f) b.s1]
 have r:∀ (e f:List J) (b:J),lor (lor (b5 e) (b5 f)) b.s0=lor (b5 e) (b5 (b::f)):=fun e f b=>by
  change (b5 e|||b5 f)|||b.s0=b5 e|||(b.s0|||b5 f);rw [a1b,a0o (b5 f) b.s0]
 have j:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra zs;have:=a0h.mpr (a1i zs);rw [this] at h;cases h
 unfold B0;dsimp only
 have ze:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   (ls=0\/a.tt=ls) ->
   S3 q v a e (e5 rem) f (lor (a9 e) (a9 f)) (lor (b5 e) (b5 f))=true ->
   (j1 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a9 e) (a9 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f m zm h
   change b8 (e2 (land a.tt b.tt) fun tt=>q a b (lor (a9 e) (a9 f)) (a9 i) (lor (b5 e) (b5 f)) (b5 i) e f (e5 i) tt)
    (b8 (e2 (lor a.tt b.tt) fun tt=>v a b (lor (a9 e) (a9 f)) (a9 i) (lor (b5 e) (b5 f)) (b5 i) e f (e5 i) tt) _)=true at h
   rw [d6,d6,a7,a7,ad,ad] at h;simp only [j1,e4,d7,ao,ad];rcases h with h1 | h2 | h3
   . left;left;exact z2 a b e f i m (m5 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zg a b e f i m (m5 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw [k,r] at h3;rw [k];exact ih (b::f) (by simpa [a0t,a0s] using m) zm h3
 have zt:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   Bw ls q v a e (e5 rem) f (lor (a9 e) (a9 f)) (lor (b5 e) (b5 f))=true ->
   (j1 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a9 e) (a9 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f m h;change b8 _ _=true at h;rw [d6,ad] at h;simp only [j1,e4,d7,ao,ad];rcases h with h1 | h2
   . simp only [d6,a7,d7] at h1
     by_cases zb:beq b.tt ls=true
     . simp only [zb,↓reduceIte,a7,ad] at h1;have zq:b.tt=ls:=a0e.mp zb;rcases h1 with ha1 | ho1
       . left;left;exact z2 a b e f i m (m5 _ _ _ _ |>.mpr (a0c (a0c (a0d zq)))) ha1
       . left;right;exact zg a b e f i m (m5 _ _ _ _ |>.mpr (a0c (a0c (a0d zq)))) ho1
     . simp only [zb,ac,↓reduceIte,a7,d7] at h1
       cases o:ble (lor a.tt b.tt) ls
       . simp only [o,ac,↓reduceIte,a7,d7] at h1;left;right;exact zg a b e f i m (m5 _ _ _ _ |>.mpr (a0c (a0c (a0c (j _ _ o))))) h1
       . simp only [o,↓reduceIte] at h1;cases h1
   . right;rw [k,r] at h2;rw [k];exact ih (b::f) (by simpa [a0t,a0s] using m) h2
 have zu:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls < a.tt ->
   Bv ls q v a e (e5 rem) f (lor (a9 e) (a9 f)) (lor (b5 e) (b5 f))=true ->
   (j1 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a9 e) (a9 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f m zi h;change b8 _ (b8 _ _)=true at h;rw [d6,d6,ad,ad] at h;simp only [j1,e4,d7,ao,ad];rcases h with h1 | h2 | h3
   . left;left;simp only [d6,a7,d7] at h1
     by_cases zb:beq b.tt ls=true
     . simp only [zb,↓reduceIte,a7] at h1;exact z2 a b e f i m (m5 _ _ _ _ |>.mpr (a0c (a0c (a0d (a0e.mp zb))))) h1
     . simp only [zb,ac,↓reduceIte,a7,d7] at h1
       cases zj:ble b.tt ls
       . simp only [zj,ac,↓reduceIte] at h1
         cases zc:ble (land a.tt b.tt) ls
         . simp only [zc,ac,↓reduceIte] at h1;exact z2 a b e f i m (m5 _ _ _ _ |>.mpr (a0c (a0c (a0c (j _ _ zc))))) h1
         . simp only [zc,↓reduceIte] at h1;cases h1
       . simp only [zj,↓reduceIte] at h1;cases h1
   . left;right;rw [a7] at h2;have z1:ls < lor a.tt b.tt:=lt_of_lt_of_le zi (V1 a.tt b.tt);exact zg a b e f i m (m5 _ _ _ _ |>.mpr (a0c (a0c (a0c z1)))) h2
   . right;rw [k,r] at h3;rw [k];exact ih (b::f) (by simpa [a0t,a0s] using m) zi h3
 have zo:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   X9 ls v a e (e5 rem) f (lor (a9 e) (a9 f)) (lor (b5 e) (b5 f))=true ->
   (j1 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a9 e) (a9 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f m h;change b8 _ _=true at h;rw [d6,ad] at h;simp only [j1,e4,d7,ao,ad];rcases h with h1 | h2
   . simp only [d6,a7,d7] at h1
     cases o:ble (lor a.tt b.tt) ls
     . simp only [o,ac,↓reduceIte,a7,d7] at h1;left;right;exact zg a b e f i m (m5 _ _ _ _ |>.mpr (a0c (a0c (a0c (j _ _ o))))) h1
     . simp only [o,↓reduceIte] at h1;cases h1
   . right;rw [k,r] at h2;rw [k];exact ih (b::f) (by simpa [a0t,a0s] using m) h2
 have zp:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls < a.tt ->
   X8 ls q v a e (e5 rem) f (lor (a9 e) (a9 f)) (lor (b5 e) (b5 f))=true ->
   (j1 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (a9 e) (a9 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f m zi h;change b8 _ (b8 _ _)=true at h;rw [d6,d6,ad,ad] at h;simp only [j1,e4,d7,ao,ad];rcases h with h1 | h2 | h3
   . left;left;simp only [d6,a7,d7] at h1
     cases zj:ble b.tt ls
     . simp only [zj,ac,↓reduceIte,a7,d7] at h1
       cases zc:ble (land a.tt b.tt) ls
       . simp only [zc,ac,↓reduceIte] at h1;exact z2 a b e f i m (m5 _ _ _ _ |>.mpr (a0c (a0c (a0c (j _ _ zc))))) h1
       . simp only [zc,↓reduceIte] at h1;cases h1
     . simp only [zj,↓reduceIte] at h1;cases h1
   . left;right;rw [a7] at h2;have z1:ls < lor a.tt b.tt:=lt_of_lt_of_le zi (V1 a.tt b.tt);exact zg a b e f i m (m5 _ _ _ _ |>.mpr (a0c (a0c (a0c z1)))) h2
   . right;rw [k,r] at h3;rw [k];exact ih (b::f) (by simpa [a0t,a0s] using m) zi h3
 have zf:∀ rem e,
   ws=e.reverse++rem ->
   ls=0 ->
   Lm q v (e5 rem) e (a9 e) (b5 e)=true ->
   (i0 z m60 p true l sz ls pz ws rem e (a9 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons a z0 ih =>
   intro e m zm h;change b8 _ _=true at h;rw [d6,ad] at h;simp only [i0,e4,d7,ao,ad];rcases h with h1 | h2
   . left;have za:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
     have zl:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [za,zl] at h1;rw [za];exact ze a e z0 [] (by simpa using m) (a0d zm) h1
   . right;rw [n,u] at h2;rw [n];exact ih (a::e) (by simpa [a0t,a0s] using m) zm h2
 have zk:∀ rem e,
   ws=e.reverse++rem ->
   Ln ls q v (e5 rem) e (a9 e) (b5 e)=true ->
   (i0 z m60 p true l sz ls pz ws rem e (a9 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons a z0 ih =>
   intro e m h;change b8 _ _=true at h;rw [d6,ad] at h;simp only [i0,e4,d7,ao,ad];rcases h with h1 | h2
   . left;have za:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
     have zl:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [za,zl] at h1;rw [za];rw [d7] at h1
     by_cases zd:beq a.tt ls=true
     . simp only [zd,↓reduceIte] at h1;exact ze a e z0 [] (by simpa using m) (a0c (a0e.mp zd)) h1
     . simp only [zd,ac,↓reduceIte] at h1;rw [d7] at h1
       cases o:ble a.tt ls
       . simp only [o,ac,↓reduceIte] at h1;exact zu a e z0 [] (by simpa using m) (j _ _ o) h1
       . simp only [o,↓reduceIte] at h1;exact zt a e z0 [] (by simpa using m) h1
   . right;rw [n,u] at h2;rw [n];exact ih (a::e) (by simpa [a0t,a0s] using m) h2
 have zn:∀ rem e,
   ws=e.reverse++rem ->
   Lo ls q v (e5 rem) e (a9 e) (b5 e)=true ->
   (i0 z m60 p true l sz ls pz ws rem e (a9 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons a2 zh ih =>
   intro e m h;change b8 _ _=true at h;rw [d6,ad] at h;simp only [i0,e4,d7,ao,ad];rcases h with h1 | h2
   . left;have za:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
     have zl:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [za,zl] at h1;rw [za];rw [d7] at h1
     cases o:ble a2.tt ls
     . simp only [o,ac,↓reduceIte] at h1;exact zp a2 e zh [] (by simpa using m) (j _ _ o) h1
     . simp only [o,↓reduceIte] at h1;exact zo a2 e zh [] (by simpa using m) h1
   . right;rw [n,u] at h2;rw [n];exact ih (a2::e) (by simpa [a0t,a0s] using m) h2
 intro h;rw [d7] at h
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte] at h;exact zf ws [] rfl (a0e.mp h0) h
 . simp only [h0,ac,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a z0 =>
    change a0a (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true at h;rw [d7] at h
    by_cases zd:beq a.tt ls=true
    . simp only [zd,↓reduceIte] at h;rw [d6,ad] at h;simp only [i0,e4,d7,ao,ad];rcases h with h1 | h2
      . left;exact ze a [] z0 [] rfl (a0c (a0e.mp zd)) h1
      . right;have zv:a9 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zw:b5 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zr:lor 0 a.s1=a9 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw [<- zv,<- zw] at h2;rw [zr];exact zn z0 [a] rfl h2
    . simp only [zd,ac,↓reduceIte] at h;exact zk (a::z0) [] rfl h
theorem U1 (z1 m60 q m sz ls pz:ℕ) (v:ℕ->ℕ->List J->Bool) (ws:List J)
  (zz:(ws.map J.tt).Nodup)
  (r z0:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d9->ℕ->Bool)
  (zh:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   (j0 z1 m60 q true m sz ls pz ws a b a.s1 b.s1 (lor (a9 e) (a9 f)) (g5 e f i) i false).any (fun s=>v s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (land a.tt b.tt)=true /\
   r a b (lor (a9 e) (a9 f)) (a9 i) (lor (b5 e) (b5 f)) (b5 i) e f (e5 i) (land a.tt b.tt)=true)
  (zs:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   (j0 z1 m60 q true m sz ls pz ws a b a.s1 b.s1 (lor (a9 e) (a9 f)) (g5 e f i) i true).any (fun s=>v s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (lor a.tt b.tt)=true /\
   z0 a b (lor (a9 e) (a9 f)) (a9 i) (lor (b5 e) (b5 f)) (b5 i) e f (e5 i) (lor a.tt b.tt)=true) :
  (i0 z1 m60 q true m sz ls pz ws ws [] 0).any (fun s=>v s.ls s.pz s.ws)=true ->
   B0 ls r z0 (e5 ws)=true:=by
 have o:∀ (x:J) (xs:List J),lor (a9 xs) x.s1=a9 (x::xs):=fun x xs=>by
  change a9 xs|||x.s1=x.s1|||a9 xs;exact a0o _ _
 have z:∀ (x:J) (xs:List J),lor (b5 xs) x.s0=b5 (x::xs):=fun x xs=>by
  change b5 xs|||x.s0=x.s0|||b5 xs;exact a0o _ _
 have k:∀ (e f:List J) (b:J),lor (lor (a9 e) (a9 f)) b.s1=lor (a9 e) (a9 (b::f)):=fun e f b=>by
  change (a9 e|||a9 f)|||b.s1=a9 e|||(b.s1|||a9 f);rw [a1b,a0o (a9 f) b.s1]
 have t:∀ (e f:List J) (b:J),lor (lor (b5 e) (b5 f)) b.s0=lor (b5 e) (b5 (b::f)):=fun e f b=>by
  change (b5 e|||b5 f)|||b.s0=b5 e|||(b.s0|||b5 f);rw [a1b,a0o (b5 f) b.s0]
 have j:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=a0h.mp hb;omega
 unfold B0;dsimp only
 have zm:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   (j1 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a9 e) (a9 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   S3 r z0 a e (e5 rem) f (lor (a9 e) (a9 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f n h;simp only [j1,e4,d7,ao,ad] at h
   change b8 (e2 (land a.tt b.tt) fun tt=>r a b (lor (a9 e) (a9 f)) (a9 i) (lor (b5 e) (b5 f)) (b5 i) e f (e5 i) tt)
    (b8 (e2 (lor a.tt b.tt) fun tt=>z0 a b (lor (a9 e) (a9 f)) (a9 i) (lor (b5 e) (b5 f)) (b5 i) e f (e5 i) tt) _)=true
   rw [d6,d6,a7,a7,ad,ad];rcases h with (h1 | h2) | h3
   . left;exact (zh a b e f i n h1).2
   . right;left;simpa only [a7] using (zs a b e f i n h2).2
   . right;right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [a0t,a0s] using n) h3
 have qb:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls->a.tt <= ls ->
   (j1 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a9 e) (a9 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   Bw ls r z0 a e (e5 rem) f (lor (a9 e) (a9 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p zg h;simp only [j1,e4,d7,ao,ad] at h;change b8 _ _=true;rw [d6,ad];rcases h with (h1 | h2) | h3
   . left;simp only [d6,a7,d7];have ⟨z2,zb⟩:=zh a b e f i n h1;have hpor':=(m5 _ _ _ _).mp z2;have zo:land a.tt b.tt <= ls:=le_trans (U8 a.tt b.tt) zg;have qa:b.tt=ls:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact h | omega
     simp only [a0e.mpr qa,↓reduceIte,ac,ad,a7,zb,true_or,or_true]
   . left;simp only [d6,a7,d7];have ⟨z2,zb⟩:=zs a b e f i n h2
     by_cases zk:beq b.tt ls=true
     . simp only [zk,↓reduceIte,ac,ad,a7,zb,true_or,or_true]
     . have za:b.tt≠ls:=fun he=>zk (a0e.mpr he);have hpor':=(m5 _ _ _ _).mp z2;have zd:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
       simp only [zk,j _ _ zd,↓reduceIte,ac,ad,a7,d7,zb,true_or,or_true]
   . right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [a0t,a0s] using n) l p zg h3
 have qc:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls ->
   (j1 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a9 e) (a9 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   Bv ls r z0 a e (e5 rem) f (lor (a9 e) (a9 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p h;simp only [j1,e4,d7,ao,ad] at h;change b8 _ (b8 _ _)=true;rw [d6,d6,ad,ad];rcases h with (h1 | h2) | h3
   . left;simp only [d6,a7,d7];have ⟨z2,zb⟩:=zh a b e f i n h1
     by_cases zk:beq b.tt ls=true
     . simp only [zk,↓reduceIte,ac,ad,a7,zb,true_or,or_true]
     . have za:b.tt≠ls:=fun he=>zk (a0e.mpr he);have hpor':=(m5 _ _ _ _).mp z2;have zd:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
       have zp:ls < b.tt:=lt_of_lt_of_le zd (Df a.tt b.tt);simp only [zk,j _ _ zp,j _ _ zd,↓reduceIte,ac,ad,a7,d7,zb,true_or,or_true]
   . right;left;simpa only [a7] using (zs a b e f i n h2).2
   . right;right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [a0t,a0s] using n) l p h3
 have zw:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls->a.tt <= ls->(∀ b ∈ rem,b.tt≠ls) ->
   (j1 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a9 e) (a9 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   X9 ls z0 a e (e5 rem) f (lor (a9 e) (a9 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p zg zf h;have za:b.tt≠ls:=zf b (by simp);simp only [j1,e4,d7,ao,ad] at h;change b8 _ _=true;rw [d6,ad];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(m5 _ _ _ _).mp (zh a b e f i n h1).1;have zo:land a.tt b.tt <= ls:=le_trans (U8 a.tt b.tt) zg;rcases hpor' with h | h | h | h <;> first | exact l h | exact p h | exact za h | omega
   . left;simp only [d6,a7,d7];have ⟨z2,zb⟩:=zs a b e f i n h2;have hpor':=(m5 _ _ _ _).mp z2;have zd:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
     simp only [j _ _ zd,↓reduceIte,ac,ad,a7,d7,zb,true_or,or_true]
   . right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [a0t,a0s] using n) l p zg (fun x hx=>zf x (by simp [hx])) h3
 have zx:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls->(∀ b ∈ rem,b.tt≠ls) ->
   (j1 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (a9 e) (a9 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   X8 ls r z0 a e (e5 rem) f (lor (a9 e) (a9 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p zf h;have za:b.tt≠ls:=zf b (by simp);simp only [j1,e4,d7,ao,ad] at h;change b8 _ (b8 _ _)=true;rw [d6,d6,ad,ad];rcases h with (h1 | h2) | h3
   . left;simp only [d6,a7,d7];have ⟨z2,zb⟩:=zh a b e f i n h1;have hpor':=(m5 _ _ _ _).mp z2;have zd:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
     have zp:ls < b.tt:=lt_of_lt_of_le zd (Df a.tt b.tt);simp only [j _ _ zp,j _ _ zd,↓reduceIte,ac,ad,a7,d7,zb,true_or,or_true]
   . right;left;simpa only [a7] using (zs a b e f i n h2).2
   . right;right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [a0t,a0s] using n) l p (fun x hx=>zf x (by simp [hx])) h3
 have zn:∀ rem e,
   ws=e.reverse++rem ->
   (i0 z1 m60 q true m sz ls pz ws rem e (a9 e)).any (fun s=>v s.ls s.pz s.ws)=true ->
   Lm r z0 (e5 rem) e (a9 e) (b5 e)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons a u ih =>
   intro e n h;simp only [i0,e4,d7,ao,ad] at h;change b8 _ _=true;rw [d6,ad];rcases h with h1 | h2
   . left;have zi:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
     have zt:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [zi] at h1;rw [zi,zt];exact zm a e u [] (by simpa using n) h1
   . right;rw [o] at h2;rw [o,z];exact ih (a::e) (by simpa [a0t,a0s] using n) h2
 have zr:∀ rem e,
   ws=e.reverse++rem ->
   ls≠0 ->
   (i0 z1 m60 q true m sz ls pz ws rem e (a9 e)).any (fun s=>v s.ls s.pz s.ws)=true ->
   Ln ls r z0 (e5 rem) e (a9 e) (b5 e)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons a u ih =>
   intro e n l h;simp only [i0,e4,d7,ao,ad] at h;change b8 _ _=true;rw [d6,ad];rcases h with h1 | h2
   . left;have zi:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
     have zt:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [zi] at h1;rw [zi,zt];rw [d7]
     by_cases zl:beq a.tt ls=true
     . simp only [zl,↓reduceIte];exact zm a e u [] (by simpa using n) h1
     . simp only [zl,ac,↓reduceIte];have p:a.tt≠ls:=fun he=>zl (a0e.mpr he)
       cases zc:ble a.tt ls
       . simp only [zc,ac,↓reduceIte];exact qc a e u [] (by simpa using n) l p h1
       . simp only [zc,↓reduceIte];exact qb a e u [] (by simpa using n) l p (a0h.mp zc) h1
   . right;rw [o] at h2;rw [o,z];exact ih (a::e) (by simpa [a0t,a0s] using n) l h2
 have zu:∀ rem e,
   ws=e.reverse++rem ->
   ls≠0->(∀ x ∈ rem,x.tt≠ls) ->
   (i0 z1 m60 q true m sz ls pz ws rem e (a9 e)).any (fun s=>v s.ls s.pz s.ws)=true ->
   Lo ls r z0 (e5 rem) e (a9 e) (b5 e)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zj ih =>
   intro e n l zf h;have zq:a2.tt≠ls:=zf a2 (by simp);have ze:∀ x ∈ zj,x.tt≠ls:=fun x hx=>zf x (by simp [hx]);simp only [i0,e4,d7,ao,ad] at h;change b8 _ _=true;rw [d6,ad];rcases h with h1 | h2
   . left;have zi:a9 e=lor (a9 e) (a9 []):=by change a9 e=a9 e|||0;simp
     have zt:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [zi] at h1;rw [zi,zt]
     cases zc:ble a2.tt ls
     . simp only [zc,ac,↓reduceIte];exact zx a2 e zj [] (by simpa using n) l zq ze h1
     . simp only [zc,↓reduceIte];exact zw a2 e zj [] (by simpa using n) l zq (a0h.mp zc) ze h1
   . right;rw [o] at h2;rw [o,z];exact ih (a2::e) (by simpa [a0t,a0s] using n) l ze h2
 intro h;rw [d7]
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte];exact zn ws [] rfl h
 . simp only [h0,ac,↓reduceIte];have l:ls≠0:=fun he=>h0 (a0e.mpr he)
   cases ws with
   | nil=>cases h
   | cons a u =>
    change a0a (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true;rw [d7]
    by_cases zl:beq a.tt ls=true
    . simp only [zl,↓reduceIte];rw [d6,ad];simp only [i0,e4,d7,ao,ad] at h;rcases h with h1 | h2
      . left;exact zm a [] u [] rfl h1
      . right;have qd:a9 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have qe:b5 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zy:lor 0 a.s1=a9 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zv:a.tt ∉ u.map J.tt:=(a0u.mp zz).1
        have ze:∀ x ∈ u,x.tt≠ls:=fun x hx he =>
         zv (a0i.mpr ⟨x,hx,he.trans (a0e.mp zl).symm⟩)
        rw [zy] at h2;rw [<- qd,<- qe];exact zu u [a] rfl l ze h2
    . simp only [zl,ac,↓reduceIte];exact zr (a::u) [] rfl l h
abbrev f2 (guard:ℕ) (isOr:Bool) (a b:J):J :=
 let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
 let lo:=if isOr then lor a.lo b.lo else land a.lo b.lo
 let hi:=if isOr then lor a.hi b.hi else land a.hi b.hi
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let xa:=if isOr then land a.a b.a else lor a.a b.a
 let yb:=if isOr then lor a.b b.b else land a.b b.b
 let zc:=lor xa yb
 ⟨tt,lo,hi,s0,s1,a0,xa,yb,zc,xor (shiftRight guard 5) zc⟩
noncomputable abbrev y0 (o m60 e pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J) (f:Bool) (a b:J) (j k h:List J):Bool :=
 e2 (a0f pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  a0a (motive:=fun _=>Bool) false
   (e2 (if f then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    e2 (if f then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    e2 (xor zlo zhi) fun zs1 =>
    e2 (lor (lor (a9 j) (a9 k)) (a9 h)) fun l =>
    e2 (lor l zs1) fun n =>
     let tt:=if f then lor a.tt b.tt else land a.tt b.tt
     b8 (a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) false (e2 (land zlo zs1) fun zs0=>e2 (xor zs1 zs0) fun za0=>a0a (motive:=fun _=>Bool) (g6 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 k (e8 (e5 h)) fun m=>d8 j m fun r=>i tt pz0 (nw::r)) (g7 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 k (e8 (e5 h)) fun m=>d8 j m fun r=>i tt pz0 (nw::r)) f) (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 o tt ws) f)) (beq n m60))
     (b8 (a0a (motive:=fun _=>Bool) false (e2 (a0f pz0 a.c) fun pza=>a0a (motive:=fun _=>Bool) false (e2 (land zlo zs1) fun zs0=>e2 (xor zs1 zs0) fun za0=>a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) (g6 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 k (e8 (e5 h)) fun m=>d8 j m fun r=>i tt pza (nw::a::r)) (g7 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 k (e8 (e5 h)) fun m=>d8 j m fun r=>i tt pza (nw::a::r)) f) (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 o tt ws) f)) (C8 m60 zs0 zs1 za0 a j k (e5 h))) (u7 m60 l zs0 za0 a.s0 a.a0)) (beq (land pza e) e)) (beq (lor n a.s1) m60))
     (b8 (a0a (motive:=fun _=>Bool) false (e2 (a0f pz0 b.c) fun pzb=>a0a (motive:=fun _=>Bool) false (e2 (land zlo zs1) fun zs0=>e2 (xor zs1 zs0) fun za0=>a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) (g6 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 k (e8 (e5 h)) fun m=>d8 j m fun r=>i tt pzb (nw::b::r)) (g7 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 k (e8 (e5 h)) fun m=>d8 j m fun r=>i tt pzb (nw::b::r)) f) (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 o tt ws) f)) (C8 m60 zs0 zs1 za0 b j k (e5 h))) (u7 m60 l zs0 za0 b.s0 b.a0)) (beq (land pzb e) e)) (beq (lor n b.s1) m60))
      (a0a (motive:=fun _=>Bool) false (e2 (land zlo zs1) fun zs0=>a0a (motive:=fun _=>Bool) false (e2 (a0f (a0f pz0 a.c) b.c) fun pzab=>a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) false (e2 (xor zs1 zs0) fun za0=>a0a (motive:=fun _=>Bool) (g6 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 k (e8 (e5 h)) fun m=>d8 j m fun r=>i tt pzab (nw::a::b::r)) (g7 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 k (e8 (e5 h)) fun m=>d8 j m fun r=>i tt pzab (nw::a::b::r)) f) (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 o tt ws) f)) (beq (land pzab e) e)) (beq (lor (b5 ws) zs0) m60)) (beq (lor (b5 ws) zs1) m60)))))
   (beq (land pz0 e) e)
noncomputable abbrev x9 (n m60 e pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J) (f:Bool) (a b:J) (j l h:List J):Bool :=
 e2 (a0f pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  a0a (motive:=fun _=>Bool) false
   (e2 (if f then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    e2 (if f then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    e2 (xor zlo zhi) fun zs1 =>
    e2 (land zlo zs1) fun zs0 =>
    e2 (lor (lor (lor (b5 j) (b5 l)) (b5 h)) zs0) fun base0 =>
     let tt:=if f then lor a.tt b.tt else land a.tt b.tt
     b8 (e2 (lor (lor (a9 j) (a9 l)) (a9 h)) fun k=>a0a (motive:=fun _=>Bool) false (e2 (xor zs1 zs0) fun za0=>a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) (g6 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 l (e8 (e5 h)) fun m=>d8 j m fun r=>i tt pz0 (nw::r)) (g7 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 l (e8 (e5 h)) fun m=>d8 j m fun r=>i tt pz0 (nw::r)) f) (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 n tt ws) f)) (M0 m60 zs0 zs1 za0 j l (e5 h))) (b8 (beq (lor k zs0) m60) (beq (lor k za0) m60))) (beq (lor k zs1) m60))
     (b8 (a0a (motive:=fun _=>Bool) false (e2 (a0f pz0 a.c) fun pza=>a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) false (e2 (xor zs1 zs0) fun za0=>a0a (motive:=fun _=>Bool) (g6 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 l (e8 (e5 h)) fun m=>d8 j m fun r=>i tt pza (nw::a::r)) (g7 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 l (e8 (e5 h)) fun m=>d8 j m fun r=>i tt pza (nw::a::r)) f) (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 n tt ws) f)) (beq (land pza e) e)) (beq (lor base0 a.s0) m60))
      (a0a (motive:=fun _=>Bool) false (e2 (a0f pz0 b.c) fun pzb=>a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) false (e2 (xor zs1 zs0) fun za0=>a0a (motive:=fun _=>Bool) (g6 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 l (e8 (e5 h)) fun m=>d8 j m fun r=>i tt pzb (nw::b::r)) (g7 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 l (e8 (e5 h)) fun m=>d8 j m fun r=>i tt pzb (nw::b::r)) f) (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 n tt ws) f)) (beq (land pzb e) e)) (beq (lor base0 b.s0) m60))))
   (beq (land pz0 e) e)
noncomputable abbrev y1 (p m60 e l sz pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J) (f:Bool) (a b:J) (n o j:List J):Bool :=
 e2 (a0f pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  a0a (motive:=fun _=>Bool) false
   (e2 (if f then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    e2 (if f then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    e2 (xor zlo zhi) fun zs1 =>
    e2 (lor (lor (lor (a9 n) (a9 o)) (a9 j)) zs1) fun i =>
     let tt:=if f then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->List J->Bool):Bool :=
      a0a (motive:=fun _=>Bool) false (e2 (land zlo zs1) fun zs0=>e2 (xor zs1 zs0) fun za0=>a0a (motive:=fun _=>Bool) (g6 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 o (e8 (e5 j)) fun m=>d8 n m fun r=>k nw r) (g7 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 o (e8 (e5 j)) fun m=>d8 n m fun r=>k nw r) f) (a0a (motive:=fun _=>Bool) (j4 tt ws) (j5 p tt ws) f)
     b8 (a0a (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pz0 (nw::r)) (beq i m60))
     (b8 (a0a (motive:=fun _=>Bool) false (e2 (a0f pz0 a.c) fun pza=>a0a (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pza (nw::a::r)) (beq (land pza e) e)) (beq (lor i a.s1) m60))
     (b8 (a0a (motive:=fun _=>Bool) false (e2 (a0f pz0 b.c) fun pzb=>a0a (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pzb (nw::b::r)) (beq (land pzb e) e)) (beq (lor i b.s1) m60))
      (e2 (a0f (a0f pz0 a.c) b.c) fun pzab=>a0a (motive:=fun _=>Bool) false (mkC fun nw r=>a0a (motive:=fun _=>Bool) (h tt pzab (nw::a::b::r)) (a0a (motive:=fun _=>Bool) false (h tt pzab (nw::a::b::r)) (p4 m60 (nw::a::b::r))) (beq (a0b (a0b sz)) l)) (beq (land pzab e) e)))))
   (beq (land pz0 e) e)
theorem Wb (o m60 f e sz ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (zc:a0b sz=e) :
  H1 o m60 f (shiftRight f 5) (b5 ws) ls pz m ws (e5 ws)=true ->
   (i0 o m60 f true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have y:ble (a0f sz 1) e=true:=a0h.mpr (by change sz - 1 <= e;omega);have x:ble sz e=true:=a0h.mpr (by omega);have v:ble (a0b sz) e=true:=a0h.mpr (by omega);have z1:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=a0e.mp h;omega
 have z0:beq (a0b sz) e=true:=a0e.mpr zc;have z:beq (a0b (a0b sz)) e=false:=by cases h:beq (a0b (a0b sz)) e with | false=>rfl | true=>have:=a0e.mp h;omega
 have t:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   h7 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   y0 o m60 f pz m ws n a b j k i=true ->
   (j0 o m60 f true e sz ls pz ws a b a.s1 b.s1 (lor (a9 j) (a9 k)) (g5 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i q l h
  cases n <;> (
   simp only [y0,ac,↓reduceIte] at l h;rw [a7] at h;obtain ⟨zd,h⟩:=f9 h;rw [a7,a7,a7,a7,a7,d6,d6,d6,ad,ad,ad] at h;unfold j0
   simp only [ac,↓reduceIte,l,zd,ag,y,x,v,z1,z0,z,
    ah,ai,aj,ak,al,an,
    k0,ao,j7,j8,ad]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f9 h1;obtain ⟨hf,h1⟩:=f9 h1;simp only [k0] at hb;rw [a7,a7] at h1
     (first | unfold g6 at h1 | unfold g7 at h1)
     simp only [a7,j3,i5] at h1;simp only [hf,ag,ac,↓reduceIte,ao,j7,j8,ad];left;left;left;exact ae.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f9 h2;simp only [k0] at hb;rw [a7] at h2;obtain ⟨zb,h2⟩:=f9 h2;rw [a7,a7] at h2;obtain ⟨r,h2⟩:=f9 h2;simp only [k0] at r;obtain ⟨p,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2
     (first | unfold g6 at h2 | unfold g7 at h2);simp only [a7,j3,i5] at h2
     simp only [hf,ag,ac,↓reduceIte,ao,j7,j8,ad]
     first
     | (have hd:=x2 m60 (f2 f false a b) a j k (e5 i);simp only [f2,ac,↓reduceIte,i5] at hd;rw [hd] at p)
     | (have hd:=x2 m60 (f2 f true a b) a j k (e5 i);simp only [f2,ac,↓reduceIte,i5] at hd;rw [hd] at p)
     left;left;right;exact ae.mpr ⟨ae.mpr ⟨ae.mpr ⟨zb,hb⟩,r⟩,ae.mpr ⟨p,h2⟩⟩
   . obtain ⟨hb,h3⟩:=f9 h3;simp only [k0] at hb;rw [a7] at h3;obtain ⟨za,h3⟩:=f9 h3;rw [a7,a7] at h3;obtain ⟨r,h3⟩:=f9 h3;simp only [k0] at r;obtain ⟨p,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3
     (first | unfold g6 at h3 | unfold g7 at h3);simp only [a7,j3,i5] at h3
     simp only [hf,ag,ac,↓reduceIte,ao,j7,j8,ad]
     first
     | (have hd:=x2 m60 (f2 f false a b) b j k (e5 i);simp only [f2,ac,↓reduceIte,i5] at hd;rw [hd] at p)
     | (have hd:=x2 m60 (f2 f true a b) b j k (e5 i);simp only [f2,ac,↓reduceIte,i5] at hd;rw [hd] at p)
     left;right;exact ae.mpr ⟨ae.mpr ⟨ae.mpr ⟨za,hb⟩,r⟩,ae.mpr ⟨p,h3⟩⟩
   . obtain ⟨_,h4⟩:=f9 h4;rw [a7] at h4;obtain ⟨z2,h4⟩:=f9 h4;rw [a7] at h4;obtain ⟨u,h4⟩:=f9 h4;obtain ⟨hf,h4⟩:=f9 h4;rw [a7] at h4;(first | unfold g6 at h4 | unfold g7 at h4);simp only [a7,j3,i5] at h4;simp only [hf,ag,ac,↓reduceIte,ao,j7,j8,ad]
     first
     | (have hc:=(L1 (f2 f false a b) a b j k i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [hc] at z2)
     | (have hc:=(L1 (f2 f true a b) a b j k i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [hc] at z2)
     right;exact ae.mpr ⟨u,ae.mpr ⟨z2,h4⟩⟩)
 unfold H1
 exact V4 o m60 f e sz ls pz m ws _ _
  (fun a b j k i q l h=>t false a b j k i q l (by simpa only [y0,a7,ac,↓reduceIte] using h))
  (fun a b j k i q l h=>t true a b j k i q l (by simpa only [y0,a7,↓reduceIte] using h))
theorem Wa (o m60 f e ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J) :
  H0 o m60 f (shiftRight f 5) ls pz m ws (e5 ws)=true ->
   (i0 o m60 f true e e ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have y:ble (a0f e 1) e=true:=a0h.mpr (by change e - 1 <= e;omega);have x:ble e e=true:=a0h.mpr (le_refl _);have v:ble (a0b e) e=false:=by cases h:ble (a0b e) e with | false=>rfl | true=>have:=a0h.mp h;omega
 have z0:beq e e=true:=a0e.mpr rfl;have z:beq (a0b e) e=false:=by cases h:beq (a0b e) e with | false=>rfl | true=>have:=a0e.mp h;omega
 have q:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   h7 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   x9 o m60 f pz m ws n a b j k i=true ->
   (j0 o m60 f true e e ls pz ws a b a.s1 b.s1 (lor (a9 j) (a9 k)) (g5 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i _ l h
  cases n <;> (
   simp only [x9,ac,↓reduceIte] at l h;rw [a7] at h;obtain ⟨za,h⟩:=f9 h;rw [a7,a7,a7,a7,a7,d6,d6,ad,ad] at h;unfold j0
   simp only [ac,↓reduceIte,l,za,ag,y,x,v,z0,z,
    ah,ai,aj,ak,al,an,
    k0,ao,a0q,j7,j8,ad]
   rcases h with h1 | h2 | h3
   . rw [a7] at h1;obtain ⟨hb,h1⟩:=f9 h1;simp only [k0] at hb;rw [a7] at h1;obtain ⟨t,h1⟩:=f9 h1;simp only [k0] at t;obtain ⟨u,h1⟩:=f9 h1;obtain ⟨hf,h1⟩:=f9 h1
     (first | unfold g6 at h1 | unfold g7 at h1);simp only [a7,j3,i5] at h1
     simp only [hf,ag,ac,↓reduceIte,ao,a0q,j7,j8,ad,a1s]
     first
     | (have hd:=L5 m60 (f2 f false a b) j k (e5 i);simp only [f2,ac,↓reduceIte,i5] at hd;rw [hd] at u)
     | (have hd:=L5 m60 (f2 f true a b) j k (e5 i);simp only [f2,ac,↓reduceIte,i5] at hd;rw [hd] at u)
     rw [d6] at t;left;left;exact ae.mpr ⟨ae.mpr ⟨hb,t⟩,ae.mpr ⟨u,h1⟩⟩
   . obtain ⟨p,h2⟩:=f9 h2;rw [a7] at h2;obtain ⟨z2,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2;rw [a7] at h2;(first | unfold g6 at h2 | unfold g7 at h2);simp only [a7,j3,i5] at h2;simp only [hf,ag,ac,↓reduceIte,ao,a0q,j7,j8,ad,a1s]
     first
     | (have hc:=(x4 (f2 f false a b) a j k i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [hc] at p)
     | (have hc:=(x4 (f2 f true a b) a j k i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [hc] at p)
     left;right;exact ae.mpr ⟨z2,ae.mpr ⟨p,h2⟩⟩
   . obtain ⟨p,h3⟩:=f9 h3;rw [a7] at h3;obtain ⟨z1,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3;rw [a7] at h3;(first | unfold g6 at h3 | unfold g7 at h3);simp only [a7,j3,i5] at h3;simp only [hf,ag,ac,↓reduceIte,ao,a0q,j7,j8,ad,a1s]
     first
     | (have hc:=(x4 (f2 f false a b) b j k i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [hc] at p)
     | (have hc:=(x4 (f2 f true a b) b j k i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [hc] at p)
     right;exact ae.mpr ⟨z1,ae.mpr ⟨p,h3⟩⟩)
 unfold H0
 exact V4 o m60 f e e ls pz m ws _ _
  (fun a b j k i r l h=>q false a b j k i r l (by simpa only [x9,a7,ac,↓reduceIte] using h))
  (fun a b j k i r l h=>q true a b j k i r l (by simpa only [x9,a7,↓reduceIte] using h))
theorem Wc (o m60 i e sz ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (hsz:a0b sz < e) :
  H2 o m60 i (shiftRight i 5) ls pz (beq (a0b (a0b sz)) e) m ws (e5 ws)=true ->
   (i0 o m60 i true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have v:ble (a0f sz 1) e=true:=a0h.mpr (by change sz - 1 <= e;omega);have u:ble sz e=true:=a0h.mpr (by omega);have t:ble (a0b sz) e=true:=a0h.mpr (by omega);have y:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=a0e.mp h;omega
 have x:beq (a0b sz) e=false:=by cases h:beq (a0b sz) e with | false=>rfl | true=>have:=a0e.mp h;omega
 have p:∀ (n:Bool) a b k l f,
   ws=k.reverse++a::(l.reverse++b::f) ->
   h7 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   y1 o m60 i e sz pz m ws n a b k l f=true ->
   (j0 o m60 i true e sz ls pz ws a b a.s1 b.s1 (lor (a9 k) (a9 l)) (g5 k l f) f n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b k l f _ j h
  cases n <;> (
   simp only [y1,ac,↓reduceIte] at j h;rw [a7] at h;obtain ⟨z1,h⟩:=f9 h;rw [a7,a7,a7,a7,d6,d6,d6,ad,ad,ad] at h;unfold j0
   simp only [ac,↓reduceIte,j,z1,ag,v,u,t,y,x,
    ah,ai,aj,ak,al,an,
    k0,ao,j7,j8,ad]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f9 h1;obtain ⟨hf,h1⟩:=f9 h1;simp only [k0] at hb;rw [a7,a7] at h1;(first | unfold g6 at h1 | unfold g7 at h1);simp only [a7,j3,i5] at h1;simp only [hf,ag,ac,↓reduceIte,ao,j7,j8,ad];left;left;left;exact ae.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f9 h2;simp only [k0] at hb;rw [a7] at h2;obtain ⟨z0,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2;rw [a7,a7] at h2;(first | unfold g6 at h2 | unfold g7 at h2);simp only [a7,j3,i5] at h2;simp only [hf,ag,ac,↓reduceIte,ao,j7,j8,ad];left;left;right;exact ae.mpr ⟨ae.mpr ⟨z0,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f9 h3;simp only [k0] at hb;rw [a7] at h3;obtain ⟨z,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3;rw [a7,a7] at h3;(first | unfold g6 at h3 | unfold g7 at h3);simp only [a7,j3,i5] at h3;simp only [hf,ag,ac,↓reduceIte,ao,j7,j8,ad];left;right;exact ae.mpr ⟨ae.mpr ⟨z,hb⟩,h3⟩
   . rw [a7] at h4;obtain ⟨r,h4⟩:=f9 h4;obtain ⟨hf,h4⟩:=f9 h4;rw [a7,a7] at h4;(first | unfold g6 at h4 | unfold g7 at h4);simp only [a7,j3,i5] at h4;simp only [hf,ag,ac,↓reduceIte,ao,j7,j8,ad];right;rw [af];refine ⟨r,?_⟩
     cases hc:beq (a0b (a0b sz)) e
     . simp only [hc,ac,↓reduceIte] at h4 ⊢;exact h4
     . simp only [hc,↓reduceIte] at h4 ⊢;obtain ⟨z2,h4⟩:=f9 h4;exact ae.mpr ⟨z2,h4⟩)
 unfold H2
 exact V4 o m60 i e sz ls pz m ws _ _
  (fun a b k l f q j h=>p false a b k l f q j (by simpa only [y1,a7,ac,↓reduceIte] using h))
  (fun a b k l f q j h=>p true a b k l f q j (by simpa only [y1,a7,↓reduceIte] using h))
theorem Vl (i target m m60 f k2:ℕ) (p:Bool×h8) :
  i7 i target m m60 f (a0b (a0b (a0b k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (r6 target p.2.ws||(k5 i m60 f (a0b (a0b k2)) p).any
    (fun q=>i7 i target m m60 f (a0b (a0b k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases s:p.1
 . unfold i7 k5;simp only [s,ac,↓reduceIte,ah,ak,L8];unfold N0;simp only [a7,d6,N2,l5,ad];intro h;rcases h with hg | e
   . exact a0d hg
   . right;obtain ⟨r,e⟩:=f9 e;obtain ⟨o,e⟩:=f9 e;simp only [o,↓reduceIte,a10,a11]
     cases n:beq (g1 p.2.ws) (a0b (a0b (a0b (a0b k2))))
     . rw [n] at e
       have x:g1 p.2.ws <= a0b (a0b (a0b k2)):=by
        have h1:=a0h.mp r
        have hne:g1 p.2.ws≠a0b (a0b (a0b (a0b k2))):=fun he=>by
         rw [a0e.mpr he] at n;cases n
        omega
       rw [Dr i m60 f (a0b (a0b (a0b k2))) (g1 p.2.ws) p.2.ls p.2.pz _ p.2.ws x] at e;exact e
     . rw [n] at e;rw [a0e.mp n];rw [L9 i m60 f (a0b (a0b (a0b k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
 . unfold i7 k5;simp only [s,↓reduceIte,ag,al,L8];unfold N3;simp only [a7,d6,N2,Ei,l5,ad];intro h;rcases h with hg | e
   . exact a0d hg
   . right;obtain ⟨r,e⟩:=f9 e;have hle_all:g1 p.2.ws <= a0b (a0b (a0b (a0b k2))):=a0h.mp r
     cases j:beq (g1 p.2.ws) (a0b (a0b (a0b (a0b k2))))
     . rw [j] at e;simp only [j,↓reduceIte,ac,ao,a10,a11,ad]
       have hneT:g1 p.2.ws≠a0b (a0b (a0b (a0b k2))):=fun he=>by
        rw [a0e.mpr he] at j;cases j
       cases l:beq (g1 p.2.ws) (a0b (a0b (a0b k2)))
       . rw [l] at e
         have hne0:g1 p.2.ws≠a0b (a0b (a0b k2)):=fun he=>by
          rw [a0e.mpr he] at l;cases l
         cases k:beq (a0b (g1 p.2.ws)) (a0b (a0b (a0b k2)))
         . rw [k] at e;rw [ad] at e
           have hne1:a0b (g1 p.2.ws)≠a0b (a0b (a0b k2)):=fun he=>by
            rw [a0e.mpr he] at k;cases k
           have v:a0b (g1 p.2.ws) < a0b (a0b (a0b k2)):=by omega
           rcases e with hb | hu
           . left;exact Wc i m60 f (a0b (a0b (a0b k2))) (g1 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact V5 i m60 f (b7 false p.2.ws) (a0b (a0b (a0b k2))) (g1 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (a0h.mpr (by omega)).symm p.2.ws [] hu
         . rw [k] at e;rw [ad] at e;have t:a0b (g1 p.2.ws)=a0b (a0b (a0b k2)):=a0e.mp k;rcases e with hb | hu
           . left;exact Wb i m60 f (a0b (a0b (a0b k2))) (g1 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa [l5] using hb)
           . right;exact V5 i m60 f (b7 false p.2.ws) (a0b (a0b (a0b k2))) (g1 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (a0h.mpr (by omega)).symm p.2.ws [] hu
       . rw [l] at e;rw [ad] at e;have u:g1 p.2.ws=a0b (a0b (a0b k2)):=a0e.mp l;rcases e with hb | hu
         . left;rw [u];exact Wa i m60 f (a0b (a0b (a0b k2))) p.2.ls p.2.pz _ p.2.ws hb
         . right
           have z:false=ble (a0b (g1 p.2.ws)) (a0b (a0b (a0b k2))):=by
            cases y:ble (a0b (g1 p.2.ws)) (a0b (a0b (a0b k2))) with
            | false=>rfl
            | true=>have:=a0h.mp y;omega
           exact V5 i m60 f (b7 false p.2.ws) (a0b (a0b (a0b k2))) (g1 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) z p.2.ws [] hu
     . rw [j] at e;obtain ⟨o,e⟩:=f9 e;simp only [j,o,↓reduceIte,a10,a11];rw [a0e.mp j];rw [L9 i m60 f (a0b (a0b (a0b k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
theorem C6 (f target i m60 e k2:ℕ) (ps:List (Bool×h8))
  (k:ps.all (fun p=>!r6 target p.2.ws)=true)
  (j:(ps.flatMap (k5 f m60 e (a0b (a0b k2)))).all
   (fun q=>!i7 f target i m60 e (a0b (a0b k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!i7 f target i m60 e (a0b (a0b (a0b k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [a08] at k j ⊢;intro p hp;have hg:r6 target p.2.ws=false:=by simpa using k p hp
 rw [a06]
 cases h:i7 f target i m60 e (a0b (a0b (a0b k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=Vl f target i m60 e k2 p h;rw [hg,al,a0w] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (k5 f m60 e (a0b (a0b k2))):=a2c.mpr ⟨p,hp,hq⟩;have:=j q hm;simp [m] at this
theorem A6 (h target f m60 e k2:ℕ) (rs:List h8)
  (j:rs.all (fun s=>!r6 target s.ws)=true)
  (i:(rs.flatMap (fun s=>k5 h m60 e (a0b (a0b k2)) (true,s))).all
   (fun q=>!i7 h target f m60 e (a0b (a0b k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!i7 h target f m60 e (a0b (a0b (a0b k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=C6 h target f m60 e k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,Function.comp] using j)
  (by simpa [List.flatMap_map,Function.comp] using i)
 simpa [List.all_map,Function.comp] using h1
def e9 (ws:List J):ℕ :=
 a0z (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def t0 (m60 e f k:ℕ) (l:List J):Bool :=
 !l.isEmpty&&ble l.length (k+1) &&
 beq (land (a0f f (e9 l)) e) e &&
 beq (b7 (!beq l.length (k+1)) l) m60 &&
 (if beq l.length k then p4 m60 l else true)
end FastEval
section Soundness
def G6 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,b6 x l <= 1/\(b6 x l=1->P l)
structure d5 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=p7 pairs w.tt
 hhi:w.hi=p6 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:G6 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:G6 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=l9 lanes.length^^^w.c
lemma o4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d5 M pairs lanes w) :
  G6 w.c lanes.length (fun l=>f0 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ q7 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw [hw.hc,o8];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨f,e⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=W6 i f;refine ⟨h1,fun he=>(r4 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact a0d (h ha)
 . exact a0c (e hb)
lemma l3 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d5 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,ap,a0p,o6,o5]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma l4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d5 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,a0p,o6,o5]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma t6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d5 M pairs lanes w) (r:ℕ) :
  w.a0.testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,a0p,ap,a0p,o6,o5]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Uf {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d5 M pairs lanes w):w.s0|||w.a0=w.s1:=by
 rw [hw.ha0,hw.hs0];apply ar;intro r;simp only [aq,a0p,ap]
 cases w.lo.testBit r <;> cases w.s1.testBit r <;> rfl
lemma Wp {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:d5 M pairs lanes a) (hb:d5 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  d5 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,l9 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [q2,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Wl]
 . rw [ha.hhi,hb.hhi,Wj]
 . refine ⟨q7 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw [o8];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=W6 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q2];rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨r3 ha.hb.1,fun l hl=>?_⟩;rw [t7];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=N1 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q2,uP (h2 he).1,vP (h2 he).2,a07]
lemma Xj {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:d5 M pairs lanes a) (hb:d5 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  d5 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,l9 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [q8,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Xh]
 . rw [ha.hhi,hb.hhi,Wr]
 . refine ⟨r3 ha.ha.1,fun l hl=>?_⟩;rw [t7];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=N1 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q8,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨q7 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw [o8];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=W6 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [q8];rcases h2 he with h | h
   . rw [uP h,a0o,x6 (by rw [a03,a07])]
   . rw [vP h,x6 (by rw [a03,a07])]
lemma Wq {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:J}
  (j:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (e:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:d5 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  d5 M pairs lanes ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply ar;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only [ap,a0p] at i ⊢;revert i;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Wm (fun pq h=>(j pq h).1)]
 . rw [ha.hhi,Wk (fun pq h=>(j pq h).2)]
 . rw [ha.hs1];apply ar;intro r;simp only [a0p]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply ar;intro r;simp only [ap,a0p,au,o6,o5]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . rw [ha.ha0];apply ar;intro r;simp only [a0p]
   cases a.s1.testBit r <;> cases a.s0.testBit r <;> rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [a05,a1g hl];exact a01 hl
   dsimp only;rw [G1 (e _ f),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [a05,a1g hl];exact a01 hl
   dsimp only;rw [G1 (e _ f),hP he,Nat.xor_zero]
 . rw [ha.hc,a0o]
 . exact ha.hnc
lemma Uq {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J} {pz:ℕ}
  (z:∀ p ∈ lanes,p.1≠0)
  (ha:d5 M pairs lanes a) (hb:d5 M pairs lanes b)
  (m:pz < 64^lanes.length)
  (f:∀ l < lanes.length,32 <= b6 pz l)
  (u:∀ l < lanes.length,b6 pz l <= 62)
  (q:Bool) :
  (if q then a0f pz (lor (land a.b b.nc) (land b.b a.nc))
   else a0f pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if q then a.a&&&b.a else a.a|||b.a)|||(if q then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:J),d5 M pairs lanes w->∀ l < lanes.length,¬(b6 w.a l=1/\b6 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z0:lanes.getD l (0,0) ∈ lanes:=by
   rw [a05,a1g hl];exact a01 hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z _ z0 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^lanes.length:=ha.hnc ▸ Du (Dl _) (o4 ha).1;have hnc_lt_b:b.nc < 64^lanes.length:=hb.hnc ▸ Du (Dl _) (o4 hb).1;have v:a.c < 64^lanes.length:=(o4 ha).1;have hbc_lt:b.c < 64^lanes.length:=(o4 hb).1
 have j:=T9 lanes.length pz (a.c&&&b.c) m (r3 v) (fun l hl=>by
  rw [t7];have:=u l hl;have:=((o4 ha).2 l hl).1;have:=((o4 hb).2 l hl).1;have:=(N1 (by omega:b6 a.c l <= 1) (by omega:b6 b.c l <= 1)).1;omega)
 cases q <;> simp only [↓reduceIte,ac,i2,g9]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have o:d < 64^lanes.length:=q7 (r3 ha.ha.1) (r3 hb.ha.1);have k:zc < 64^lanes.length:=q7 (q7 ha.ha.1 hb.ha.1) (r3 ha.hb.1)
   have e:∀ l < lanes.length,b6 d l <= 1/\b6 d l+b6 (a.c&&&b.c) l=b6 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have t:=Uh h1 h2 h3 h4 h5 h6
    have s:b6 a.nc l=1^^^(b6 a.a l|||b6 a.b l):=by
     rw [ha.hnc,ha.hc,M6,K9 _ _ hl,o8]
    have r:b6 b.nc l=1^^^(b6 b.a l|||b6 b.b l):=by
     rw [hb.hnc,hb.hc,M6,K9 _ _ hl,o8]
    have y:b6 a.c l=b6 a.a l|||b6 a.b l:=by rw [ha.hc,o8]
    have x:b6 b.c l=b6 b.a l|||b6 b.b l:=by rw [hb.hc,o8]
    simpa [d,zc,o8,t7,s,r,y,x] using t
   have i:=k7 lanes.length pz d m o (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have h:=k7 lanes.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw [j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact De lanes.length _ _ i.1 h.1 (fun l hl=>by
    change b6 (pz - d) l=b6 (pz+(a.c&&&b.c) - zc) l;rw [i.2 l hl,h.2 l hl,j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have o:d < 64^lanes.length:=q7 (r3 ha.hb.1) (r3 hb.hb.1);have k:zc < 64^lanes.length:=q7 (r3 ha.ha.1) (q7 ha.hb.1 hb.hb.1)
   have e:∀ l < lanes.length,b6 d l <= 1/\b6 d l+b6 (a.c&&&b.c) l=b6 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have t:=Uo h1 h2 h3 h4 h5 h6
    have s:b6 a.nc l=1^^^(b6 a.a l|||b6 a.b l):=by
     rw [ha.hnc,ha.hc,M6,K9 _ _ hl,o8]
    have r:b6 b.nc l=1^^^(b6 b.a l|||b6 b.b l):=by
     rw [hb.hnc,hb.hc,M6,K9 _ _ hl,o8]
    have y:b6 a.c l=b6 a.a l|||b6 a.b l:=by rw [ha.hc,o8]
    have x:b6 b.c l=b6 b.a l|||b6 b.b l:=by rw [hb.hc,o8]
    simpa [d,zc,o8,t7,s,r,y,x] using t
   have i:=k7 lanes.length pz d m o (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have h:=k7 lanes.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw [j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact De lanes.length _ _ i.1 h.1 (fun l hl=>by
    change b6 (pz - d) l=b6 (pz+(a.c&&&b.c) - zc) l;rw [i.2 l hl,h.2 l hl,j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
lemma Sl {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:d5 M pairs lanes a) (hb:d5 M pairs lanes b) (e:Bool) :
  ∀ l < lanes.length,
   let za:=if e then a.a&&&b.a else a.a|||b.a
   let zb:=if e then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   b6 (a.c&&&b.c) l <= b6 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw [ha.hc,hb.hc]
 cases e <;> simp only [↓reduceIte,ac,t7,o8]
 . exact Tb h1 h2 h3 h4
 . exact Tm h1 h2 h3 h4
lemma Wg (M p q a b z:ℕ) (hz:z ∈ e6 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [e6,a0k,a0g,a0m] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Wo (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ f1 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [f1,a0k,a0m] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only [a0p,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma D3 (M p q a b z:ℕ) (hz:z ∈ e6 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [e6,a0k,a0g,a0m] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Vs (M p q a b z:ℕ) (hz:z ∈ e6 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [e6,a0k,a0g,a0m] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma C7 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {nu:ℕ} {zs:List ℕ} {ws:List J} (i:∀ w ∈ ws,d5 M pairs lanes w)
  (h:i1 (e6 M) (f1 M) target nu zs (ws.map J.tt).toFinset) :
  b7 true ws=2^pairs.length - 1:=by
 apply ar;intro r;rw [k8,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,a0w];have e:=hp _ (a01 hr);have j:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [e.2.1,e.2.2.2]
   obtain ⟨t,ht,hd⟩:=Sd (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    j (Wg M pairs[r].1 pairs[r].2) (Wo M pairs[r].1 pairs[r].2 e.1 e.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw [l4 (i w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e4 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,f⟩:=a0w.mp h1;change w.s1.testBit r=true at f;rw [l4 (i w hw)] at f;simp [hr] at f
lemma U4 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List J} (f:∀ w ∈ ws,d5 M pairs lanes w)
  (h:i1 (e6 M) (f1 M) target 0 zs (ws.map J.tt).toFinset) :
  b7 false ws=2^pairs.length - 1:=by
 apply ar;intro r;rw [k8,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,a0w];have i:=hp _ (a01 hr);have j:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨i.2.1,i.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Se (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    j (D3 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [l3 (f w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e4 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=a0w.mp h1;change w.s0.testBit r=true at e;rw [l3 (f w hw)] at e;simp [hr] at e
lemma A7 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List J} (m:(ws.map J.tt).Nodup)
  (j:∀ w ∈ ws,d5 M pairs lanes w)
  (h:i1 (e6 M) (f1 M) target nu zs (ws.map J.tt).toFinset)
  (hle:zs.length <= k) (hc:ws.length=k+1) :
  b7 false ws=2^pairs.length - 1:=by
 have e:=m4 h;rw [a00 m,a02,hc] at e;have i:zs.length=k:=by omega
 apply ar;intro r;rw [k8,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,a0w];have l:=hp _ (a01 hr);have n:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨l.2.1,l.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=U3 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    n (D3 M pairs[r].1 pairs[r].2) h (by rw [a00 m,a02,hc,i])
   obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [l3 (j w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e4 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,f⟩:=a0w.mp h1;change w.s0.testBit r=true at f;rw [l3 (j w hw)] at f;simp [hr] at f
theorem T5 {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),i1 (e6 M) (f1 M) target nu zs s->s.card=zs.length ->
  ∃ R S:Finset ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S /\
   ∀ r (hr:r < pairs.length),
    (∃ w ∈ R,w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false) \/
    (∃ w ∈ S,w.testBit pairs[r].1=false/\w.testBit pairs[r].2=true):=by
 intro zs;induction zs with
 | nil=>intro nu s h hc;change s={target} at h;simp [h] at hc
 | cons z zs ih =>
  intro nu s zj hc
  rcases zj with ⟨s',⟨⟨A,e,⟨a,b,zl,rfl,hz⟩,y,hs,rfl⟩,t⟩ |
            ⟨_,⟨A,e,⟨a,rfl,hz⟩,y,hs,rfl⟩,t⟩⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ a0v _ hm);have l:=m4 t;rw [a0n q] at l;have hs':s=insert a (insert b e):=by rw [hs];ext x;simp
    by_cases m:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw [hs'] at hc;simp only [a0r] at hc;rcases m with ha' | hb'
       . rw [a21,a2a ha'] at hc;have:=a1o b e;omega
       . rw [a2a hb'] at hc;have:=a1o a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw [a0n q];omega
      refine ⟨s,∅,a16 _,a2t _,a2u _,fun r hr=>?_⟩;have o:=hp _ (a01 hr)
      obtain ⟨w,hw,hd⟩:=U3 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨o.2.1,o.2.2.2⟩ (D3 M pairs[r].1 pairs[r].2) t k
      rcases a0g.mp hw with rfl | hw'
      . rcases D3 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
        . exact a0d ⟨a,hs' ▸ by simp,h1⟩
        . exact a0d ⟨b,hs' ▸ by simp,h2⟩
      . exact a0d ⟨w,hs' ▸ by simp [hw'],hd⟩
    . push Not at m;obtain ⟨j,p⟩:=m
      have zk:s.card=e.card+2:=by
       rw [hs',a0n (by simp [zl,j]),a0n p]
      have k:(insert z e).card=zs.length:=by
       rw [a0n q];simp only [a0r] at hc;omega
      obtain ⟨R',S',hR',hS',n,z0⟩:=ih nu (insert z e) t k
      have zh:R'.erase z ⊆ e:=fun u hu =>
       (a0g.mp (hR' (a1w.mp hu).2)).resolve_left (a1w.mp hu).1
      have zg:S'.erase z ⊆ e:=fun u hu =>
       (a0g.mp (hS' (a1w.mp hu).2)).resolve_left (a1w.mp hu).1
      by_cases zb:z ∈ R'
      . have za:z ∉ S':=a1q.mp n zb;have f:S' ⊆ e:=fun u hu=>(a0g.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu))
        refine ⟨insert a (insert b (R'.erase z)),S',
         hs' ▸ a1h a (a1h b zh),
         f.trans (fun u hu=>hs' ▸ by simp [hu]),?_,fun r hr=>?_⟩
        . rw [a1q];intro u hu zc;rcases a0g.mp hu with rfl | zf
          . exact j (f zc)
          . rcases a0g.mp zf with rfl | ze
            . exact p (f zc)
            . exact a1q.mp n (a1w.mp ze).2 zc
        . rcases z0 r hr with ⟨w,hw,z2⟩ | ⟨w,hw,z1⟩
          . by_cases v:w=z
            . subst v;rcases D3 M pairs[r].1 pairs[r].2 a b w hz z2 with h1 | h2
              . exact a0d ⟨a,by simp,h1⟩
              . exact a0d ⟨b,by simp,h2⟩
            . exact a0d ⟨w,by simp [v,hw],z2⟩
          . exact a0c ⟨w,hw,z1⟩
      . by_cases za:z ∈ S'
        . have i:R' ⊆ e:=fun u hu=>(a0g.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu))
          refine ⟨R',insert a (insert b (S'.erase z)),
           i.trans (fun u hu=>hs' ▸ by simp [hu]),
           hs' ▸ a1h a (a1h b zg),?_,fun r hr=>?_⟩
          . rw [a28];intro u hu zd;rcases a0g.mp hu with rfl | zf
            . exact j (i zd)
            . rcases a0g.mp zf with rfl | ze
              . exact p (i zd)
              . exact a28.mp n (a1w.mp ze).2 zd
          . rcases z0 r hr with ⟨w,hw,z2⟩ | ⟨w,hw,z1⟩
            . exact a0d ⟨w,hw,z2⟩
            . by_cases v:w=z
              . subst v;rcases Vs M pairs[r].1 pairs[r].2 a b w hz z1 with h1 | h2
                . exact a0c ⟨a,by simp,h1⟩
                . exact a0c ⟨b,by simp,h2⟩
              . exact a0c ⟨w,by simp [v,hw],z1⟩
        . have i:R' ⊆ e:=fun u hu=>(a0g.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(a0g.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',i.trans (fun u hu=>hs' ▸ by simp [hu]),f.trans (fun u hu=>hs' ▸ by simp [hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ a0v _ hm);have l:=m4 t;rw [a0n q] at l;have hs':s=insert a e:=by rw [hs];ext x;simp
    have j:a ∉ e:=by
     intro hm;rw [hs',a2a hm] at hc;simp only [a0r] at hc;omega
    have zk:s.card=e.card+1:=by rw [hs',a0n j]
    have k:(insert z e).card=zs.length+1:=by
     rw [a0n q];simp only [a0r] at hc;omega
    have zi:z=M^^^a:=a0m.mp (a0k.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp [hu],a2g.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr j,fun r hr=>?_⟩
    have o:=hp _ (a01 hr)
    obtain ⟨w,hw,hd⟩:=U3 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨o.2.1,o.2.2.2⟩ (D3 M pairs[r].1 pairs[r].2) t k
    rcases a0g.mp hw with rfl | hw'
    . right;refine ⟨a,a19 _,?_⟩;rw [zi,a0p,a0p,o.1,o.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact a0d ⟨w,hw',hd⟩
lemma Cz {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ws:List J) (h:∀ w ∈ ws,d5 M pairs lanes w)
  (R S:Finset ℕ)
  (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < pairs.length),
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) :
  p4 (2^pairs.length - 1) ws=true:=by
 rw [V9,af]
 set m60:=2^pairs.length - 1
 set once:=m60^^^g0 ws
 have y:∀ w ∈ ws,land once w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z0:∃ r,(once&&&w.s0).testBit r=true:=by
   by_contra v;push Not at v
   apply o;apply ar;intro r;have h0:(once&&&w.s0).testBit r=false:=by cases hb:(once&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw [i2,a15,h0]
  obtain ⟨r,e⟩:=z0;rw [ap,af] at e;have l:=e.2;rw [l3 (h w hw)] at l
  split_ifs at l with hr
  rw [af,a06] at l;have j:w.s1.testBit r=true:=by rw [l4 (h w hw)];simp [hr,l.1,l.2]
  have k:(g0 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,a0p,au,hr,decide_true] at ho
   cases hd:(g0 ws).testBit r <;> simp [hd] at ho ⊢
  rcases z r hr with ⟨u,hu,f,i⟩ | ⟨u,hu,f,i⟩
  . obtain ⟨w',hw',rfl⟩:=a0i.mp (a0j.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l4 (h w' hw')];simp [hr,f,i]
    have p:=L4 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=a0i.mp (a0j.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l4 (h w' hw')];simp [hr,f,i]
    have p:=L4 ws r k w hw w' hw' j hw'_s1;rw [<- p,l.1] at f;cases f
 have x:∀ w ∈ ws,land once w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z0:∃ r,(once&&&w.a0).testBit r=true:=by
   by_contra v;push Not at v
   apply o;apply ar;intro r;have h0:(once&&&w.a0).testBit r=false:=by cases hb:(once&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw [i2,a15,h0]
  obtain ⟨r,e⟩:=z0;rw [ap,af] at e;have m:=e.2;rw [t6 (h w hw)] at m
  split_ifs at m with hr
  rw [af,a06] at m;have j:w.s1.testBit r=true:=by rw [l4 (h w hw)];simp [hr,m.1,m.2]
  have k:(g0 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,a0p,au,hr,decide_true] at ho
   cases hd:(g0 ws).testBit r <;> simp [hd] at ho ⊢
  rcases z r hr with ⟨u,hu,f,i⟩ | ⟨u,hu,f,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=a0i.mp (a0j.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l4 (h w' hw')];simp [hr,f,i]
    have p:=L4 ws r k w hw w' hw' j hw'_s1;rw [<- p,m.1] at f;cases f
  . obtain ⟨w',hw',rfl⟩:=a0i.mp (a0j.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l4 (h w' hw')];simp [hr,f,i]
    have p:=L4 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw [a08];intro w hw;unfold D7;rw [ad]
   by_cases h1:land once w.s0=0
   . exact a0d (a0e.mpr h1)
   . right;apply a0e.mpr
     by_contra h2
     exact a1q.mp q (y w hw h1) (x w hw h2)
 . rw [a0e];apply ar;intro r;rw [Tq,au]
   by_cases hr:r < pairs.length
   . simp only [hr,decide_true,a0w];rcases z r hr with ⟨u,hu,f,i⟩ | ⟨u,hu,f,i⟩
     . obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land once w.a0) 0=true:=a0e.mpr (by
        by_contra o;exact a1q.mp q hu (x w hw o))
       unfold v6;simp only [s,↓reduceIte]
       by_cases t:beq (land once w.s0) 0=true
       . simp only [t,↓reduceIte];rw [l4 (h w hw)];simp [hr,f,i]
       . simp only [t,ac,↓reduceIte];rw [l3 (h w hw)];simp [hr,f,i]
     . obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land once w.s0) 0=true:=a0e.mpr (by
        by_contra o;exact a28.mp q hu (y w hw o))
       unfold v6;simp only [t,↓reduceIte]
       by_cases s:beq (land once w.a0) 0=true
       . simp only [s,↓reduceIte];rw [l4 (h w hw)];simp [hr,f,i]
       . simp only [s,ac,↓reduceIte];rw [t6 (h w hw)];simp [hr,f,i]
   . simp only [hr,decide_false]
     cases ha:ws.any (fun w=>(v6 once w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=a0w.mp ha;unfold v6 at n
       split_ifs at n
       . rw [l4 (h w hw)] at n;simp [hr] at n
       . rw [t6 (h w hw)] at n;simp [hr] at n
       . rw [l3 (h w hw)] at n;simp [hr] at n
lemma U0 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List J} (l:(ws.map J.tt).Nodup)
  (j:∀ w ∈ ws,d5 M pairs lanes w)
  (h:i1 (e6 M) (f1 M) target nu zs (ws.map J.tt).toFinset)
  (hle:zs.length <= k) (hc:ws.length=k) :
  p4 (2^pairs.length - 1) ws=true:=by
 have f:=m4 h;rw [a00 l,a02,hc] at f
 by_cases htight:zs.length+1=k
 . have n:=A7 hp l j h (Nat.le_refl _) (by omega);refine Cz ws j (ws.map J.tt).toFinset ∅ (a16 _) (a2t _) (a2u _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) n;rw [k8,au] at i;simp only [hr,decide_true,a0w] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=true at e;rw [l3 (j w hw)] at e;simp only [hr,↓reduceDIte,af,a06] at e;exact ⟨w.tt,a0j.mpr (a0i.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have o:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,m,p⟩ :=
    T5 hp zs nu (ws.map J.tt).toFinset h (by rw [a00 l,a02,hc,o])
   exact Cz ws j R S hR hS m p
lemma Tr {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw:J} {r:List J} (z:((nw::r).map J.tt).Nodup)
  (q:∀ w ∈ nw::r,d5 M pairs lanes w)
  (h:i1 (e6 M) (f1 M) target nu zs ((nw::r).map J.tt).toFinset)
  (hle:zs.length <= k) (hc:(nw::r).length=k) :
  (beq (lor (b7 true r) nw.s0) (2^pairs.length - 1) ||
   beq (lor (b7 true r) nw.a0) (2^pairs.length - 1))=true:=by
 have o:=m4 h;rw [a00 z,a02,hc] at o
 have s:∃ R S:Finset ℕ,R ⊆ ((nw::r).map J.tt).toFinset/\S ⊆ ((nw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z1:=A7 hp z q h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map J.tt).toFinset,∅,a16 _,a2t _,a2u _,fun i hi=>?_⟩;left;have p:=congrArg (fun x=>x.testBit i) z1;rw [k8,au] at p;simp only [hi,decide_true,a0w] at p;obtain ⟨w,hw,n⟩:=p;change w.s0.testBit i=true at n;rw [l3 (q w hw)] at n;simp only [hi,↓reduceDIte,af,a06] at n;exact ⟨w.tt,a0j.mpr (a0i.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact T5 hp zs nu _ h (by rw [a00 z,a02,hc];omega)
 obtain ⟨R,S,hR,hS,z0,y⟩:=s;have e:=q nw (by simp);have j:∀ w ∈ r,d5 M pairs lanes w:=fun w hw=>q w (by simp [hw])
 have v:∀ i,pairs.length <= i->(b7 true r).testBit i=false:=fun i hi=>by
  rw [k8];simp only [a2e];intro w hw;change ¬ w.s1.testBit i=true;rw [l4 (j w hw)];simp [show ¬ i < pairs.length by omega]
 rw [ad,a0e,a0e]
 by_cases t:nw.tt ∈ R
 . left;apply ar;intro i;rw [g9,aq,au]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,ad];rcases y i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp (hR hu));rcases a0l.mp hw with rfl | f
       . right;rw [l3 e];simp [hi,m,l]
       . left;rw [k8,a0w];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l4 (j w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp (hS hu));rcases a0l.mp hw with rfl | f
       . exact absurd hu (a1q.mp z0 t)
       . left;rw [k8,a0w];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l4 (j w f)];simp [hi,m,l]
   . simp only [hi,decide_false,v i (a1i hi),al];rw [l3 e];simp [hi]
 . right;apply ar;intro i;rw [g9,aq,au]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,ad];rcases y i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp (hR hu));rcases a0l.mp hw with rfl | f
       . exact absurd hu t
       . left;rw [k8,a0w];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l4 (j w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp (hS hu));rcases a0l.mp hw with rfl | f
       . right;rw [t6 e];simp [hi,m,l]
       . left;rw [k8,a0w];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l4 (j w f)];simp [hi,m,l]
   . simp only [hi,decide_false,v i (a1i hi),al];rw [t6 e];simp [hi]
lemma Dn {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw kw:J} {r:List J} (z1:((nw::kw::r).map J.tt).Nodup)
  (t:∀ w ∈ nw::kw::r,d5 M pairs lanes w)
  (h:i1 (e6 M) (f1 M) target nu zs ((nw::kw::r).map J.tt).toFinset)
  (hle:zs.length <= k) (hc:(nw::kw::r).length=k) :
  u7 (2^pairs.length - 1) (b7 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have q:=m4 h;rw [a00 z1,a02,hc] at q
 have y:∃ R S:Finset ℕ,R ⊆ ((nw::kw::r).map J.tt).toFinset/\S ⊆ ((nw::kw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z2:=A7 hp z1 t h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map J.tt).toFinset,∅,a16 _,a2t _,a2u _,fun i hi=>?_⟩;left;have v:=congrArg (fun x=>x.testBit i) z2;rw [k8,au] at v;simp only [hi,decide_true,a0w] at v;obtain ⟨w,hw,m⟩:=v;change w.s0.testBit i=true at m;rw [l3 (t w hw)] at m;simp only [hi,↓reduceDIte,af,a06] at m;exact ⟨w.tt,a0j.mpr (a0i.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact T5 hp zs nu _ h (by rw [a00 z1,a02,hc];omega)
 obtain ⟨R,S,hR,hS,l,zb⟩:=y;have e:=t nw (by simp);have f:=t kw (by simp);have n:∀ w ∈ r,d5 M pairs lanes w:=fun w hw=>t w (by simp [hw])
 have za:∀ i,pairs.length <= i->(b7 true r).testBit i=false:=fun i hi=>by
  rw [k8];simp only [a2e];intro w hw;change ¬ w.s1.testBit i=true;rw [l4 (n w hw)];simp [show ¬ i < pairs.length by omega]
 have j:∀ (b1 b2:Bool),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (b7 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^pairs.length - 1:=by
  intro b1 b2 zc zd ze zf;apply ar;intro i;rw [g9,g9,aq,aq,au]
  by_cases hi:i < pairs.length
  . simp only [hi,decide_true,ad];rcases zb i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp (hR hu));rcases a0l.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (zd rfl)
        . left;right;simp only [↓reduceIte,ac];rw [l3 e];simp [hi,p,o]
      . rcases a0l.mp hw' with rfl | s
        . cases b2;· exact absurd hu (zf rfl)
          . right;simp only [↓reduceIte,ac];rw [l3 f];simp [hi,p,o]
        . left;left;rw [k8,a0w];refine ⟨w,s,?_⟩;change w.s1.testBit i=true;rw [l4 (n w s)];simp [hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp (hS hu));rcases a0l.mp hw with rfl | hw'
      . cases b1;· left;right;simp only [↓reduceIte,ac];rw [t6 e];simp [hi,p,o]
        . exact absurd hu (zc rfl)
      . rcases a0l.mp hw' with rfl | s
        . cases b2;· right;simp only [↓reduceIte,ac];rw [t6 f];simp [hi,p,o]
          . exact absurd hu (ze rfl)
        . left;left;rw [k8,a0w];refine ⟨w,s,?_⟩;change w.s1.testBit i=true;rw [l4 (n w s)];simp [hi,p,o]
  . simp only [hi,decide_false,za i (a1i hi),al]
    cases b1 <;> cases b2 <;> simp only [↓reduceIte,ac]
    . rw [t6 e,t6 f];simp [hi]
    . rw [t6 e,l3 f];simp [hi]
    . rw [l3 e,t6 f];simp [hi]
    . rw [l3 e,l3 f];simp [hi]
 unfold u7;simp only [a7,d6,ad,a0e]
 by_cases z:nw.tt ∈ R <;> by_cases z0:kw.tt ∈ R
 . left;exact j true true (fun _=>a1q.mp l z) (by simp) (fun _=>a1q.mp l z0) (by simp)
 . right;left;exact j true false (fun _=>a1q.mp l z) (by simp) (by simp) (fun _=>z0)
 . right;right;left;exact j false true (by simp) (fun _=>z) (fun _=>a1q.mp l z0) (by simp)
 . right;right;right;exact j false false (by simp) (fun _=>z) (by simp) (fun _=>z0)
lemma U5 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (k:(ws.map J.tt).Nodup)
  (h:i1 (e6 M) (f1 M) target nb.toNat zs (ws.map J.tt).toFinset) (t:zs.length <= 1) :
  r8 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=L3 k h;simp [r8,d6,ha]
 | cons z zs =>
  have q:zs=[]:=a2h (by simp only [a0r] at t;omega);subst q
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,v,rfl,hz⟩,j,hs,rfl⟩,f⟩ |
            ⟨o,⟨A,e,⟨a,rfl,hz⟩,j,hs,rfl⟩,f⟩⟩
  . change insert z e={target} at f;have l:z ∉ e:=fun hm=>j (hs ▸ a0v _ hm)
    have n:e=∅:=by
     have hc:=congrArg Finset.card f;rw [a0n l,a1d] at hc;exact a29.mp (by omega)
    subst n;have m:z=target:=a3a (by simpa using f);subst m;have hs':(ws.map J.tt).toFinset={a,b}:=by simpa using hs
    have p:ws.length=2:=by
     rw [<- a02 J.tt,<- a00 k,hs',a3b v]
    match ws,p,hs' with
    | [x,y],_,hs' =>
     have i:({x.tt,y.tt}:Finset ℕ)={a,b}:=by simpa using hs'
     have r:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:Finset ℕ):=i ▸ by simp
      have hy:y.tt ∈ ({a,b}:Finset ℕ):=i ▸ by simp
      simp only [a0g,a0m] at hx hy;have s:x.tt≠y.tt:=by simpa using (a0u.mp k).1
      rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) s | exact a0d ⟨h1,h2⟩ | exact a0c ⟨h1,h2⟩
     simp only [e6,a0k,a0g,a0m] at hz;rcases r with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [r8,d6,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only [r8,d6,ad,a0e,i2];left;rw [h1,h2,a0y,<- he]
       . simp only [r8,d6,ad,a0e,g9];right;rw [h1,h2,a0o,<- he]
  . cases nb with
    | false=>simp at o
    | true =>
     change insert z e={target} at f;have l:z ∉ e:=fun hm=>j (hs ▸ a0v _ hm)
     have n:e=∅:=by
      have hc:=congrArg Finset.card f;rw [a0n l,a1d] at hc;exact a29.mp (by omega)
     subst n;have m:z=target:=a3a (by simpa using f);subst m;have hs':(ws.map J.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=L3 k hs';simp only [f1,a0k,a0m] at hz
     have u:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [<- a2q] using this.symm
     simp [r8,d6,hx,u]
lemma Dg {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (qd:(ws.map J.tt).Nodup) (zr:∀ w ∈ ws,w.tt&&&M=w.tt) (qb:target≠0) (qa:target≠M)
  (h:i1 (e6 M) (f1 M) target nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length <= 2) :
  v8 nb M target (M^^^target) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply ar;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only [ap,a0p,a15] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
  . apply ar;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only [ap,aq,a0p] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
 by_cases h1:zs.length <= 1
 . have zu:=U5 qd h h1
   cases ws with
   | nil=>simp [r8] at zu
   | cons a t =>
    cases t with
    | nil=>simpa [v8,r8] using zu
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [r8,d6,ad,a0e] at zu;simp only [v8,a7,d6,ad,a0e];rcases zu with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [r8] at zu
 . have zw:zs.length=2:=by omega
   have zc:=m4 h;rw [a00 qd,a02,zw] at zc
   match zs,zw with
   | [z1,z2],_ =>
    have qv:∃ isU1 isU2 s1 g2,
      isU1.toNat+isU2.toNat <= nb.toNat /\
      o9 (e6 M) (f1 M) isU1 (ws.map J.tt).toFinset z1 s1 /\
      o9 (e6 M) (f1 M) isU2 s1 z2 g2/\g2={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨g2,⟨zh,zb⟩ | ⟨qu,zh,zb⟩⟩⟩ | ⟨qw,hs1,⟨g2,⟨zh,zb⟩ | ⟨qu,zh,zb⟩⟩⟩⟩
     . exact ⟨false,false,s1,g2,by simp,hs1,zh,zb⟩
     . exact ⟨false,true,s1,g2,by simp;omega,hs1,zh,zb⟩
     . exact ⟨true,false,s1,g2,by simp;omega,hs1,zh,zb⟩
     . exact ⟨true,true,s1,g2,by cases nb <;> simp at qw qu,hs1,zh,zb⟩
    obtain ⟨isU1,isU2,s1,g2,zf,⟨A1,rest1,s,qk,hs0,rfl⟩,⟨A2,zp,o,qj,hs1,rfl⟩,zb⟩:=qv;have qr:z2 ∉ zp:=fun hm=>qj (hs1 ▸ a0v _ hm)
    have qt:zp=∅:=by
     have hc:=congrArg Finset.card zb;rw [a0n qr,a1d] at hc;exact a29.mp (by omega)
    subst qt;have hz2g:z2=target:=a3a (by simpa using zb);subst z2;have hs1':insert z1 rest1=A2:=by simpa using hs1
    have zj:z1 ∉ rest1:=fun hm=>qk (hs0 ▸ a0v _ hm)
    have zz:ws≠[]:=by
     intro he;subst he;simp only [List.map_nil,List.toFinset_nil] at hs0
     cases isU1
     . rcases s with ⟨a,_,_,rfl,_⟩;exact absurd (hs0 ▸ a0x _ (by simp):a ∈ (∅:Finset ℕ)) (a26 a)
     . rcases s with ⟨a,rfl,_⟩;exact absurd (hs0 ▸ a0x _ (by simp):a ∈ (∅:Finset ℕ)) (a26 a)
    match ws,zc,zz with
    | [x],_,_ =>
     have zm:({x.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     cases isU1 with
     | false =>
      exfalso;rcases s with ⟨a,b,zy,rfl,_⟩;have ha:a ∈ ({x.tt}:Finset ℕ):=zm ▸ a0x _ (by simp);have hb:b ∈ ({x.tt}:Finset ℕ):=zm ▸ a0x _ (by simp);simp only [a0m] at ha hb;exact zy (ha.trans hb.symm)
     | true =>
      rcases s with ⟨a,rfl,za⟩;have qs:x.tt=a:=(a0m.mp (zm ▸ a0x _ (by simp))).symm;have e:z1=M^^^a:=a0m.mp (a0k.mp za).1
      have zt:rest1 ⊆ {a}:=fun u hu=>by
       have:u ∈ ({x.tt}:Finset ℕ):=zm ▸ a0v _ hu;simpa [qs] using this
      cases isU2 with
      | false =>
       exfalso;rcases o with ⟨u,v,z,rfl,l⟩;have zq:({u,v}:Finset ℕ) ⊆ {z1,a}:=hs1' ▸ a1h z1 zt;have hu:u=z1\/u=a:=by simpa using zq (by simp)
       have hv:v=z1\/v=a:=by simpa using zq (by simp)
       have m:(u=z1/\v=a)\/(u=a/\v=z1):=by
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
         first | exact absurd rfl z | exact a0d ⟨rfl,rfl⟩ | exact a0c ⟨rfl,rfl⟩
       have z0:=j a (qs ▸ zr x (by simp));simp only [e6,a0k,a0g,a0m] at l;rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . rcases l.1 with h | h
         . exact qb (h.trans (e ▸ z0.1))
         . exact qa (h.trans (e ▸ z0.2))
       . rcases l.1 with h | h
         . exact qb (h.trans (a0y _ _ ▸ e ▸ z0.1))
         . exact qa (h.trans (a0o _ _ ▸ e ▸ z0.2))
      | true =>
       cases nb <;> simp at zf
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (a0u.mp qd).1
     have qh:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have i:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [<- qh] at hu;simpa only [a0g,a0m] using hu
     cases isU1 with
     | false =>
      rcases s with ⟨a,b,zy,rfl,za⟩
      have qf:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
       have ha:=i a (a0x _ (by simp));have hb:=i b (a0x _ (by simp))
       rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl zy | exact a0d ⟨rfl,rfl⟩ | exact a0c ⟨rfl,rfl⟩
      have zl:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
       simp only [e6,a0k,a0g,a0m] at za;rcases qf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . exact za.1
       . rcases za.1 with h | h
         . left;rw [h,a0y]
         . right;rw [h,a0o]
      cases isU2 with
      | false =>
       rcases o with ⟨u,v,z,rfl,l⟩
       have zd:z1=u\/z1=v:=by
        have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ a1l _ _;simpa using this
       have ze:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
        rcases zd with rfl | rfl
        . have hv:v ∈ rest1:=(a0g.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left z.symm;exact ⟨v,i v (a0v _ hv),a0d ⟨rfl,rfl⟩⟩
        . have hu:u ∈ rest1:=(a0g.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left z;exact ⟨u,i u (a0v _ hu),a0c ⟨rfl,rfl⟩⟩
       obtain ⟨w,hw,zi⟩:=ze;simp only [e6,a0k,a0g,a0m] at l
       have zg:target=z1&&&w\/target=z1|||w:=by
        rcases zi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw [h,a0y]
          . right;rw [h,a0o]
       have f:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩ <;> (apply ar;intro r;simp only [ap,aq];cases p.testBit r <;> cases q.testBit r <;> rfl)
       simp only [v8,a7,d6,ad,a0e,i2,g9];rcases zl with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases zg with h | h
       . right;right;left;rw [h,(f x.tt y.tt).1]
       . left;rw [h,(f x.tt y.tt).2.1]
       . right;right;left;rw [h,a0y x.tt y.tt,(f y.tt x.tt).1,a0y]
       . right;left;rw [h,a0y x.tt y.tt,(f y.tt x.tt).2.1]
       . left;rw [h,(f x.tt y.tt).2.2.1]
       . right;right;right;left;rw [h,(f x.tt y.tt).2.2.2]
       . right;left;rw [h,a0o x.tt y.tt,(f y.tt x.tt).2.2.1]
       . right;right;right;left;rw [h,a0o x.tt y.tt,(f y.tt x.tt).2.2.2,a0o]
      | true =>
       cases nb with
       | false=>simp at zf
       | true =>
        rcases o with ⟨u,rfl,l⟩;have qi:z1=u:=a0m.mp (hs1' ▸ a1l z1 rest1)
        have zk:z1=M^^^target:=by
         have h1:=a0m.mp (a0k.mp l).1;rw [<- qi] at h1;have:=congrArg (M^^^·) h1;simpa [<- a2q] using this.symm
        simp only [v8,a7,d6,ad,a0e,i2,g9,q4];rcases zl with he | he
        . right;right;right;right;left;exact he.symm.trans zk
        . right;right;right;right;right;left;exact he.symm.trans zk
     | true =>
      cases nb with
      | false=>simp at zf
      | true =>
       cases isU2 with
       | true=>simp at zf
       | false =>
        rcases s with ⟨a,rfl,za⟩;rcases o with ⟨u,v,z,rfl,l⟩;have qp:a=x.tt\/a=y.tt:=i a (a0x _ (by simp));have e:z1=M^^^a:=a0m.mp (a0k.mp za).1
        have zd:z1=u\/z1=v:=by
         have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ a1l _ _;simpa using this
        have ze:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
         rcases zd with rfl | rfl
         . have hv:v ∈ rest1:=(a0g.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left z.symm;exact ⟨v,i v (a0v _ hv),a0d ⟨rfl,rfl⟩⟩
         . have hu:u ∈ rest1:=(a0g.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left z;exact ⟨u,i u (a0v _ hu),a0c ⟨rfl,rfl⟩⟩
        obtain ⟨w,hw,zi⟩:=ze;simp only [e6,a0k,a0g,a0m] at l
        have zg:target=z1&&&w\/target=z1|||w:=by
         rcases zi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact l.1
         . rcases l.1 with h | h
           . left;rw [h,a0y]
           . right;rw [h,a0o]
        simp only [v8,a7,d6,ad,a0e,i2,g9,q4];rcases qp with rfl | rfl <;> rcases hw with rfl | rfl
        . exfalso;have z0:=j x.tt (zr x (by simp));rcases zg with h | h
          . exact qb (h.trans (e ▸ z0.1))
          . exact qa (h.trans (e ▸ z0.2))
        . rcases zg with h | h
          . right;right;right;right;right;right;left;exact (e ▸ h).symm
          . right;right;right;right;right;right;right;left;exact (e ▸ h).symm
        . rcases zg with h | h
          . right;right;right;right;right;right;right;right;left;rw [a0y];exact (e ▸ h).symm
          . right;right;right;right;right;right;right;right;right;rw [a0o];exact (e ▸ h).symm
        . exfalso;have z0:=j y.tt (zr y (by simp));rcases zg with h | h
          . exact qb (h.trans (e ▸ z0.1))
          . exact qa (h.trans (e ▸ z0.2))
    | [x,y,w],_,_ =>
     have zv:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=a0u.mp qd;have h2:=a0u.mp h1.2;exact ⟨fun he=>h1.1 (by simp [he]),fun he=>h1.1 (by simp [he]),fun he=>h2.1 (by simp [he])⟩
     have qg:({x.tt,y.tt,w.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have zo:(A1 ∪ rest1).card=3:=by
      rw [<- qg,a0n (by simp [zv.1,zv.2.1]),
        a0n (by simp [zv.2.2]),a1d]
     cases isU1 with
     | true =>
      exfalso;rcases s with ⟨a,rfl,_⟩
      have zn:rest1.card <= 1:=by
       cases isU2
       . rcases o with ⟨u,v,z,rfl,_⟩;have qm:(insert z1 rest1).card=2:=by rw [hs1',a3b z]
         rw [a0n zj] at qm;omega
       . rcases o with ⟨u,rfl,_⟩;have qn:(insert z1 rest1).card=1:=by rw [hs1',a1d]
         rw [a0n zj] at qn;omega
      have hu:=a1k ({a}:Finset ℕ) rest1;rw [a1d] at hu;omega
     | false =>
      rcases s with ⟨a,b,zy,rfl,za⟩
      cases isU2 with
      | true =>
       exfalso;rcases o with ⟨u,rfl,_⟩;have qn:(insert z1 rest1).card=1:=by rw [hs1',a1d]
       rw [a0n zj] at qn;have hr0:rest1.card=0:=by omega
       have hu:=a1k ({a,b}:Finset ℕ) rest1;have h2:=a1o a {b};simp at h2;omega
      | false =>
       rcases o with ⟨u,v,z,rfl,l⟩
       have zn:rest1.card=1:=by
        have qm:(insert z1 rest1).card=2:=by rw [hs1',a3b z]
        rw [a0n zj] at qm;omega
       obtain ⟨c,ql⟩:=Finset.card_eq_one.mp zn;subst ql
       have m:(u=z1/\v=c)\/(u=c/\v=z1):=by
        have h1:u ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        have h2:v ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        simp only [a0g,a0m] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
         first | exact absurd rfl z | exact a0d ⟨rfl,rfl⟩ | exact a0c ⟨rfl,rfl⟩
       have zx:({a,b,c}:Finset ℕ)={x.tt,y.tt,w.tt}:=by
        rw [qg];ext q;simp only [a12,a0g,a0m];tauto
       have qq:a≠c:=by
        intro he;subst he;have:({a,b}:Finset ℕ) ∪ {a}={a,b}:=by ext q;simp
        rw [this] at zo;have:=a1o a {b};simp at this;omega
       have qo:b≠c:=by
        intro he;subst he;have:({a,b}:Finset ℕ) ∪ {b}={a,b}:=by ext q;simp
        rw [this] at zo;have:=a1o a {b};simp at this;omega
       have qc:(c=w.tt/\((a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt))) \/
              (c=y.tt/\((a=x.tt/\b=w.tt)\/(a=w.tt/\b=x.tt))) \/
              (c=x.tt/\((a=y.tt/\b=w.tt)\/(a=w.tt/\b=y.tt))):=by
        have ha:a ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=zx ▸ by simp
        have hb:b ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=zx ▸ by simp
        have hc':c ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=zx ▸ by simp
        simp only [a0g,a0m] at ha hb hc'
        rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
         first
         | exact absurd rfl zy
         | exact absurd rfl qq
         | exact absurd rfl qo
         | exact a0d ⟨rfl,a0d ⟨rfl,rfl⟩⟩
         | exact a0d ⟨rfl,a0c ⟨rfl,rfl⟩⟩
         | exact a0c (a0d ⟨rfl,a0d ⟨rfl,rfl⟩⟩)
         | exact a0c (a0d ⟨rfl,a0c ⟨rfl,rfl⟩⟩)
         | exact a0c (a0c ⟨rfl,a0d ⟨rfl,rfl⟩⟩)
         | exact a0c (a0c ⟨rfl,a0c ⟨rfl,rfl⟩⟩)
       simp only [e6,a0k,a0g,a0m] at za l
       have zg:target=z1&&&c\/target=z1|||c:=by
        rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw [h,a0y]
          . right;rw [h,a0o]
       simp only [v8,a7,d6,ad,a0e,i2,g9]
       have qe:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
         (p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
         (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
        refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
         (apply ar;intro k;simp only [ap,aq];
          cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
       rcases qc with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
        rcases za.1 with rfl | rfl <;> rcases zg with h | h
       all_goals
        try (rw [a0y y.tt x.tt] at h)
        try (rw [a0o y.tt x.tt] at h)
        try (rw [a0y w.tt x.tt] at h)
        try (rw [a0o w.tt x.tt] at h)
        try (rw [a0y w.tt y.tt] at h)
        try (rw [a0o w.tt y.tt] at h)
        try (rw [(qe x.tt y.tt w.tt).2.2.1] at h)
        try (rw [(qe x.tt y.tt w.tt).2.2.2.1] at h)
        try (rw [(qe x.tt y.tt w.tt).2.2.2.2.1] at h)
        try (rw [(qe x.tt y.tt w.tt).2.2.2.2.2] at h)
        simp [<- h]
    | _::_::_::_::_,hc,_=>simp only [a0r] at hc;omega
def g4 (ws:List J) (l:ℕ):ℕ:=(ws.map fun w=>b6 w.c l).sum
lemma Ss {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (k:(ws.map J.tt).Nodup) (i:∀ w ∈ ws,d5 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  g4 ws l <= ((ws.map J.tt).toFinset.filter (fun t=>f0 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [g4]
 | cons w e ih =>
  have hnd':=a0u.mp k;have f:=i w (by simp);have h:∀ x ∈ e,d5 M pairs lanes x:=fun x hx=>i x (a1x _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(o4 f).2 l hl;simp only [g4,a04,a1t,a17,a2p]
  have j:w.tt ∉ (e.map J.tt).toFinset.filter (fun t=>f0 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (a0j.mp (a0k.mp hm).1)
  by_cases hf:f0 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,a0n j];unfold g4 at iht;omega
  . have n:b6 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only [hf,n,Nat.zero_add];exact iht
def p0 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List J):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  b6 pz l <= 62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu <= 1 /\
   k9 (e6 M_l) (f1 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,i9 M_l av (w.tt&&&M_l)) /\
   b6 pz l+lb_l+g4 ws l=32+u+k
lemma Tc {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k nu1 nu2 pz:ℕ} {ws:List J}
  (h:p0 avM_fn lanes k nu2 pz ws) (hle:nu1 <= nu2) :
  p0 avM_fn lanes k nu1 pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨i,u,un,av,hun,hr,f,e⟩:=h.2 l hl;exact ⟨i,u,un,av,by omega,hr,f,e⟩
lemma F8 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (r:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j2 (e6 p.1) (f1 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:List ℕ} {ws:List J}
  (z1:(ws.map J.tt).Nodup) (x:∀ w ∈ ws,d5 M pairs lanes w)
  (j:p0 avM_fn lanes k nu pz ws)
  (z:i1 (e6 M) (f1 M) target nu zs (ws.map J.tt).toFinset) (hle:zs.length <= k) :
  pz&&&g3 lanes.length=g3 lanes.length:=by
 rw [x3 lanes.length pz j.1];intro l hl
 have s:lanes.getD l (0,0) ∈ lanes:=by
  rw [a05,a1g hl];exact a01 hl
 obtain ⟨e,o,n,hlb1,z0⟩:=r _ s;obtain ⟨_,u,un,av,y,q,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map J.tt).toFinset,i9 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp ht);exact h w hw
 obtain ⟨m,hm_le,v⟩:=Cq e o n zs nu (ws.map J.tt).toFinset av z i;have f:=Dm q v
 have hge_lb:(lanes.getD l (0,0)).2 <= u+m:=by
  by_contra hlt
  exact z0 (M4 f (by omega) y)
 have hfc:=Ss z1 x hl;omega
lemma So {j m60 i:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws k:List J} {a b:J} :
  ∀ (l1 acc:List J) (accCut:ℕ) (e:List J) (c:h8),
   (c ∈ j0 j m60 i d f sz ls pz ws a b (e4 d a) (e4 d b)
      (lor accCut (b7 d l1)) (g5 k (l1.reverse++acc) e) e false \/
    c ∈ j0 j m60 i d f sz ls pz ws a b (e4 d a) (e4 d b)
      (lor accCut (b7 d l1)) (g5 k (l1.reverse++acc) e) e true) ->
   c ∈ j1 j m60 i d f sz ls pz ws a (e4 d a) k (l1++(b::e)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut e c hc;simp only [a2i,j1,a1e,a3c,y3,g9,a1r] at hc ⊢;rcases hc with h | h
  . exact a0d (a0d h)
  . exact a0d (a0c h)
 | cons y ys ih =>
  intro acc accCut e c hc;simp only [a2d,j1,a1e];right;apply ih (y::acc) (lor accCut (e4 d y)) e c;simpa [a0t,a0s,m0,g9,a1b] using hc
lemma Sp {i m60 h:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws:List J} {a b:J} :
  ∀ (l0 acc:List J) (accCut:ℕ) (l1 e:List J) (c:h8),
   (c ∈ j0 i m60 h d f sz ls pz ws a b (e4 d a) (e4 d b)
      (lor (lor accCut (b7 d l0)) (b7 d l1)) (g5 (l0.reverse++acc) l1.reverse e) e false \/
    c ∈ j0 i m60 h d f sz ls pz ws a b (e4 d a) (e4 d b)
      (lor (lor accCut (b7 d l0)) (b7 d l1)) (g5 (l0.reverse++acc) l1.reverse e) e true) ->
   c ∈ i0 i m60 h d f sz ls pz ws (l0++(a::(l1++(b::e)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 e c hc;simp only [a2i,i0,a1e,a3c,y3,g9,a1r] at hc ⊢;left;exact So l1 [] accCut e c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 e c hc;simp only [a2d,i0,a1e];right;apply ih (y::acc) (lor accCut (e4 d y)) l1 e c;simpa [a0t,a0s,m0,g9,a1b] using hc
lemma Tw {i m60 h:ℕ} {f sz ls pz:ℕ} {ws:List J} {a:J} :
  ∀ (l0 acc:List J) (accCut:ℕ) (e:List J) (c:h8),
   c ∈ D1 i m60 h f sz ls pz ws a (lor accCut (b7 false l0)) ((l0.reverse++acc).reverse++e) e ->
   c ∈ r9 i m60 h f sz ls pz ws (l0++(a::e)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut e c hc;simp only [a2i,r9,a1e,a3c,y3,g9,a1r] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro acc accCut e c hc;simp only [a2d,r9,a1e];right;apply ih (y::acc) (lor accCut y.s0) e c;simpa [a0t,a0s,m0,e4,g9,a1b] using hc
lemma Dv {l1 l2:List J} (hp:l1.Perm l2) (l:ℕ):g4 l1 l=g4 l2 l :=
 (hp.map _).sum_eq
lemma Sc {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:List J} {a b nw:J} (n:Bool)
  (m:d5 M pairs lanes a) (o:d5 M pairs lanes b)
  (t:nw.tt=if n then a.tt|||b.tt else a.tt&&&b.tt)
  (za:nw.c=(if n then a.a&&&b.a else a.a|||b.a)|||(if n then a.b|||b.b else a.b&&&b.b))
  (zl:nw.tt ∈ e6 M a.tt b.tt)
  (y:ws.Perm (a::b::r))
  (zb:p0 avM_fn lanes (k+1) nu pz ws)
  (zh:∀ l < lanes.length,32 <= b6 pz l)
  (keepA keepB:Bool) :
  let pz0:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match keepA,keepB with
   | false,false=>pz0
   | true,false=>pz0 - a.c
   | false,true=>pz0 - b.c
   | true,true=>(pz0 - a.c) - b.c
  let cws:=match keepA,keepB with
   | false,false=>nw::r
   | true,false=>nw::a::r
   | false,true=>nw::b::r
   | true,true=>nw::a::b::r
  p0 avM_fn lanes k nu pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b6 pz0 l <= 62 /\
   b6 pz0 l+b6 nw.c l=b6 pz l+b6 (a.c&&&b.c) l):=by
 have h:=o4 m;have i:=o4 o;have zj:a.c&&&b.c < 64^lanes.length:=r3 h.1
 have zk:nw.c < 64^lanes.length:=by
  rw [za];cases n <;> simp only [↓reduceIte,ac]
  . exact q7 (q7 m.ha.1 o.ha.1) (r3 m.hb.1)
  . exact q7 (r3 m.ha.1) (q7 m.hb.1 o.hb.1)
 have z:∀ l < lanes.length,b6 nw.c l <= 1:=by
  intro l hl;rw [za];have h1:=(m.ha.2 l hl).1;have h2:=(m.hb.2 l hl).1;have h3:=(o.ha.2 l hl).1;have h4:=(o.hb.2 l hl).1
  cases n <;> simp only [↓reduceIte,ac,t7,o8]
  . exact Ub h1 h2 h3 h4
  . exact Ug h1 h2 h3 h4
 have zd:∀ l < lanes.length,b6 (a.c&&&b.c) l <= 1:=by
  intro l hl;rw [t7];have h1:=(h.2 l hl).1;have h2:=(i.2 l hl).1;exact (N1 h1 h2).1
 have zi:=T9 lanes.length pz (a.c&&&b.c) zb.1 zj (fun l hl=>by
  have:=(zb.2 l hl).1;have:=zd l hl;omega)
 have p:=k7 lanes.length (pz+(a.c&&&b.c)) nw.c zi.1 zk (fun l hl=>by
  rw [zi.2 l hl];have:=zh l hl;have:=z l hl;omega)
 have zx:=Sl m o n
 have e:∀ l < lanes.length,b6 ((pz+(a.c&&&b.c)) - nw.c) l <= 62 /\
   31 <= b6 ((pz+(a.c&&&b.c)) - nw.c) l /\
   b6 ((pz+(a.c&&&b.c)) - nw.c) l+b6 nw.c l=b6 pz l+b6 (a.c&&&b.c) l:=by
  intro l hl;rw [p.2 l hl,zi.2 l hl];have zr:=(zb.2 l hl).1;have h32:=zh l hl;have hcz:=z l hl;have hle_cz:b6 (a.c&&&b.c) l <= b6 nw.c l:=by rw [za];exact zx l hl
  omega
 have j:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1;let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu <= 1 /\
    k9 (e6 M_l) (f1 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),i9 M_l av' (w.tt&&&M_l)) /\
    b6 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+g4 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zo,z2,f,heq⟩:=zb.2 l hl;have s:a ∈ ws:=y.mem_iff.mpr (by simp);have q:b ∈ ws:=y.mem_iff.mpr (by simp);have z1:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp [hx])
  have hsum_ws:g4 ws l=b6 a.c l+b6 b.c l+g4 r l:=by
   rw [Dv y l];simp only [g4,a04,a1t];omega
  have hsum_nwr:g4 (nw::r) l=b6 nw.c l+g4 r l:=by
   simp only [g4,a04,a1t]
  have ⟨_,_,zg⟩:=e l hl;have zu:=(h.2 l hl).1;have zt:=(i.2 l hl).1
  by_cases v:b6 a.c l=0/\b6 b.c l=0
  . rcases Dc av (f a s) (f b q) zl with z0 | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zo,Cy z2,?_,?_⟩
      . intro w hw;simp only [a0l] at hw;rcases hw with rfl | hwa | hwb | zf
        . exact z0
        . rw [hwa];exact f a s
        . rw [hwb];exact f b q
        . exact f w (z1 w zf)
      . have zv:b6 (a.c&&&b.c) l=0:=by rw [t7,v.1,v.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,zo,Da z2 ha' hb' hab' hz',?_,?_⟩
      . intro w hw;simp only [a0l] at hw;rcases hw with rfl | hwa | hwb | zf
        . exact a0c (a0c (a1l _ _))
        . rw [hwa];rcases f a s with h0 | h1 | hm
          . exact a0d h0
          . exact a0c (a0d h1)
          . exact a0c (a0c (a1p hm))
        . rw [hwb];rcases f b q with h0 | h1 | hm
          . exact a0d h0
          . exact a0c (a0d h1)
          . exact a0c (a0c (a1p hm))
        . rcases f w (z1 w zf) with h0 | h1 | hm
          . exact a0d h0
          . exact a0c (a0d h1)
          . exact a0c (a0c (a1p hm))
      . have zv:b6 (a.c&&&b.c) l=0:=by rw [t7,v.1,v.2];rfl
        omega
  . have zn:b6 a.c l=1\/b6 b.c l=1:=by omega
    have z0:i9 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases zn with zq | zp
     . rcases (r4 _ _).mp ((h.2 l hl).2 zq) with h0 | h1
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [q2,h0];left;simp
         . rw [q8,h0,Nat.zero_or];exact f b q
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [q2,h1,a0y,a03,a07];exact f b q
         . rw [q8,h1,a0o,x6 (by rw [a03,a07])];right;left;rfl
     . rcases (r4 _ _).mp ((i.2 l hl).2 zp) with h0 | h1
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [q2,h0];left;simp
         . rw [q8,h0,a1r];exact f a s
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [q2,h1,a03,a07];exact f a s
         . rw [q8,h1,x6 (by rw [a03,a07])];right;left;rfl
    refine ⟨u,un,av,zo,z2,?_,?_⟩
    . intro w hw;simp only [a0l] at hw;rcases hw with rfl | hwa | hwb | zf
      . exact z0
      . rw [hwa];exact f a s
      . rw [hwb];exact f b q
      . exact f w (z1 w zf)
    . have hrel:=(Ua zu zt).2 zn;rw [t7] at zg;omega
 refine ⟨?_,p.1,fun l hl=>⟨(e l hl).1,(e l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨p.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;exact ⟨(e l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [a0l] at hw ⊢;tauto),heq'⟩
 . have zs:=k7 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c p.1 i.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(i.2 l hl).1;omega)
   refine ⟨zs.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zr:=(e l hl).1;have zw:=(e l hl).2.1;have zp:=(i.2 l hl).1;rw [zs.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [a0l] at hw ⊢;tauto),?_⟩
   have ze:g4 (nw::b::r) l=b6 b.c l+g4 (nw::r) l:=by
    simp only [g4,a04,a1t];omega
   dsimp only at heq' ⊢;rw [ze];omega
 . have zc:=k7 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c p.1 h.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zc.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zr:=(e l hl).1;have zw:=(e l hl).2.1;have zq:=(h.2 l hl).1;rw [zc.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [a0l] at hw ⊢;tauto),?_⟩
   have ze:g4 (nw::a::r) l=b6 a.c l+g4 (nw::r) l:=by
    simp only [g4,a04,a1t];omega
   dsimp only at heq' ⊢;rw [ze];omega
 . have zc:=k7 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c p.1 h.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(h.2 l hl).1;omega)
   have zm:=k7 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zc.1 i.1
    (fun l hl=>by rw [zc.2 l hl];have:=(e l hl).2.1;have:=(h.2 l hl).1;have:=(i.2 l hl).1;omega)
   refine ⟨zm.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zr:=(e l hl).1;have zw:=(e l hl).2.1;have zq:=(h.2 l hl).1;have zp:=(i.2 l hl).1;rw [zm.2 l hl,zc.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have ze:g4 (nw::a::b::r) l=b6 a.c l+b6 b.c l+g4 (nw::r) l:=by
    simp only [g4,a04,a1t];omega
   dsimp only at heq' ⊢;rw [ze];omega
lemma Si {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (v:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List J} {a nw:J}
  (z2:d5 M pairs lanes a)
  (z0:nw.tt=M^^^a.tt) (za:nw.c=a.c)
  (z:nw.tt ∈ f1 M a.tt)
  (t:ws.Perm (a::r))
  (n:p0 avM_fn lanes (k+1) 1 pz ws)
  (j:∀ l < lanes.length,32 <= b6 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  p0 avM_fn lanes k 0 pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b6 pz0 l <= 62/\b6 pz0 l=b6 pz l - b6 a.c l):=by
 have h:=o4 z2
 have e:=k7 lanes.length pz a.c n.1 h.1 (fun l hl=>by
  have:=j l hl;have:=(h.2 l hl).1;omega)
 have i:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1;let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0 <= 1 /\
    k9 (e6 M_l) (f1 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),i9 M_l av' (w.tt&&&M_l)) /\
    b6 (pz - a.c) l+lb_l+g4 (nw::r) l=32+u'+k:=by
  intro l hl
  have z1:lanes.getD l (0,0) ∈ lanes:=by
   rw [a05,a1g hl];exact a01 hl
  obtain ⟨_,u,un,av,hun,s,f,heq⟩:=n.2 l hl;have m:a ∈ ws:=t.mem_iff.mpr (by simp);have q:∀ x ∈ r,x ∈ ws:=fun x hx=>t.mem_iff.mpr (by simp [hx])
  have hsum_ws:g4 ws l=b6 a.c l+g4 r l:=by
   rw [Dv t l];simp only [g4,a04,a1t]
  have hsum_nwr:g4 (nw::r) l=b6 a.c l+g4 r l:=by
   simp only [g4,a04,a1t,za]
  have hca1:=(h.2 l hl).1;have zc:=j l hl;rw [e.2 l hl]
  by_cases hca0:b6 a.c l=0
  . rcases Dd (v _ z1) av (f a m) z with o | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Cy s,?_,by omega⟩;intro w hw;simp only [a0l] at hw;rcases hw with rfl | hwa | y
      . exact o
      . rw [hwa];exact f a m
      . exact f w (q w y)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,Db s ha' hz',?_,by omega⟩;intro w hw;simp only [a0l] at hw;rcases hw with rfl | hwa | y
      . exact a0c (a0c (a1l _ _))
      . rw [hwa];rcases f a m with h0 | h1 | hm
        . exact a0d h0
        . exact a0c (a0d h1)
        . exact a0c (a0c (a1p hm))
      . rcases f w (q w y) with h0 | h1 | hm
        . exact a0d h0
        . exact a0c (a0d h1)
        . exact a0c (a0c (a1p hm))
  . have hca1':b6 a.c l=1:=by omega
    have o:i9 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [z0,G1 (v _ z1)];rcases (r4 _ _).mp ((h.2 l hl).2 hca1') with h0 | h1
     . right;left;rw [h0,Nat.xor_zero]
     . left;rw [h1,Nat.xor_self]
    refine ⟨u,un,av,by omega,s,?_,by omega⟩;intro w hw;simp only [a0l] at hw;rcases hw with rfl | hwa | y
    . exact o
    . rw [hwa];exact f a m
    . exact f w (q w y)
 refine ⟨?_,e.1,fun l hl=>⟨by rw [e.2 l hl];have:=(n.2 l hl).1;omega,e.2 l hl⟩⟩
 cases keepA <;> simp only [↓reduceIte,ac]
 . refine ⟨e.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl
   exact ⟨by rw [e.2 l hl];have:=(n.2 l hl).1;omega,u',un',av',hun',hr',
    fun w hw=>hav' w (by simp only [a0l] at hw ⊢;tauto),heq'⟩
 . have zb:=k7 lanes.length (pz - a.c) a.c e.1 h.1
    (fun l hl=>by rw [e.2 l hl];have:=j l hl;have:=(h.2 l hl).1;omega)
   refine ⟨zb.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have h62:=(n.2 l hl).1;have zc:=j l hl;have hca:=(h.2 l hl).1;rw [zb.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:g4 (nw::a::r) l=b6 a.c l+g4 (nw::r) l:=by
    simp only [g4,a04,a1t];omega
   rw [e.2 l hl] at heq';omega
lemma Do {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {ws:List J} {zlo zhi:ℕ}
  (e:∀ w ∈ ws,d5 M pairs lanes w)
  (hlo:∀ r,pairs.length <= r->zlo.testBit r=false)
  (hhi:∀ r,pairs.length <= r->zhi.testBit r=false)
  (h:lor (b5 ws) (land zlo (xor zlo zhi))=2^pairs.length - 1) :
  lor (b5 ws) (xor zlo zhi)=2^pairs.length - 1:=by
 apply ar;intro r;rw [g9,aq,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,ad];have hb:=congrArg (fun x=>x.testBit r) h;rw [g9,i2,aq,ap,au] at hb;simp only [hr,decide_true,ad,af] at hb;rcases hb with h1 | ⟨_,h2⟩
   . exact a0d h1
   . exact a0c h2
 . simp only [hr,decide_false]
   have h1:(b5 ws).testBit r=false:=by
    rw [l5,k8];simp only [a2e];intro w hw;change ¬ w.s0.testBit r=true;rw [l3 (e w hw)];simp [hr]
   have h2:(xor zlo zhi).testBit r=false:=by
    rw [q4,a0p,hlo r (a1i hr),hhi r (a1i hr)];rfl
   rw [h1,h2];rfl
theorem U2 {M:ℕ} {pairs lanes:List (ℕ×ℕ)}
  (i f sz ls pz:ℕ) (allowKeep:Bool) (l:ℕ->ℕ->List J->Bool) (ws:List J)
  (z:∀ w ∈ ws,d5 M pairs lanes w)
  (z2:sz <= f) (zc:allowKeep=ble (a0b sz) f) :
  ∀ rem e,
   ws=e.reverse++rem ->
   (r9 M (2^pairs.length - 1) i f sz ls pz ws rem e (b5 e)).any (fun s=>l s.ls s.pz s.ws)=true ->
    B1 M (2^pairs.length - 1) i (b5 ws) ls pz allowKeep l ws rem e=true:=by
 have v:ble sz f=true:=a0h.mpr z2;intro rem;induction rem with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro e u h;simp only [r9,ao,ad] at h;change b8 _ (B1 M (2^pairs.length - 1) i (b5 ws) ls pz allowKeep l ws m (a::e))=true;rw [d6,ad];rcases h with h1 | h2
  . left;unfold D1 at h1
    cases hp':y6 ls a.tt (xor M a.tt)
    . simp only [hp',ah,↓reduceIte,a0q,ac] at h1
    cases hg':beq (land (a0f pz a.c) i) i
    . simp only [hp',hg',ag,ah,ac,↓reduceIte,a0q] at h1
    cases hf':q9 M (xor M a.tt) ws
    . simp only [hp',hg',hf',ag,ah,ac,↓reduceIte,a0q] at h1
    simp only [hp',hg',hf',ag,ac,↓reduceIte,ao,j7,List.any_cons,a0q,a1s,v,ai,<- zc,l5,ad] at h1;simp only [a7,d7,j3,d6,l5]
    have o:beq (lor (b7 false ws) a.s1) (2^pairs.length - 1)=true:=by
     have y:a ∈ ws:=u ▸ by simp
     have n:=z a y
     have za:∀ r,pairs.length <= r->(b7 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw [aq,k8,l4 n]
      have h1:ws.any (fun w=>(e4 false w).testBit r)=false:=by
       simp only [a2e];intro w hw;change ¬ w.s0.testBit r=true;rw [l3 (z w hw)];simp [show ¬ r < pairs.length by omega]
      simp [h1,show ¬ r < pairs.length by omega]
     have k:∀ (x:ℕ),lor (lor (b7 false e) (b7 false m)) a.a0=x ->
       (x=2^pairs.length - 1\/lor x a.s0=2^pairs.length - 1) ->
       lor (b7 false ws) a.s1=2^pairs.length - 1:=by
      intro x hx t;apply ar;intro r;rw [g9,au]
      by_cases hr:r < pairs.length
      . simp only [hr,decide_true]
        have q:(x|||a.s0).testBit r=true:=by
         rcases t with rfl | t
         . rw [aq,au];simp [hr]
         . rw [<- g9,t,au];simp [hr]
        rw [<- hx] at q
        have p:b7 false ws|||a.s1=((b7 false e|||b7 false m)|||a.a0)|||a.s0:=by
         rw [u,x7,V2,m0,<- Uf n];apply ar;intro j;simp only [aq,e4,d7]
         cases (b7 false e).testBit j <;> cases (b7 false m).testBit j <;> cases a.s0.testBit j <;> cases a.a0.testBit j <;> rfl
        rw [p];exact q
      . simp only [hr,decide_false];exact za r (a1i hr)
     apply a0e.mpr;rcases h1 with hd | hk
     . have hb:=(ae.mp hd).1;exact k _ rfl (a0d (a0e.mp hb))
     . have hb:=(ae.mp (ae.mp hk).1).2;exact k _ rfl (a0c (a0e.mp hb))
    simp only [o,hp',hg',hf',↓reduceIte];rw [ad];rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=ae.mp hd;simp only [hb,hn,↓reduceIte]
    . right;obtain ⟨h1',hn⟩:=ae.mp hk;obtain ⟨h2',zb⟩:=ae.mp h1';obtain ⟨ha,z0⟩:=ae.mp h2';simp only [ha,z0,zb,hn,↓reduceIte]
  . right
    have z1:b5 (a::e)=lor (b5 e) a.s0:=by
     change a.s0|||b5 e=b5 e|||a.s0;exact a0o _ _
    rw [<- z1] at h2;exact ih (a::e) (by simpa [a0t,a0s] using u) h2
theorem Ud {M:ℕ} {pairs lanes:List (ℕ×ℕ)} (f e sz ls pz:ℕ)
  (o:ℕ->ℕ->List J->Bool) (ws:List J)
  (zi:(ws.map J.tt).Nodup) (z:∀ w ∈ ws,d5 M pairs lanes w) (zh:a0b sz=e) :
  (i0 M (2^pairs.length - 1) f true e sz ls pz ws ws [] 0).any (fun s=>o s.ls s.pz s.ws)=true ->
   H1 M (2^pairs.length - 1) f (shiftRight f 5) (b5 ws) ls pz o ws (e5 ws)=true:=by
 have za:ble (a0f sz 1) e=true:=a0h.mpr (by change sz - 1 <= e;omega);have z2:ble sz e=true:=a0h.mpr (by omega);have z1:ble (a0b sz) e=true:=a0h.mpr (by omega);have zd:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=a0e.mp h;omega
 have zc:beq (a0b sz) e=true:=a0e.mpr zh;have zb:beq (a0b (a0b sz)) e=false:=by cases h:beq (a0b (a0b sz)) e with | false=>rfl | true=>have:=a0e.mp h;omega
 have x:∀ (p:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (j0 M (2^pairs.length - 1) f true e sz ls pz ws a b a.s1 b.s1 (lor (a9 k) (a9 l)) (g5 k l i) i p).any (fun s=>o s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (if p then lor a.tt b.tt else land a.tt b.tt)=true /\
   y0 M (2^pairs.length - 1) f pz o ws p a b k l i=true:=by
  intro p a b k l i q h;have n:d5 M pairs lanes a:=z a (q ▸ by simp)
  have m:d5 M pairs lanes b:=z b (q ▸ by simp)
  cases p <;> (
   unfold j0 at h
   simp only [ac,↓reduceIte,za,z2,z1,zd,zc,zb,
    ah,ai,aj,ak,al,an,k0] at h
   first
   | (
    cases j:h7 ls a.tt b.tt (land a.tt b.tt)
    . simp only [j,ah,↓reduceIte,a0q,ac] at h
    cases t:beq (land (a0f pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [j,t,ag,ah,ac,↓reduceIte,a0q] at h
    cases hf:j4 (land a.tt b.tt) ws
    . simp only [j,t,hf,ag,ah,ac,↓reduceIte,a0q] at h
    simp only [j,t,hf,ag,ac,↓reduceIte,ao,j7,j8,ad] at h)
   | (
    cases j:h7 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [j,ah,↓reduceIte,a0q,ac] at h
    cases t:beq (land (a0f pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [j,t,ag,ah,ac,↓reduceIte,a0q] at h
    cases hf:j5 M (lor a.tt b.tt) ws
    . simp only [j,t,hf,ag,ah,ac,↓reduceIte,a0q] at h
    simp only [j,t,hf,ag,ac,↓reduceIte,ao,j7,j8,ad] at h)
   refine ⟨j,?_⟩;simp only [y0,ac,↓reduceIte];rw [a7];apply g8 t;rw [a7,a7,a7,a7,a7,d6,d6,d6,ad,ad,ad];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ae.mp h1;simp only [<- k0] at hb;apply g8 hb;apply g8 hf;rw [a7,a7]
     (first | unfold g6 | unfold g7);simp only [a7,j3,i5];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ae.mp h2;obtain ⟨h1'',v⟩:=ae.mp h1';obtain ⟨zg,hb⟩:=ae.mp h1'';obtain ⟨u,hn⟩:=ae.mp h2';simp only [<- k0] at hb;apply g8 hb;rw [a7];apply g8 zg;rw [a7,a7];simp only [<- k0] at v;apply g8 v
     first
     | (have hd:=x2 (2^pairs.length - 1) (f2 f false a b) a k l (e5 i);simp only [f2,ac,↓reduceIte,i5] at hd;rw [<- hd] at u)
     | (have hd:=x2 (2^pairs.length - 1) (f2 f true a b) a k l (e5 i);simp only [f2,ac,↓reduceIte,i5] at hd;rw [<- hd] at u)
     apply g8 u;apply g8 hf;(first | unfold g6 | unfold g7);simp only [a7,j3,i5];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ae.mp h3;obtain ⟨h1'',v⟩:=ae.mp h1';obtain ⟨zf,hb⟩:=ae.mp h1'';obtain ⟨u,hn⟩:=ae.mp h2';simp only [<- k0] at hb;apply g8 hb;rw [a7];apply g8 zf;rw [a7,a7];simp only [<- k0] at v;apply g8 v
     first
     | (have hd:=x2 (2^pairs.length - 1) (f2 f false a b) b k l (e5 i);simp only [f2,ac,↓reduceIte,i5] at hd;rw [<- hd] at u)
     | (have hd:=x2 (2^pairs.length - 1) (f2 f true a b) b k l (e5 i);simp only [f2,ac,↓reduceIte,i5] at hd;rw [<- hd] at u)
     apply g8 u;apply g8 hf;(first | unfold g6 | unfold g7);simp only [a7,j3,i5];exact hn
   . right;right;right;obtain ⟨z0,h2'⟩:=ae.mp h4;obtain ⟨y,hn⟩:=ae.mp h2'
     first
     | (
      have hc:=(L1 (f2 f false a b) a b k l i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [<- hc] at y
      have ze:beq (lor (b5 ws) (xor (land a.lo b.lo) (land a.hi b.hi))) (2^pairs.length - 1)=true :=
       a0e.mpr (Do z
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [i2,ap,n.hlo,m.hlo,o6,hn',↓reduceDIte];rfl)
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [i2,ap,n.hhi,m.hhi,o5,hn',↓reduceDIte];rfl)
        (a0e.mp y))
      apply g8 ze)
     | (
      have hc:=(L1 (f2 f true a b) a b k l i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [<- hc] at y
      have ze:beq (lor (b5 ws) (xor (lor a.lo b.lo) (lor a.hi b.hi))) (2^pairs.length - 1)=true :=
       a0e.mpr (Do z
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [g9,aq,n.hlo,m.hlo,o6,hn',↓reduceDIte];rfl)
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [g9,aq,n.hhi,m.hhi,o5,hn',↓reduceDIte];rfl)
        (a0e.mp y))
      apply g8 ze)
     rw [a7];apply g8 y;rw [a7];apply g8 z0;apply g8 hf;rw [a7];(first | unfold g6 | unfold g7);simp only [a7,j3,i5];exact hn)
 unfold H1
 exact U1 M (2^pairs.length - 1) f e sz ls pz o ws zi _ _
  (fun a b k l i q h=>by
   have ⟨hp,hd⟩:=x false a b k l i q h;exact ⟨hp,by simpa only [y0,a7,ac,↓reduceIte] using hd⟩)
  (fun a b k l i q h=>by
   have ⟨hp,hd⟩:=x true a b k l i q h;exact ⟨hp,by simpa only [y0,a7,↓reduceIte] using hd⟩)
theorem Uc (m m60 f e ls pz:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J)
  (zb:(ws.map J.tt).Nodup) :
  (i0 m m60 f true e e ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   H0 m m60 f (shiftRight f 5) ls pz n ws (e5 ws)=true:=by
 have z:ble (a0f e 1) e=true:=a0h.mpr (by change e - 1 <= e;omega);have y:ble e e=true:=a0h.mpr (le_refl _);have x:ble (a0b e) e=false:=by cases h:ble (a0b e) e with | false=>rfl | true=>have:=a0h.mp h;omega
 have z1:beq e e=true:=a0e.mpr rfl;have z0:beq (a0b e) e=false:=by cases h:beq (a0b e) e with | false=>rfl | true=>have:=a0e.mp h;omega
 have r:∀ (o:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (j0 m m60 f true e e ls pz ws a b a.s1 b.s1 (lor (a9 k) (a9 l)) (g5 k l i) i o).any (fun s=>n s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   x9 m m60 f pz n ws o a b k l i=true:=by
  intro o a b k l i _ h
  cases o <;> (
   unfold j0 at h
   simp only [ac,↓reduceIte,z,y,x,z1,z0,
    ah,ai,aj,ak,al,an,k0] at h
   first
   | (
    cases j:h7 ls a.tt b.tt (land a.tt b.tt)
    . simp only [j,ah,↓reduceIte,a0q,ac] at h
    cases p:beq (land (a0f pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [j,p,ag,ah,ac,↓reduceIte,a0q] at h
    cases hf:j4 (land a.tt b.tt) ws
    . simp only [j,p,hf,ag,ah,ac,↓reduceIte,a0q] at h
    simp only [j,p,hf,ag,ac,↓reduceIte,ao,a0q,j7,j8,ad,a1s] at h)
   | (
    cases j:h7 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [j,ah,↓reduceIte,a0q,ac] at h
    cases p:beq (land (a0f pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [j,p,ag,ah,ac,↓reduceIte,a0q] at h
    cases hf:j5 m (lor a.tt b.tt) ws
    . simp only [j,p,hf,ag,ah,ac,↓reduceIte,a0q] at h
    simp only [j,p,hf,ag,ac,↓reduceIte,ao,a0q,j7,j8,ad,a1s] at h)
   refine ⟨j,?_⟩;simp only [x9,ac,↓reduceIte];rw [a7];apply g8 p;rw [a7,a7,a7,a7,a7,d6,d6,ad,ad];rcases h with (h1 | h2) | h3
   . left;obtain ⟨h1',h2'⟩:=ae.mp h1;obtain ⟨hb,u⟩:=ae.mp h1';obtain ⟨v,hn⟩:=ae.mp h2';rw [a7];simp only [<- k0] at hb;apply g8 hb;rw [a7];simp only [<- k0] at u;rw [<- d6] at u;apply g8 u
     first
     | (have hd:=L5 m60 (f2 f false a b) k l (e5 i);simp only [f2,ac,↓reduceIte,i5] at hd;rw [<- hd] at v)
     | (have hd:=L5 m60 (f2 f true a b) k l (e5 i);simp only [f2,ac,↓reduceIte,i5] at hd;rw [<- hd] at v)
     apply g8 v;apply g8 hf;(first | unfold g6 | unfold g7);simp only [a7,j3,i5];exact hn
   . right;left;obtain ⟨za,h2'⟩:=ae.mp h2;obtain ⟨q,hn⟩:=ae.mp h2'
     first
     | (have hc:=(x4 (f2 f false a b) a k l i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [<- hc] at q)
     | (have hc:=(x4 (f2 f true a b) a k l i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [<- hc] at q)
     apply g8 q;rw [a7];apply g8 za;apply g8 hf;rw [a7]
     (first | unfold g6 | unfold g7);simp only [a7,j3,i5];exact hn
   . right;right;obtain ⟨z2,h2'⟩:=ae.mp h3;obtain ⟨q,hn⟩:=ae.mp h2'
     first
     | (have hc:=(x4 (f2 f false a b) b k l i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [<- hc] at q)
     | (have hc:=(x4 (f2 f true a b) b k l i).symm;simp only [f2,ac,↓reduceIte] at hc;rw [<- hc] at q)
     apply g8 q;rw [a7];apply g8 z2;apply g8 hf;rw [a7]
     (first | unfold g6 | unfold g7);simp only [a7,j3,i5];exact hn)
 unfold H0
 exact U1 m m60 f e e ls pz n ws zb _ _
  (fun a b k l i t h=>by
   have ⟨hp,hd⟩:=r false a b k l i t h;exact ⟨hp,by simpa only [x9,a7,ac,↓reduceIte] using hd⟩)
  (fun a b k l i t h=>by
   have ⟨hp,hd⟩:=r true a b k l i t h;exact ⟨hp,by simpa only [x9,a7,↓reduceIte] using hd⟩)
theorem Ue (k m60 f e sz ls pz:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J)
  (z2:(ws.map J.tt).Nodup) (hsz:a0b sz < e) :
  (i0 k m60 f true e sz ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   H2 k m60 f (shiftRight f 5) ls pz (beq (a0b (a0b sz)) e) n ws (e5 ws)=true:=by
 have x:ble (a0f sz 1) e=true:=a0h.mpr (by change sz - 1 <= e;omega);have v:ble sz e=true:=a0h.mpr (by omega);have u:ble (a0b sz) e=true:=a0h.mpr (by omega);have z:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=a0e.mp h;omega
 have y:beq (a0b sz) e=false:=by cases h:beq (a0b sz) e with | false=>rfl | true=>have:=a0e.mp h;omega
 have q:∀ (o:Bool) a b l m j,
   ws=l.reverse++a::(m.reverse++b::j) ->
   (j0 k m60 f true e sz ls pz ws a b a.s1 b.s1 (lor (a9 l) (a9 m)) (g5 l m j) j o).any (fun s=>n s.ls s.pz s.ws)=true ->
   h7 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   y1 k m60 f e sz pz n ws o a b l m j=true:=by
  intro o a b l m j _ h
  cases o <;> (
   unfold j0 at h
   simp only [ac,↓reduceIte,x,v,u,z,y,
    ah,ai,aj,ak,al,an,k0] at h
   first
   | (
    cases i:h7 ls a.tt b.tt (land a.tt b.tt)
    . simp only [i,ah,↓reduceIte,a0q,ac] at h
    cases p:beq (land (a0f pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [i,p,ag,ah,ac,↓reduceIte,a0q] at h
    cases hf:j4 (land a.tt b.tt) ws
    . simp only [i,p,hf,ag,ah,ac,↓reduceIte,a0q] at h
    simp only [i,p,hf,ag,ac,↓reduceIte,ao,j7,j8,ad] at h)
   | (
    cases i:h7 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [i,ah,↓reduceIte,a0q,ac] at h
    cases p:beq (land (a0f pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [i,p,ag,ah,ac,↓reduceIte,a0q] at h
    cases hf:j5 k (lor a.tt b.tt) ws
    . simp only [i,p,hf,ag,ah,ac,↓reduceIte,a0q] at h
    simp only [i,p,hf,ag,ac,↓reduceIte,ao,j7,j8,ad] at h)
   refine ⟨i,?_⟩;simp only [y1,ac,↓reduceIte];rw [a7];apply g8 p;rw [a7,a7,a7,a7,d6,d6,d6,ad,ad,ad];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ae.mp h1;simp only [<- k0] at hb;apply g8 hb;apply g8 hf;rw [a7,a7]
     (first | unfold g6 | unfold g7);simp only [a7,j3,i5];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ae.mp h2;obtain ⟨z1,hb⟩:=ae.mp h1';simp only [<- k0] at hb;apply g8 hb;rw [a7];apply g8 z1;apply g8 hf;rw [a7,a7]
     (first | unfold g6 | unfold g7);simp only [a7,j3,i5];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ae.mp h3;obtain ⟨z0,hb⟩:=ae.mp h1';simp only [<- k0] at hb;apply g8 hb;rw [a7];apply g8 z0;apply g8 hf;rw [a7,a7]
     (first | unfold g6 | unfold g7);simp only [a7,j3,i5];exact hn
   . right;right;right;obtain ⟨t,h2'⟩:=ae.mp h4;rw [a7];apply g8 t;apply g8 hf;rw [a7,a7]
     (first | unfold g6 | unfold g7);simp only [a7,j3,i5]
     cases hc:beq (a0b (a0b sz)) e
     . simp only [hc,ac,↓reduceIte] at h2' ⊢;exact h2'
     . simp only [hc,↓reduceIte] at h2' ⊢;obtain ⟨za,hn⟩:=ae.mp h2';exact g8 za hn)
 unfold H2
 exact U1 k m60 f e sz ls pz n ws z2 _ _
  (fun a b l m j r h=>by
   have ⟨hp,hd⟩:=q false a b l m j r h;exact ⟨hp,by simpa only [y1,a7,ac,↓reduceIte] using hd⟩)
  (fun a b l m j r h=>by
   have ⟨hp,hd⟩:=q true a b l m j r h;exact ⟨hp,by simpa only [y1,a7,↓reduceIte] using hd⟩)
theorem Tz {M target:ℕ} {pairs lanes:List (ℕ×ℕ)} (m k:ℕ) (nb:Bool) (st0:h8)
  (p:(st0.ws.map J.tt).Nodup) (n:∀ w ∈ st0.ws,d5 M pairs lanes w)
  (s:st0.ws.length <= k+4) :
  (r6 target st0.ws||(k5 M (2^pairs.length - 1) (g3 lanes.length) (k+2) (nb,st0)).any
   (fun q=>i7 M target m (2^pairs.length - 1) (g3 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   i7 M target m (2^pairs.length - 1) (g3 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have o:ble (g1 st0.ws) (a0b (a0b (k+2)))=true:=by
  rw [u3];exact a0h.mpr s
 cases nb
 . unfold i7 k5;simp only [ac,↓reduceIte,ah,ak,L8];unfold N0;simp only [a7,d6,d7,N2,l5,o,↓reduceIte,ad];intro h;rcases h with hg | e
   . exact a0d hg
   . right
     cases hc:beq (b7 false st0.ws) (2^pairs.length - 1)
     . simp [hc] at e
     . simp only [hc,↓reduceIte,a10,a11,ac] at e ⊢
       cases l:beq (g1 st0.ws) (a0b (a0b (k+2)))
       . simp only [l,↓reduceIte,ac]
         have x:g1 st0.ws <= a0b (k+2):=by
          rw [u3] at l ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw [a0e.mpr he] at l;cases l
          omega
         rw [Dr M (2^pairs.length - 1) (g3 lanes.length) (a0b (k+2)) (g1 st0.ws) st0.ls st0.pz _ st0.ws x];exact e
       . simp only [l,↓reduceIte];rw [a0e.mp l] at e;rw [L9 M (2^pairs.length - 1) (g3 lanes.length) (a0b (k+2)) st0.ls st0.pz _ st0.ws];exact e
 . unfold i7 k5;simp only [↓reduceIte,ag,al,L8];unfold N3;simp only [a7,d6,d7,N2,Ei,l5,o,↓reduceIte,ad];intro h;rcases h with hg | e
   . exact a0d hg
   . right
     cases f:beq (g1 st0.ws) (a0b (a0b (k+2)))
     . simp only [f,↓reduceIte,ac,ao,a10,a11,ad] at e ⊢;have r:g1 st0.ws≠k+4:=fun he=>by rw [a0e.mpr he] at f;cases f
       rw [u3] at r
       cases j:beq (g1 st0.ws) (a0b (k+2))
       . simp only [j,↓reduceIte,ac];have hne0:st0.ws.length≠k+3:=fun he=>by rw [u3,a0e.mpr he] at j;cases j
         cases i:beq (a0b (g1 st0.ws)) (a0b (k+2))
         . simp only [i,↓reduceIte,ac,ad];have hne1:a0b st0.ws.length≠k+3:=fun he=>by rw [u3,a0e.mpr he] at i;cases i
           have v:a0b (g1 st0.ws) < a0b (k+2):=by rw [u3];omega
           rcases e with hb | hu
           . left;exact Ue M (2^pairs.length - 1) (g3 lanes.length) (a0b (k+2)) (g1 st0.ws) st0.ls st0.pz _ st0.ws p v hb
           . right;rw [<- l5];exact U2 (g3 lanes.length) (a0b (k+2)) (g1 st0.ws) st0.ls st0.pz true _ st0.ws n (by rw [u3];omega) (a0h.mpr (by rw [u3];omega)).symm st0.ws [] rfl hu
         . simp only [i,↓reduceIte,ad];have t:a0b (g1 st0.ws)=a0b (k+2):=a0e.mp i;rcases e with hb | hu
           . left;rw [<- l5];exact Ud (g3 lanes.length) (a0b (k+2)) (g1 st0.ws) st0.ls st0.pz _ st0.ws p n t hb
           . right;rw [<- l5];exact U2 (g3 lanes.length) (a0b (k+2)) (g1 st0.ws) st0.ls st0.pz true _ st0.ws n (by rw [u3];omega) (a0h.mpr (by rw [u3];omega)).symm st0.ws [] rfl hu
       . simp only [j,↓reduceIte,ad];have u:g1 st0.ws=a0b (k+2):=a0e.mp j;rcases e with hb | hu
         . left;rw [u] at hb;exact Uc M (2^pairs.length - 1) (g3 lanes.length) (a0b (k+2)) st0.ls st0.pz _ st0.ws p hb
         . right
           have z:false=ble (a0b (g1 st0.ws)) (a0b (k+2)):=by
            cases y:ble (a0b (g1 st0.ws)) (a0b (k+2))
            . rfl
            . have:=a0h.mp y;omega
           rw [<- l5];exact U2 (g3 lanes.length) (a0b (k+2)) (g1 st0.ws) st0.ls st0.pz false _ st0.ws n (by omega) z st0.ws [] rfl hu
     . simp only [f,↓reduceIte] at e ⊢
       cases hc:beq (b7 false st0.ws) (2^pairs.length - 1)
       . simp [hc] at e
       . simp only [hc,↓reduceIte,a10,a11,ac] at e ⊢;rw [a0e.mp f] at e;rw [L9 M (2^pairs.length - 1) (g3 lanes.length) (a0b (k+2)) st0.ls st0.pz _ st0.ws];exact e
lemma Ut {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (qg:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j2 (e6 p.1) (f1 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (qz:(ws.map J.tt).Nodup) (qw:∀ w ∈ ws,d5 M pairs lanes w)
  (qq:p0 avM_fn lanes (k+3) nb.toNat pz ws)
  (xy:l6 (e6 M) (f1 M) target nb.toNat ls zs (ws.map J.tt).toFinset)
  (yw:zs.length <= k+3) (ue:ws.map J.tt≠[target]) :
  ∃ (c:h8) (nb':Bool),
   (if !nb||beq ws.length (k+4) then
     b7 false ws=2^pairs.length - 1/\nb'=false /\
     c ∈ i0 M (2^pairs.length - 1) (g3 lanes.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ i0 M (2^pairs.length - 1) (g3 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ r9 M (2^pairs.length - 1) (g3 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length <= k+2 /\
    (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d5 M pairs lanes w) /\
    p0 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\
    l6 (e6 M) (f1 M) target nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have yt:=m3 xy
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=L3 qz xy;exact absurd (by simp [hx]) ue
 | cons z zs' =>
  let m60:=2^pairs.length - 1;let gd:=g3 lanes.length
  have qo:∀ l < lanes.length,32 <= b6 pz l :=
   (x3 lanes.length pz qq.1).mp (F8 qg qz qw qq yt yw)
  have hle':zs'.length <= k+2:=by simp only [a0r] at yw;omega
  have zt:∀ (nu_c:ℕ) (f:Finset ℕ) (zo:i1 (e6 M) (f1 M) target nu_c zs' (insert z f))
    (chkT chkS:Bool) (cls cpz:ℕ) (cws:List J),
    (cws.map J.tt).Nodup->(∀ w ∈ cws,d5 M pairs lanes w) ->
    (cws.map J.tt).toFinset=insert z f ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ y5 m60 chkT chkS cls cpz cws:=by
   intro nu_c f zo chkT chkS cls cpz cws hnc q z1 hT hS;unfold y5;cases chkT
   . simp only [ac,↓reduceIte]
     cases chkS
     . simp
     . have hd:=U0 hp hnc q (z1 ▸ zo) hle' (hS rfl);simp [hd,m60]
   . have h0:=A7 hp hnc q (z1 ▸ zo) hle' (hT rfl);simp [h0,m60]
  rcases xy with ⟨s',⟨⟨A,f,⟨a_tt,b_tt,yn,rfl,hz⟩,qt,qh,hs,rfl⟩,ze⟩ |
            ⟨ub,⟨A,f,⟨a_tt,rfl,hz⟩,qt,qh,hs,rfl⟩,ze⟩⟩
  . have zo:=m3 ze;have qk:z ∉ f:=fun hm=>qh (hs ▸ a0v _ hm);have qc:=m4 zo;rw [a0n qk] at qc;have qv:a_tt ∈ ws.map J.tt:=a0j.mp (hs ▸ a0x _ (by simp));have ym:b_tt ∈ ws.map J.tt:=a0j.mp (hs ▸ a0x _ (by simp));obtain ⟨wa,xi,rfl⟩:=a0i.mp qv;obtain ⟨wb,xh,rfl⟩:=a0i.mp ym;have yp:wa≠wb:=fun he=>yn (congrArg J.tt he)
    have go:∀ {d:Bool} {nu_out:ℕ} {a b:J} {l0 l1 o:List J},
      nu_out <= nb.toNat ->
      ws=l0++(a::(l1++(b::o))) ->
      (ws.map J.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ f ->
      z ∈ e6 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      l6 (e6 M) (f1 M) target nu_out z zs' (insert z f) ->
      (∀ cws:List J,(cws.map J.tt).Nodup->(∀ w ∈ cws,d5 M pairs lanes w) ->
       (cws.map J.tt).toFinset=insert z f->b7 d cws=m60) ->
      ∃ c ∈ i0 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length <= k+2 /\
        (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d5 M pairs lanes w) /\
        p0 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        l6 (e6 M) (f1 M) target nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 o yi qb xu hz' xx zz yl;have m:=m3 zz;let r:=l0++l1++o
     have u:ws.Perm (a::b::r):=by
      rw [qb];have p1:(l0++(a::(l1++(b::o)))).Perm (a::(l0++(l1++(b::o)))):=a3d
      have p2:(l0++(l1++(b::o))).Perm (b::(l0++l1++o)):=by
       simpa [a0s] using (a3d (l₁:=l0++l1) (a:=b) (l₂:=o))
      exact p1.trans (p2.cons a)
     have qa:((a::b::r).map J.tt).Nodup:=(u.map J.tt).nodup_iff.mp qz;have qf:a.tt ∉ r.map J.tt:=fun hm=>(a0u.mp qa).1 (a1x _ hm);have xf:b.tt ∉ r.map J.tt:=(a0u.mp (a0u.mp qa).2).1;have zx:(r.map J.tt).Nodup:=(a0u.mp (a0u.mp qa).2).2;have hab':a.tt≠b.tt:=fun he=>(a0u.mp qa).1 (by simp [he]);have yf:ws.length=r.length+2:=by simpa using u.length_eq
     have z0:d5 M pairs lanes a:=qw a (u.mem_iff.mpr (by simp));have zw:d5 M pairs lanes b:=qw b (u.mem_iff.mpr (by simp));have zv:∀ w ∈ r,d5 M pairs lanes w:=fun w hw=>qw w (u.mem_iff.mpr (by simp [hw]));have t:=a0k.mp hz'
     have yk:q9 M z ws=true :=
      Dt t.2.1 t.2.2 (fun hm=>qh (a0j.mpr hm))
     have yh:h7 ls a.tt b.tt z=true:=Wn ls a.tt b.tt z xx
     have yr:∃ e:Bool,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only [a0g,a0m] at t;rcases t.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zn⟩:=yr;let zlo:=if e then a.lo|||b.lo else a.lo&&&b.lo;let zhi:=if e then a.hi|||b.hi else a.hi&&&b.hi;let zs1:=zlo^^^zhi;let zs0:=zlo&&&zs1;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let za0:=zs1^^^zs0;let znc:=l9 lanes.length^^^zc;let nw:J:=⟨z,zlo,zhi,zs0,zs1,za0,za,zb,zc,znc⟩
     have zk:d5 M pairs lanes nw:=by
      cases e <;> simp only [↓reduceIte,ac] at zn zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst zn;exact Wp z0 zw
      . subst zn;exact Xj z0 zw
     have zp:∀ v,v ∈ r.map J.tt<->v ∈ f/\v≠a.tt/\v≠b.tt:=by
      intro v
      have xe:(ws.map J.tt).toFinset=insert a.tt (insert b.tt (r.map J.tt).toFinset):=by
       ext x;simp [(u.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map J.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ f:=by
       rw [<- xe,<- xu]
      simp only [a0g,a12,a0m,a0j] at he;constructor
      . intro hv;have h1:v≠a.tt:=fun h=>qf (h ▸ hv);have h2:v≠b.tt:=fun h=>xf (h ▸ hv);rcases he.mp (a0c (a0c hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩
        rcases he.mpr (a0c hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let keepA:Bool:=decide (a.tt ∈ f);let keepB:Bool:=decide (b.tt ∈ f);let pz0:=(pz+(a.c&&&b.c)) - nw.c;have xa:=Sc (nw:=nw) e z0 zw zn rfl hz' u (Tc qq yi) qo keepA keepB;have zf:=xa.1;have zg:=xa.2.1
     have xg:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map J.tt).Nodup/\(∀ w ∈ cws,d5 M pairs lanes w) /\
       (cws.map J.tt).toFinset=insert z f/\cws.length <= k+3:=by
      have zu:z ∉ r.map J.tt:=fun hm=>qk (zp z |>.mp hm).1;have qr:z≠a.tt:=fun he=>qh (xu ▸ by simp [he])
      have xr:z≠b.tt:=fun he=>qh (xu ▸ by simp [he])
      cases zr:keepA <;> cases xm:keepB
      . have ha':a.tt ∉ f:=by simpa [keepA] using zr
        have hb':b.tt ∉ f:=by simpa [keepB] using xm
        have s:((nw::r).map J.tt).Nodup:=a0u.mpr ⟨zu,zx⟩
        have zi:((nw::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [a04,a17,a0g,a0j,zp,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact a0d rfl;exact a0c hv
         . rintro (rfl | hv);exact a0d rfl
           exact a0c ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have n:(nw::r).length <= k+3:=by
         rw [<- a02 J.tt,<- a00 s,zi,a0n qk];omega
        exact ⟨nw::r,pz0,rfl,rfl,s,fun w hw=>by rcases a0l.mp hw with rfl | hw;exact zk;exact zv w hw,zi,n⟩
      . have ha':a.tt ∉ f:=by simpa [keepA] using zr
        have hb':b.tt ∈ f:=by simpa [keepB] using xm
        have s:((nw::b::r).map J.tt).Nodup :=
         a0u.mpr ⟨by simp [nw,xr,zu],a0u.mpr ⟨xf,zx⟩⟩
        have zi:((nw::b::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [a04,a17,a0g,a0j,zp,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact a0d rfl;exact a0c hb';exact a0c hv
         . rintro (rfl | hv);exact a0d rfl
           by_cases h2:v=b.tt
           . exact a0c (a0d h2)
           . exact a0c (a0c ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have n:(nw::b::r).length <= k+3:=by
         rw [<- a02 J.tt,<- a00 s,zi,a0n qk];omega
        exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,s,fun w hw=>by rcases a0l.mp hw with rfl | hw;exact zk;rcases a0l.mp hw with rfl | hw;exact zw;exact zv w hw,zi,n⟩
      . have ha':a.tt ∈ f:=by simpa [keepA] using zr
        have hb':b.tt ∉ f:=by simpa [keepB] using xm
        have s:((nw::a::r).map J.tt).Nodup :=
         a0u.mpr ⟨by simp [nw,qr,zu],a0u.mpr ⟨qf,zx⟩⟩
        have zi:((nw::a::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [a04,a17,a0g,a0j,zp,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact a0d rfl;exact a0c ha';exact a0c hv
         . rintro (rfl | hv);exact a0d rfl
           by_cases h1:v=a.tt
           . exact a0c (a0d h1)
           . exact a0c (a0c ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have n:(nw::a::r).length <= k+3:=by
         rw [<- a02 J.tt,<- a00 s,zi,a0n qk];omega
        exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,s,fun w hw=>by rcases a0l.mp hw with rfl | hw;exact zk;rcases a0l.mp hw with rfl | hw;exact z0;exact zv w hw,zi,n⟩
      . have ha':a.tt ∈ f:=by simpa [keepA] using zr
        have hb':b.tt ∈ f:=by simpa [keepB] using xm
        have s:((nw::a::b::r).map J.tt).Nodup :=
         a0u.mpr ⟨by simp [nw,qr,xr,zu],a0u.mpr ⟨by simp [hab',qf],a0u.mpr ⟨xf,zx⟩⟩⟩
        have zi:((nw::a::b::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [a04,a17,a0g,a0j,zp,nw];constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact a0d rfl;exact a0c ha';exact a0c hb';exact a0c hv
         . rintro (rfl | hv);exact a0d rfl
           by_cases h1:v=a.tt
           . exact a0c (a0d h1)
           . by_cases h2:v=b.tt
             . exact a0c (a0c (a0d h2))
             . exact a0c (a0c (a0c ⟨hv,h1,h2⟩))
        have n:(nw::a::b::r).length <= k+3:=by
         rw [<- a02 J.tt,<- a00 s,zi,a0n qk];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,s,fun w hw=>by rcases a0l.mp hw with rfl | hw;exact zk;rcases a0l.mp hw with rfl | hw;exact z0;rcases a0l.mp hw with rfl | hw;exact zw;exact zv w hw,zi,n⟩
     obtain ⟨cws,cpz,zm,zj,hnc,q,z1,n⟩:=xg;have hstep_inv':p0 avM_fn lanes (k+2) nu_out cpz cws:=by rw [zm,zj];exact zf
     have y:cpz&&&gd=gd:=F8 qg hnc q hstep_inv' (z1 ▸ m) hle'
     have qm:pz0&&&gd=gd:=by
      rw [x3 lanes.length pz0 zg];intro l hl;have xk:=(x3 lanes.length cpz hstep_inv'.1).mp y l hl
      have hsub_le:b6 cpz l <= b6 pz0 l:=by
       rw [zj];have zl:=o4 z0;have qj:=o4 zw
       have yo:∀ j < lanes.length,31 <= b6 pz0 j:=by
        intro j hj;have hq:b6 pz0 j+b6 nw.c j=b6 pz j+b6 (a.c&&&b.c) j:=(xa.2.2 j hj).2;have:=qo j hj;have:=(o4 zk).2 j hj |>.1;omega
       cases keepA <;> cases keepB
       . exact le_refl _
       . rw [(k7 lanes.length pz0 b.c zg qj.1 (fun j hj=>by
          have:=yo j hj;have:=(qj.2 j hj).1;omega)).2 l hl];omega
       . rw [(k7 lanes.length pz0 a.c zg zl.1 (fun j hj=>by
          have:=yo j hj;have:=(zl.2 j hj).1;omega)).2 l hl];omega
       . have xv:=k7 lanes.length pz0 a.c zg zl.1 (fun j hj=>by
          have:=yo j hj;have:=(zl.2 j hj).1;omega)
         have u2:=k7 lanes.length (pz0 - a.c) b.c xv.1 qj.1 (fun j hj=>by
          rw [xv.2 j hj];have:=yo j hj;have:=(zl.2 j hj).1;have:=(qj.2 j hj).1;omega)
         rw [u2.2 l hl,xv.2 l hl];omega
      omega
     have yb:b7 d cws=m60:=yl cws hnc q z1
     have zq:lor (lor (lor 0 (b7 d l0)) (b7 d l1)) (b7 d o)=b7 d r:=by
      simp [r,x7,a1b]
     have yq:⟨z,cpz,cws⟩ ∈ j0 M m60 gd d (k+3) ws.length ls pz ws a b (e4 d a) (e4 d b)
       (lor (lor 0 (b7 d l0)) (b7 d l1)) r o e:=by
      unfold j0
      have hpor':h7 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases e <;> simp only [↓reduceIte,ac] at zn ⊢ <;> simpa [i2,g9,<- zn] using yh
      have hfr':(if e then j5 M z ws else j4 z ws)=true:=by
       cases e <;> simp only [↓reduceIte,ac]
       . exact Sh yk
       . exact Sn yk
      have yy:∀ p ∈ lanes,p.1≠0:=fun p hp h0=>(qg p hp).2.1 (by rw [h0,Nat.and_zero])
      have xw:(if e then a0f pz (lor (land a.b b.nc) (land b.b a.nc))
        else a0f pz (lor (land a.a b.nc) (land b.a a.nc)))=pz0:=by
       have h1:=Uq yy z0 zw qq.1 qo (fun l hl=>(qq.2 l hl).1) e;simpa [pz0,nw,zc,za,zb] using h1
      have xd:beq (land pz0 gd) gd=true:=a0e.mpr qm;simp only [hpor',xw,xd,ag,ac,↓reduceIte]
      have qe:lor (lor (lor (lor 0 (b7 d l0)) (b7 d l1)) (b7 d o)) (if d then zs1 else zs0) =
        e4 d nw|||b7 d r:=by
       rw [zq,g9,a0o];cases d <;> rfl
      have qu:(⟨if e then lor a.tt b.tt else land a.tt b.tt,
        if e then lor a.lo b.lo else land a.lo b.lo,
        if e then lor a.hi b.hi else land a.hi b.hi,
        land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),
        xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),
        if e then land a.a b.a else lor a.a b.a,
        if e then lor a.b b.b else land a.b b.b,
        lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),
        xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:J)=nw:=by
       have u1:gd>>>5=l9 lanes.length:=Td lanes.length
       cases e <;> simp only [↓reduceIte,ac] at zn ⊢ <;> simp [nw,zn,zlo,zhi,zs1,zs0,za0,za,zb,zc,znc,u1,i2,g9,q4]
      have ys:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e <;> simp [zn]
      have xp:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e <;> rfl
      have xq:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e <;> rfl
      have xo:lor (lor (lor (lor 0 (b7 d l0)) (b7 d l1)) (b7 d o))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        e4 d nw|||b7 d r:=by
       cases e <;> simpa [zlo,zhi,zs1,zs0,i2,g9,q4] using qe
      rw [qu,ys,xo,zq,xq,xp];simp only [hfr',ag,ac,↓reduceIte,a1e]
      cases zr:keepA <;> cases xm:keepB <;> simp only [zr,xm] at zm zj
      . subst zm;subst zj;left;left;left;have zh:ble (a0f ws.length 1) (k+3)=true:=a0h.mpr (by change ws.length - 1 <= k+3;simp at n;omega);have z2:beq (e4 d nw|||b7 d r) m60=true:=by simpa [a0e,m0] using yb
        have yz:(!(d&&beq ws.length (k+3))||(beq (lor (b7 d r) nw.s0) m60||beq (lor (b7 d r) nw.a0) m60))=true:=by
         cases yc:d&&beq ws.length (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,yv⟩:=ae.mp yc;have hlen0':=a0e.mp yv;exact Tr hp hnc q (z1 ▸ m) hle' (by simp;omega)
        simp only [zh,z2,yz,a2f,↓reduceIte]
        exact zt nu_out f m false (d&&beq ws.length (k+3)) z pz0 (nw::r) hnc q z1 (by simp)
         (fun h=>by have xn:=a0e.mp (ae.mp h).2;simp;omega)
      . subst zm;subst zj;left;right;have zh:ble ws.length (k+3)=true:=a0h.mpr (by simp at n;omega);have zy:beq (land (a0f pz0 b.c) gd) gd=true:=a0e.mpr y
        have z2:beq (lor (e4 d nw|||b7 d r) (e4 d b)) m60=true:=by
         rw [a0e,g9,<- yb,m0,m0];apply ar;intro i;simp only [aq]
         cases (e4 d nw).testBit i <;> cases (b7 d r).testBit i <;> cases (e4 d b).testBit i <;> rfl
        have xs:(!(d&&beq (a0b ws.length) (k+3))||u7 m60 (b7 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases yc:d&&beq (a0b ws.length) (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,xb⟩:=ae.mp yc;have hlen1':=a0e.mp xb;exact Dn hp hnc q (z1 ▸ m) hle' (by simp;omega)
        simp only [zh,zy,z2,xs,a2v,a2f,↓reduceIte]
        exact zt nu_out f m (d&&beq ws.length (k+3)) (d&&beq (a0b ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc q z1
         (fun h=>by have xn:=a0e.mp (ae.mp h).2;simp;omega)
         (fun h=>by have xn:=a0e.mp (ae.mp h).2;simp;omega)
      . subst zm;subst zj;left;left;right;have zh:ble ws.length (k+3)=true:=a0h.mpr (by simp at n;omega);have zy:beq (land (a0f pz0 a.c) gd) gd=true:=a0e.mpr y
        have z2:beq (lor (e4 d nw|||b7 d r) (e4 d a)) m60=true:=by
         rw [a0e,g9,<- yb,m0,m0];apply ar;intro i;simp only [aq]
         cases (e4 d nw).testBit i <;> cases (b7 d r).testBit i <;> cases (e4 d a).testBit i <;> rfl
        have xs:(!(d&&beq (a0b ws.length) (k+3))||u7 m60 (b7 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases yc:d&&beq (a0b ws.length) (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,xb⟩:=ae.mp yc;have hlen1':=a0e.mp xb;exact Dn hp hnc q (z1 ▸ m) hle' (by simp;omega)
        simp only [zh,zy,z2,xs,a2v,a2f,↓reduceIte]
        exact zt nu_out f m (d&&beq ws.length (k+3)) (d&&beq (a0b ws.length) (k+3)) z (pz0 - a.c) (nw::a::r) hnc q z1
         (fun h=>by have xn:=a0e.mp (ae.mp h).2;simp;omega)
         (fun h=>by have xn:=a0e.mp (ae.mp h).2;simp;omega)
      . subst zm;subst zj;right;have zh:ble (a0b ws.length) (k+3)=true:=a0h.mpr (by simp at n;omega);have zy:beq (land (a0f (a0f pz0 a.c) b.c) gd) gd=true:=a0e.mpr y;simp only [zh,zy,a2f,↓reduceIte]
        exact zt nu_out f m (d&&beq (a0b ws.length) (k+3)) (d&&beq (a0b (a0b ws.length)) (k+3)) z ((pz0 - a.c) - b.c) (nw::a::b::r) hnc q z1
         (fun h=>by have xn:=a0e.mp (ae.mp h).2;simp;omega)
         (fun h=>by have xn:=a0e.mp (ae.mp h).2;simp;omega)
     have xl:⟨z,cpz,cws⟩ ∈ i0 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have xt:⟨z,cpz,cws⟩ ∈ i0 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::o)))) [] 0:=by
       apply Sp l0 [] 0 l1 o ⟨z,cpz,cws⟩;have ua:g5 (l0.reverse++[]) l1.reverse o=r:=by simp [g5,r]
       rw [ua]
       cases e
       . exact a0d yq
       . exact a0c yq
      rwa [<- qb] at xt
     exact ⟨⟨z,cpz,cws⟩,xl,zs',hle',hnc,q,hstep_inv',z1 ▸ zz⟩
    have qn:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases qt with h0 | hm | yu
     . exact a0d h0
     . simp only [a0g,a0m] at hm;rcases hm with h | h
       . exact a0c (a0d h)
       . exact a0c (a0c (a0d h))
     . exact a0c (a0c (a0c yu))
    by_cases qd:(!nb||beq ws.length (k+4))=true
    . have qy:b7 false ws=m60:=by
       rcases Bool.or_eq_true_iff.mp qd with hnb0 | qs
       . cases nb with
         | false=>exact U4 hp qw yt
         | true=>simp at hnb0
       . exact A7 hp qz qw yt yw (a0e.mp qs)
      have zd:l6 (e6 M) (f1 M) target 0 z zs' (insert z f):=by
       rcases Bool.or_eq_true_iff.mp qd with hnb0 | qs
       . cases nb with
         | false=>simpa using ze
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=a0e.mp qs
         have hwr:ws.length <= f.card+2:=by
          rw [<- a02 J.tt,<- a00 qz,hs];have h1:=a1k ({wa.tt,wb.tt}:Finset ℕ) f;have h2:=a1o wa.tt {wb.tt};simp at h2;omega
         have yx:(insert z f).card=zs'.length+1:=by
          rw [a0n qk];omega
         exact Sk ze yx
      have qi:∀ (cws:List J),(cws.map J.tt).Nodup->(∀ w ∈ cws,d5 M pairs lanes w) ->
        (cws.map J.tt).toFinset=insert z f->b7 false cws=m60:=fun cws _ q z1 =>
       U4 hp q (z1 ▸ m3 zd)
      obtain ⟨l0,l1,o,qb | qb⟩:=Ej xi xh yp
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) qb hs hz qn zd qi;exact ⟨c,false,by simp [qd,qy,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) qb (by rw [hs,a25]) (Eg M wa.tt wb.tt ▸ hz) (by tauto) zd qi;exact ⟨c,false,by simp [qd,qy,hc,m60,gd],rest_ex⟩
    . have uc:nb=true:=by
       cases nb with
       | false=>simp at qd
       | true=>rfl
      subst uc
      have qx:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact qd (by simp [hb])
      obtain ⟨l0,l1,o,qb | qb⟩:=Ej xi xh yp
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) qb hs hz qn ze (fun _ _ q z1=>C7 hp q (z1 ▸ zo));exact ⟨c,true,by simp [qx,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) qb (by rw [hs,a25]) (Eg M wa.tt wb.tt ▸ hz) (by tauto) ze (fun _ _ q z1=>C7 hp q (z1 ▸ zo));exact ⟨c,true,by simp [qx,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at ub
    | true =>
     have zd:l6 (e6 M) (f1 M) target 0 z zs' (insert z f):=by simpa using ze
     have ql:=m3 zd;have qk:z ∉ f:=fun hm=>qh (hs ▸ a0v _ hm);have qc:=m4 ql;rw [a0n qk] at qc;have qv:a_tt ∈ ws.map J.tt:=a0j.mp (hs ▸ a0x _ (by simp));obtain ⟨a,yd,rfl⟩:=a0i.mp qv;have t:=a0k.mp hz;have qp:z=M^^^a.tt:=a0m.mp t.1
     have ye:ws.length <= k+3:=by
      rw [<- a02 J.tt,<- a00 qz,hs];have:=a1k ({a.tt}:Finset ℕ) f;rw [a1d] at this;omega
     have yk:q9 M z ws=true :=
      Dt t.2.1 t.2.2 (fun hm=>qh (a0j.mpr hm))
     have yg:y6 ls a.tt z=true:=Vz ls a.tt z (by
      rcases qt with h0 | hm | yu
      . exact a0d h0
      . exact a0c (a0d (a0m.mp hm))
      . exact a0c (a0c yu))
     obtain ⟨l0,o,qb⟩:=a23 yd;let r:=l0++o;have u:ws.Perm (a::r):=by rw [qb];exact a3d
     have xj:((a::r).map J.tt).Nodup:=(u.map J.tt).nodup_iff.mp qz;have qf:a.tt ∉ r.map J.tt:=(a0u.mp xj).1;have zx:(r.map J.tt).Nodup:=(a0u.mp xj).2;have yf:ws.length=r.length+1:=by simpa using u.length_eq
     have z0:d5 M pairs lanes a:=qw a yd;have zv:∀ w ∈ r,d5 M pairs lanes w:=fun w hw=>qw w (u.mem_iff.mpr (by simp [hw]));let nw:J:=⟨z,m60^^^a.lo,m60^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zk:d5 M pairs lanes nw:=by
      subst qp;exact Wq (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(qg p h).1) z0
     have zp:∀ v,v ∈ r.map J.tt<->v ∈ f/\v≠a.tt:=by
      intro v
      have xe:(ws.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by
       ext x;simp [(u.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map J.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ f:=by rw [<- xe,<- hs]
      simp only [a0g,a12,a0m,a0j] at he;constructor
      . intro hv;have yj:v≠a.tt:=fun h=>qf (h ▸ hv);rcases he.mp (a0c hv) with h1 | hr
        . exact absurd h1 yj
        . exact ⟨hr,yj⟩
      . rintro ⟨hv,yj⟩
        rcases he.mpr (a0c hv) with h1 | hr
        . exact absurd h1 yj
        . exact hr
     let keepA:Bool:=decide (a.tt ∈ f);have xa:=Si (nw:=nw) (fun p h=>(qg p h).1) z0 qp rfl hz u qq qo keepA;have zf:=xa.1;have zg:=xa.2.1;have zu:z ∉ r.map J.tt:=fun hm=>qk (zp z |>.mp hm).1;have qr:z≠a.tt:=fun he=>qh (hs ▸ by simp [he])
     let cws:=if keepA then nw::a::r else nw::r;let cpz:=if keepA then (pz - a.c) - a.c else pz - a.c
     have s:(cws.map J.tt).Nodup:=by
      cases zr:keepA <;> simp only [cws,zr,↓reduceIte,ac]
      . exact a0u.mpr ⟨zu,zx⟩
      . exact a0u.mpr ⟨by simp [nw,qr,zu],a0u.mpr ⟨qf,zx⟩⟩
     have q:∀ w ∈ cws,d5 M pairs lanes w:=by
      cases zr:keepA <;> simp only [cws,zr,↓reduceIte,ac]
      . intro w hw;rcases a0l.mp hw with rfl | hw;exact zk;exact zv w hw
      . intro w hw;rcases a0l.mp hw with rfl | hw;exact zk;rcases a0l.mp hw with rfl | hw;exact z0;exact zv w hw
     have z1:(cws.map J.tt).toFinset=insert z f:=by
      cases zr:keepA <;> simp only [cws,zr,↓reduceIte,ac]
      . have ha':a.tt ∉ f:=by simpa [keepA] using zr
        ext v;simp only [a04,a17,a0g,a0j,zp,nw];constructor
        . rintro (rfl | ⟨hv,_⟩);exact a0d rfl;exact a0c hv
        . rintro (rfl | hv);exact a0d rfl;exact a0c ⟨hv,fun h=>ha' (h ▸ hv)⟩
      . have ha':a.tt ∈ f:=by simpa [keepA] using zr
        ext v;simp only [a04,a17,a0g,a0j,zp,nw];constructor
        . rintro (rfl | rfl | ⟨hv,_⟩);exact a0d rfl;exact a0c ha';exact a0c hv
        . rintro (rfl | hv);exact a0d rfl
          by_cases h1:v=a.tt
          . exact a0c (a0d h1)
          . exact a0c (a0c ⟨hv,h1⟩)
     have n:cws.length <= k+3:=by
      rw [<- a02 J.tt,<- a00 s,z1,a0n qk];omega
     have y:cpz&&&gd=gd:=F8 qg s q zf (z1 ▸ ql) hle'
     have qm:(pz - a.c)&&&gd=gd:=by
      rw [x3 lanes.length (pz - a.c) zg];intro l hl;have xk:=(x3 lanes.length cpz zf.1).mp y l hl
      cases zr:keepA <;> simp only [cpz,zr,↓reduceIte,ac] at xk
      . exact xk
      . have zl:=o4 z0
        have xv:=k7 lanes.length (pz - a.c) a.c zg zl.1
         (fun j hj=>by rw [(xa.2.2 j hj).2];have:=qo j hj;have:=(zl.2 j hj).1;omega)
        rw [xv.2 l hl] at xk;omega
     have xc:b7 false cws=m60:=U4 hp q (z1 ▸ ql)
     have zq:lor (lor 0 (b7 false l0)) (b7 false o)=b7 false r:=by
      simp [r,x7]
     have ud:⟨z,cpz,cws⟩ ∈ D1 M m60 gd (k+3) ws.length ls pz ws a (lor 0 (b7 false l0)) r o:=by
      unfold D1;have hpor':y6 ls a.tt (xor M a.tt)=true:=by simpa [q4,<- qp] using yg
      have hpz0':beq (land (a0f pz a.c) gd) gd=true:=a0e.mpr qm;have hfr':q9 M (xor M a.tt) ws=true:=by simpa [q4,<- qp] using yk
      simp only [hpor',ag,ac,↓reduceIte,hpz0',hfr',a1e]
      have qu:(⟨xor M a.tt,xor m60 a.lo,xor m60 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw:=by
       simp [nw,qp,q4]
      have qe:lor (lor (lor 0 (b7 false l0)) (b7 false o)) a.a0 =
        e4 false nw|||b7 false r:=by
       rw [zq,g9,a0o];rfl
      rw [qu,qe,show xor M a.tt=z from qp.symm]
      cases zr:keepA <;> simp only [cws,cpz,zr,↓reduceIte,ac] at s q z1 n y xc ⊢
      . left;have zh:ble ws.length (k+3)=true:=a0h.mpr ye;have z2:beq (e4 false nw|||b7 false r) m60=true:=by simpa [a0e,m0] using xc
        simp [zh,z2]
      . right;have zh:ble (a0b ws.length) (k+3)=true:=a0h.mpr (by simp at n;omega);have zy:beq (land (a0f (a0f pz a.c) a.c) gd) gd=true:=a0e.mpr y
        have z2:beq (lor (e4 false nw|||b7 false r) a.s0) m60=true:=by
         rw [a0e,g9,<- xc,m0,m0];apply ar;intro i;simp only [aq]
         change ((e4 false nw).testBit i||(b7 false r).testBit i||(e4 false a).testBit i) =
             ((e4 false nw).testBit i||((e4 false a).testBit i||(b7 false r).testBit i))
         cases (e4 false nw).testBit i <;> cases (b7 false r).testBit i <;> cases (e4 false a).testBit i <;> rfl
        simp only [zh,zy,z2,a2f,↓reduceIte,List.mem_singleton];rfl
     have ya:⟨z,cpz,cws⟩ ∈ r9 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have xt:⟨z,cpz,cws⟩ ∈ r9 M m60 gd (k+3) ws.length ls pz ws (l0++(a::o)) [] 0:=by
       apply Tw l0 [] 0 o ⟨z,cpz,cws⟩;simpa [r] using ud
      rwa [<- qb] at xt
     have xz:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=a0e.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [xz,ya,m60,gd],zs',hle',s,q,zf,z1 ▸ zd⟩
theorem Dk {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (y:target≠0) (v:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (u:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j2 (e6 p.1) (f1 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List J),
   (ws.map J.tt).Nodup->(∀ w ∈ ws,d5 M pairs lanes w) ->
   p0 avM_fn lanes k nb.toNat pz ws ->
   l6 (e6 M) (f1 M) target nb.toNat ls zs (ws.map J.tt).toFinset ->
   zs.length <= k ->
   i7 M target (M^^^target) (2^pairs.length - 1) (g3 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws f _ _ e h;have z0:zs=[]:=a2h (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=L3 f e
  cases nb <;> simp [i7,t9,y7,Ee,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws f _ _ e h
   cases nb
   . unfold i7 t9;simp only [y7,ac,↓reduceIte];exact U5 f (m3 e) h
   . unfold i7 t9;simp only [y7,↓reduceIte];exact U5 f (m3 e) h
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws f o _ e h
    cases nb
    . unfold i7 t9;simp only [y7,ac,↓reduceIte];exact Dg f (fun w hw=>(o w hw).sub) y v (m3 e) h
    . unfold i7 t9;simp only [y7,↓reduceIte];exact Dg f (fun w hw=>(o w hw).sub) y v (m3 e) h
   | succ k =>
    intro nb ls pz zs ws f o z e h
    have m:ws.length <= k+4:=by
     have hc:=m4 (m3 e);rw [a00 f,a02] at hc;omega
    apply Tz (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     f o m
    rw [ad]
    by_cases hg:ws.map J.tt=[target]
    . left;simp [Ee,hg]
    . right;obtain ⟨c,nb',l,zs',hle',hnc,n,j,i⟩:=Ut hp u f o z e h hg;unfold k5;simp only [u3]
      by_cases q:(!nb||beq ws.length (k+4))=true
      . simp only [q,↓reduceIte] at l ⊢;obtain ⟨r,rfl,t⟩:=l;have s:beq (b7 false ws) (2^pairs.length - 1)=true:=a0e.mpr r;simp only [s,↓reduceIte,a10,a11,a0w];exact ⟨c,t,ih false c.ls c.pz zs' c.ws hnc n j i hle'⟩
      . simp only [q,ac,↓reduceIte,ao,a10,a11,ad,a0w] at l ⊢;rcases l with ⟨rfl,t⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,t,ih true c.ls c.pz zs' c.ws hnc n j i hle'⟩
        . right;exact ⟨c,z1,ih false c.ls c.pz zs' c.ws hnc n j i hle'⟩
def v2 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*v2 tt rest
def v3 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*v3 tt rest
lemma Sw (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  G6 (v2 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [v2],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold v2;have f:(if beq (land tt p.1) 0 then 1 else 0) <= 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [a0r,a09,a1a];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [m8];simp only [a2n]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*v2 tt e) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨f,fun he=>?_⟩;simpa [a0e,i2] using he
    | succ l =>
     rw [m7]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*v2 tt e)/64 =
       v2 tt e:=by omega
     rw [hd];simpa [a2o] using ih.2 l (a13 hl)
lemma Sx (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  G6 (v3 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [v3],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold v3;have f:(if beq (land tt p.1) p.1 then 1 else 0) <= 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [a0r,a09,a1a];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [m8];simp only [a2n]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*v3 tt e) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨f,fun he=>?_⟩;simpa [a0e,i2] using he
    | succ l =>
     rw [m7]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*v3 tt e)/64 =
       v3 tt e:=by omega
     rw [hd];simpa [a2o] using ih.2 l (a13 hl)
lemma G5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (o:∀ w ∈ ws,d5 M pairs lanes w) (i:ws.length <= 63) :
  e9 ws < 64^lanes.length /\
  ∀ l < lanes.length,b6 (e9 ws) l=g4 ws l/\g4 ws l <= ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [e9,g4,M9],by simp [g4]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,d5 M pairs lanes x:=fun x hx=>o x (a1x _ hx);have ⟨n,h⟩:=ih m (by simp only [a0r] at i;omega);have f:=o4 k
  have j:=T9 lanes.length w.c (e9 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(h l hl).1;have:=(h l hl).2;simp only [a0r] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change b6 (w.c+e9 e) l=b6 w.c l+g4 e l /\
   b6 w.c l+g4 e l <= e.length+1
  rw [j.2 l hl,(h l hl).1];have:=(f.2 l hl).1;have:=(h l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i3:ℕ:=36
def b3:ℕ:=68719476735
def h9:ℕ:=11568012483
lemma Vt:b3=2^i3 - 1:=by decide +kernel
lemma x8 (r:ℕ):b3.testBit r=decide (r < i3):=by
 rw [Vt,au]
def Ek:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Yt (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def v9:List (List Bool):=Ek.map Yt
def X:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def E6 (M:ℕ):Finset ℕ:=(X.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def a8 (M k:ℕ):Prop:=¬ j2 (e6 M) (f1 M) (h9&&&M) k 1 (E6 M)
def D6 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Bool :=
 beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M &&
 beq w.lo (p7 pairs w.tt)&&beq w.hi (p6 pairs w.tt) &&
 beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1) &&
 beq w.a0 (xor w.s1 w.s0) &&
 beq w.a (v2 w.tt lanes)&&beq w.b (v3 w.tt lanes) &&
 beq w.c (lor w.a w.b)&&beq w.nc (xor (l9 lanes.length) w.c)
def E7 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=p7 pairs w
 let hi:=p6 pairs w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=v2 w lanes
 let b:=v3 w lanes
 let c:=lor a b
 let nc:=xor (l9 lanes.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def r5:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then r5 xs acc else r5 xs (x::acc)
lemma M8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (h:D6 M pairs lanes w=true):d5 M pairs lanes w:=by
 unfold D6 at h;simp only [af,a06,a0e,i2,g9,q4] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨e,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw [ha];exact Sw w.tt lanes
 . rw [hb];exact Sx w.tt lanes
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def f6 (J:List (List Bool)) (i:ℕ):ℕ:=u4 (J.map fun w=>w.getD i false)
theorem Ui (J:List (List Bool)) (i r:ℕ) :
  (J.map fun w=>w.getD i false).getD r false=(J.getD r []).getD i false:=by
 simp only [a05,a27];cases J[r]? <;> simp
theorem t8 (J:List (List Bool)) (i r:ℕ) :
  (f6 J i).testBit r=(J.getD r []).getD i false:=by
 rw [f6,W1,Ui]
theorem W5 {J:List (List Bool)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by
 simp only [a05,a1g h,Option.getD_some];exact a01 h
theorem W4 {J:List (List Bool)} {r:ℕ} (h:J.length <= r):J.getD r []=[]:=by
 simp [a05,a3e h]
theorem Uk {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,a05];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [a3e (by simp;omega),a3e (by omega)]
theorem Uj {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,a05]
theorem Ec (J:List (List Bool)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only [a05,a27]
 by_cases h:r < J.length
 . simp [h]
 . simp [h]
theorem X1 {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):f6 (J.map (fun w=>step w g)) i=f6 J i:=by
 apply ar;intro r;rw [t8,t8,Ec]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte];rw [Uk (by rw [hl _ (W5 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [W4 (a1i h)]
theorem Uv {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) {i:ℕ}
  (hi:L <= i):f6 J i=0:=by
 apply ar;intro r;rw [t8,a15]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (W5 h)];exact hi)
 . rw [W4 (a1i h)];rfl
theorem Wf {J:List (List Bool)} (hN:J.length=i3) (i r:ℕ) (hr:i3 <= r) :
  (f6 J i).testBit r=false:=by
 rw [t8,W4 (by omega)];rfl
lemma Eh {x:ℕ} (hx:∀ r,i3 <= r->x.testBit r=false):x&&&b3=x:=by
 apply ar;intro r;rw [ap,x8]
 by_cases h:r < i3 <;> simp [h];exact hx r (a1i h)
lemma El {x:ℕ} (hx:∀ r,i3 <= r->x.testBit r=false):x|||b3=b3:=by
 apply ar;intro r;rw [aq,x8]
 by_cases h:r < i3 <;> simp [h];exact hx r (a1i h)
def X3 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length <= 2
theorem v5 {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i3) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i3->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i false)) /\
   (i3 <= r->z.testBit r=false)) :
  f6 (J.map (fun w=>step w g)) L=z:=by
 apply ar;intro r;rw [t8,Ec]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte];have:=Uj (w:=J.getD r []) (g:=g);rw [hl _ (W5 h)] at this;rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def En:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def u0 (gs:List Gate):ℕ :=
 (gs.filter fun g=>En g.op).length
lemma Rz (C:Circuit):u0 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold u0 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op <;> rfl
theorem Ux {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i3) (av:Finset ℕ) (e:∀ i,i9 b3 av (f6 J i))
  (g:Gate) (hg:X3 g) :
  ∃ z,(i9 b3 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e6 b3 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ f1 b3 a)) /\
   f6 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨m,o⟩:=hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m;simp only at o;have hi:=Wf hN;have n:∀ r,i3 <= r->b3.testBit r=false:=fun r hr=>by rw [x8];simp;omega
 have hmk':∀ r,r < i3->b3.testBit r=true:=fun r hr=>by rw [x8];simp;omega
 match inputs,o with
 | [],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨b3,a0d (a0c (a0d rfl)),v5 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],n r⟩
  . refine ⟨0,a0d (a0d rfl),v5 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨b3,a0d (a0c (a0d rfl)),v5 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],n r⟩
 | [i],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨f6 J i,a0d (e i),v5 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [t8,GateOp.eval],hi i r⟩
  . refine ⟨f6 J i,a0d (e i),v5 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [t8,GateOp.eval],hi i r⟩
  . refine ⟨b3^^^f6 J i,?_,v5 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | l
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:b3^^^f6 J i=0
        . exact a0d (a0d k)
        . by_cases f:b3^^^f6 J i=b3
          . exact a0d (a0c (a0d f))
          . exact a0c (a0c ⟨rfl,f6 J i,l,a0k.mpr ⟨a19 _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [a0p,hmk' r hr,t8,GateOp.eval],
       fun hr=>by simp [a0p,n r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨f6 J i&&&f6 J j,?_,v5 hl hN _ _ ?_⟩
    . by_cases k:f6 J i&&&f6 J j=0
      . exact a0d (a0d k)
      . by_cases f:f6 J i&&&f6 J j=b3
        . exact a0d (a0c (a0d f))
        . rcases e i with hi0 | hi1 | q
          . simp [hi0] at k
          . left;rw [hi1,a0y,Eh (hi j)];exact e j
          . rcases e j with hj0 | hj1 | p
            . simp [hj0] at k
            . left;rw [hj1,Eh (hi i)];exact e i
            . by_cases he:f6 J i=f6 J j
              . left;rw [he,a07];exact e j
              . exact a0c (a0d ⟨_,q,_,p,he,a0k.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [t8,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨f6 J i|||f6 J j,?_,v5 hl hN _ _ ?_⟩
    . by_cases k:f6 J i|||f6 J j=0
      . exact a0d (a0d k)
      . by_cases f:f6 J i|||f6 J j=b3
        . exact a0d (a0c (a0d f))
        . rcases e i with hi0 | hi1 | q
          . left;rw [hi0,Nat.zero_or];exact e j
          . rw [hi1,a0o,El (hi j)] at f;exact absurd rfl f
          . rcases e j with hj0 | hj1 | p
            . left;rw [hj0,a1r];exact e i
            . rw [hj1,El (hi i)] at f;exact absurd rfl f
            . by_cases he:f6 J i=f6 J j
              . left;rw [he,Nat.or_self];exact e j
              . exact a0c (a0d ⟨_,q,_,p,he,a0k.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [t8,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨b3^^^f6 J i,?_,v5 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | l
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:b3^^^f6 J i=0
        . exact a0d (a0d k)
        . by_cases f:b3^^^f6 J i=b3
          . exact a0d (a0c (a0d f))
          . exact a0c (a0c ⟨rfl,f6 J i,l,a0k.mpr ⟨a19 _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [a0p,hmk' r hr,t8,GateOp.eval],
       fun hr=>by simp [a0p,n r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def G7 (gs:List Gate) (J:List (List Bool)):List (List Bool) :=
 gs.foldl (fun J g=>J.map (fun w=>step w g)) J
theorem Vm (gs:List Gate) :
  ∀ J,G7 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp [G7]
 | cons g gs ih=>intro J;show G7 gs (J.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
theorem Vn (tgt:ℕ) (gs:List Gate) (hg:∀ g ∈ gs,X3 g)
  (n:tgt≠0) (m:tgt≠b3) :
  ∀ (L:ℕ) (J:List (List Bool)) (av:Finset ℕ),(∀ w ∈ J,w.length=L)->J.length=i3 ->
   (∀ i,i9 b3 av (f6 J i))->∀ o,f6 (G7 gs J) o=tgt ->
   j2 (e6 b3) (f1 b3) tgt gs.length (u0 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ e o ho;rcases (ho ▸ e o) with h0 | h1 | hmem
  . exact absurd h0 n
  . exact absurd h1 m
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN e o ho;obtain ⟨z,hz,h⟩:=Ux hl hN av e g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,l,rfl⟩:=a0i.mp hw;simp [step,hl w0 l]
  have hN':(J.map (fun w=>step w g)).length=i3:=by simp [hN]
  have f:u0 gs <= u0 (g::gs):=by
   unfold u0;rw [List.filter_cons];split_ifs <;> simp
  rw [a0r];rcases hz with hin | ⟨a,ha,b,hb,p,hz⟩ | ⟨k,a,ha,hz⟩
  . have hinv':∀ i,i9 b3 av (f6 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact hin
     . rw [X1 hl g hi];exact e i
    exact a0d (A8 (ih (fun g hg'=>hg g (a1x _ hg')) (L+1) _ av hl' hN' hinv' o ho) f)
  . have hinv':∀ i,i9 b3 (insert z av) (f6 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact a0c (a0c (a1l _ _))
     . rw [X1 hl g hi];rcases e i with h0 | h1 | hm
       . exact a0d h0
       . exact a0c (a0d h1)
       . exact a0c (a0c (a1p hm))
    exact a0c (a0d ⟨a,ha,b,hb,p,z,hz,
     A8 (ih (fun g hg'=>hg g (a1x _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) f⟩)
  . have hinv':∀ i,i9 b3 (insert z av) (f6 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact a0c (a0c (a1l _ _))
     . rw [X1 hl g hi];rcases e i with h0 | h1 | hm
       . exact a0d h0
       . exact a0c (a0d h1)
       . exact a0c (a0c (a1p hm))
    have hnc_succ:u0 (g::gs)=u0 gs+1:=by
     unfold u0;rw [List.filter_cons,if_pos (by simp [En,k])];simp
    have j:u0 (g::gs) - 1=u0 gs:=by omega
    exact a0c (a0c ⟨by omega,a,ha,z,hz,
     j.symm ▸ ih (fun g hg'=>hg g (a1x _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Xk:v9.length=i3:=by decide +kernel
lemma Em:∀ w ∈ v9,w.length=12:=by decide +kernel
lemma Dp:h9≠0/\h9≠b3/\h9&&&b3=h9:=by decide +kernel
lemma Wi:(a1j 12).all (fun i =>
 let x:=f6 v9 i
 beq x 0||beq x b3||(X.map (fun u=>land u b3)).contains x)=true:=by decide +kernel
def M3 (i j w:Nat):Nat :=
 K8 (a14 2 i) fun pi=>K8 (a14 2 j) fun pj =>
  a0a (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma wW (i j w:Nat):M3 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold M3;rw [y7,y7,O5,O5];cases w.testBit i <;> cases w.testBit j <;> rfl
theorem Ti (i j w k:Nat) :
  (M3 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw [wW]
 by_cases eqij:i=j
 . subst j;simp
 by_cases ki:k=i
 . subst k;simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [if_pos h] using h
   . simp only [if_neg h,a0p,aq,Nat.testBit_two_pow_self,ak]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k;simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [if_pos h] using h.symm
   . simp only [if_neg h,a0p,aq,
      Nat.testBit_two_pow_self,a2v]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   split
   . rfl
   . simp [a0p,aq,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def k4:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>M3 i j (k4 xs w)
def V3:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (V3 xs)
theorem F7 (xs:List (Nat×Nat)) (w k:Nat) :
  (k4 xs w).testBit k=w.testBit (V3 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (Ti i j _ k).trans (ih _)
theorem Tf (xs:List (Nat×Nat)):Function.Injective (k4 xs):=by
 intro x y eq;apply ar;intro k;obtain ⟨j,rfl⟩:=(V3 xs).surjective k;simpa only [F7] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Te (xs:List (Nat×Nat)) (a b:Nat) :
  k4 xs (a&&&b)=k4 xs a&&&k4 xs b:=by
 apply ar;intro j;simp only [F7,ap]
theorem To (xs:List (Nat×Nat)) (a b:Nat) :
  k4 xs (a|||b)=k4 xs a|||k4 xs b:=by
 apply ar;intro j;simp only [F7,aq]
theorem Tg (xs:List (Nat×Nat)) (a b:Nat) :
  k4 xs (a^^^b)=k4 xs a^^^k4 xs b:=by
 apply ar;intro j;simp only [F7,a0p]
theorem Sy (xs:List (Nat×Nat)):k4 xs 0=0:=by
 apply ar;intro j;simp [F7]
theorem Ct (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) :
  j2 (e6 m) (f1 m) g k nu s ->
  j2 (e6 (k4 xs m)) (f1 (k4 xs m))
   (k4 xs g) k nu (s.image (k4 xs)):=by
 let f:=k4 xs;have fi:Function.Injective f:=Tf xs;have z0:f 0=0:=Sy xs
 have proper {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing nu s with
 | zero =>
  intro h;exact a2w f h
 | succ k ih =>
  rintro (skip | ⟨a,ha,b,hb,ne,z,hz,i⟩ | ⟨j,a,ha,z,hz,i⟩)
  . exact a0d (ih nu s skip)
  . obtain ⟨member,pr⟩:=a0k.mp hz
    refine a0c (a0d ⟨f a,a2w f ha,f b,a2w f hb,
     fun e=>ne (fi e),f z,a0k.mpr ⟨?_,proper pr⟩,?_⟩)
    . rcases a0g.mp member with rfl | h
      . exact a0g.mpr (a0d (Te xs a b))
      . rcases a0m.mp h with rfl;exact a0g.mpr (a0c (a0m.mpr (To xs a b)))
    . simpa only [Finset.image_insert] using ih nu _ i
  . obtain ⟨member,pr⟩:=a0k.mp hz
    refine a0c (a0c ⟨j,f a,a2w f ha,f z,a0k.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases a0m.mp member with rfl;exact a0m.mpr (Tg xs m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ i
def j6 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def V (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ j2 (e6 M) (f1 M) (h9&&&M) k 1 (j6 M A)
def y4:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::y4 xs (am/2) else y4 xs (am/2)
def B (am:ℕ):List ℕ:=y4 X am
theorem Ta {M k:ℕ} (h:a8 M k):V M X k:=h
theorem Dh {M k:ℕ} (h:V M X k):a8 M k:=h
theorem Vq {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):j6 M A ⊆ j6 M A':=by
 intro x hx;simp only [j6,a0k,a0j,a0i] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem Cv {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':V M A' k):V M A k :=
 fun hb=>h' (C9 hb (Vq h))
theorem Sq {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':V M A' k):V M A k :=
 Cv (fun a ha=>a1c.mp (a08.mp h a ha)) h'
theorem M2 (L:List ℕ):∀ (am a:ℕ),a ∈ y4 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [y4] at ha
 | cons x xs ih =>
  intro am a ha;simp only [y4] at ha
  split_ifs at ha
  . rcases a0l.mp ha with rfl | h'
    . exact a0l.mpr (a0d rfl)
    . exact a0l.mpr (a0c (ih _ _ h'))
  . exact a0l.mpr (a0c (ih _ _ ha))
theorem Sb (am:ℕ) {M k:ℕ} (h:a8 M k):V M (B am) k :=
 Cv (fun a ha=>M2 X am a ha) h
def Z (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length <= K->S ⊆ j6 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ l6 (e6 M) (f1 M) (h9&&&M) 1 0 zs S
theorem T4 {M K:ℕ} {A:List ℕ} (h:Z M A K []) :
  V M A K:=by
 intro hb;obtain ⟨zs,f,S,hS,e⟩:=Tn hb;exact h zs S f hS (fun _ hr=>nomatch hr) e
theorem Ty (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:Z M A' K req) (h2:Z M A K (w::req)):Z M A K req:=by
 intro zs S i hS e f
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S i hS ?_ f;intro r hr;rcases a0l.mp hr with rfl | hr'
   . exact hw
   . exact e r hr'
 . refine h1 zs S i ?_ e f;intro x hx;have h:=hS hx;simp only [j6,a0k,a0j,a0i] at h ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=h;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=a08.mp hA a ha;simp only [ad,beq_iff_eq,a1c] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def G9 (M:ℕ) (req:List ℕ) (l:List J):Bool :=
 req.all (fun r=>(l.map J.tt).contains (land r M))
def i8 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List J :=
 let pairs:=r7 M target (a1j i3)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (r5 raw []).map (E7 pairs lanes)
def v0 (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J)
  (A:List ℕ):Bool :=
 let pairs:=r7 M target (a1j i3)
 beq (land M b3) M &&
 beq target (land h9 M)&&!beq target 0&&!beq target M &&
 beq f (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq h (g3 lanes.length) &&
 beq i (j9 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h9 p.1) 0&&!beq (land h9 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (e.map J.tt).Nodup &&
 e.all (D6 M pairs lanes) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
 e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def a4 (M target e m60 f h K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=r7 M target (a1j i3)
 beq (land M b3) M &&
 beq target (land h9 M)&&!beq target 0&&!beq target M &&
 beq e (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq f (g3 lanes.length) &&
 beq h (j9 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h9 p.1) 0&&!beq (land h9 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
theorem Tt (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J)
  (A:List ℕ) :
  v0 M target f m60 h i K lanes e A =
   (a4 M target f m60 h i K lanes &&
   decide (e.map J.tt).Nodup &&
   e.all (D6 M (r7 M target (a1j i3)) lanes) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
theorem Dx:∀ (xs acc:List ℕ) (y:ℕ),y ∈ r5 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [r5]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=a1c.mp hc;rw [r5,if_pos hc,ih,a0l];constructor
    . rintro (h | h)
      . exact a0d (a0c h)
      . exact a0c h
    . rintro ((rfl | h) | h)
      . exact a0c hx
      . exact a0d h
      . exact a0c h
  . rw [r5,if_neg hc,ih,a0l,a0l]
    tauto
theorem Tu:∀ (xs acc:List ℕ),acc.Nodup->(r5 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [r5];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [r5,if_pos hc];exact ih acc h
  . rw [r5,if_neg hc];exact ih _ (a0u.mpr ⟨fun hx=>hc (a1c.mpr hx),h⟩)
theorem Ys (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(E7 pairs lanes w).tt=w:=rfl
theorem Vj (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (E7 pairs lanes)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [a04,ih,Ys]
theorem Ef (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (i8 M target lanes A).map J.tt =
   r5 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 Vj _ _ _
theorem Uw {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  D6 M pairs lanes (E7 pairs lanes y)=true:=by
 unfold D6 E7;simp only [hy,h0,h1,ah,Nat.beq_refl,an]
theorem Ed {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:J}
  (hw:w ∈ i8 M target lanes A) :
  ∃ x ∈ A,w=E7 (r7 M target (a1j i3)) lanes (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only [i8,a0i] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Dx _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,a1f,a0i,af,
  a06] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
theorem M1 {M target e m60 f i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:a4 M target e m60 f i K lanes=true) :
  v0 M target e m60 f i K lanes (i8 M target lanes A) A=true:=by
 rw [Tt,h,ai];simp only [af,decide_eq_true_eq,a08];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [Ef];exact Tu _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Ed hw;exact Uw (by rw [i2,i2,a03,a07]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((i8 M target lanes A).map J.tt).contains (land x M))=true
   rw [Ef]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only [al];apply a1c.mpr;apply (Dx _ _ _).mpr;left;simp only [a1f,a0i,af,a06];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Ed hw;exact a1c.mpr (a0i.mpr ⟨x,hx,rfl⟩)
theorem E {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Vr ha hl
theorem Sz {M K:ℕ} {A req req':List ℕ}
  (e:req'.all (fun r=>req.contains r)=true) (h:Z M A K req'):Z M A K req :=
 fun zs S j hS f i =>
  h zs S j hS (fun r hr=>f r (a1c.mp (a08.mp e r hr))) i
theorem Rv {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:V M A K) :
  Z M A K req:=by
 intro zs S f hS _ e;exact h (C9 (M4 (Cr (m3 e)) f (le_refl 1)) hS)
theorem Dw {M target qc m60 j k K:ℕ} {lanes:List (ℕ×ℕ)} {v:List J}
  {A req:List ℕ}
  (zp:v0 M target qc m60 j k K lanes v A=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (zz:∀ l ∈ v.sublists.filter (fun l=>G9 M req l&&t0 m60 j k K l),
   ∀ zs:List ℕ,zs.length <= K->¬ l6 (e6 M) (f1 M) target 1 0 zs (l.map J.tt).toFinset) :
  Z M A K req:=by
 unfold v0 at zp
 simp only [af,a06,a0e,a0h,i2,q4,
  decide_eq_true_eq,a08,ad,a1c] at zp
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zf,i⟩,qg⟩,qf⟩,hngoal⟩,qb⟩,zw⟩,zx⟩,hK15⟩,zg⟩,
  zi⟩,zh⟩,zd⟩,zc⟩:=zp
 have xa:target≠0:=fun he=>by simp [he] at qg
 have qz:target≠M:=fun he=>by simp [he] at qf
 let pairs:=r7 M target (a1j i3)
 have s:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=V6 M target (a1j i3)
 have z:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j2 (e6 p.1) (f1 p.1) (target&&&p.1) (p.2 - 1) 1 (j6 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨ze,qo⟩,qn⟩,qi⟩,_⟩:=zg p hp
  have z0:target&&&p.1=h9&&&p.1:=by
   rw [i,a03,a0y M p.1,ze]
  refine ⟨ze,?_,?_,qi,?_⟩
  . rw [z0];intro he;simp [he] at qo
  . rw [z0];intro he;simp [he] at qn
  . rw [z0];exact hL p hp
 have t:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K:=by
  intro p hp;have hc:=zg p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S o zy qp qa;rw [<- i] at qa;let l:=v.filter (fun w=>decide (w.tt ∈ S));have zu:l ∈ v.sublists:=a3f.mpr List.filter_sublist
 have z1:(l.map J.tt).Nodup:=by
  have qh:(l.map J.tt).Sublist (v.map J.tt):=a2x.map J.tt List.filter_sublist;exact zi.sublist qh
 have f:∀ w ∈ l,d5 M pairs lanes w:=fun w hw =>
  M8 (zh w (a1f.mp hw).1)
 have zo:(l.map J.tt).toFinset=S:=by
  ext x;simp only [l,a0j,a0i,a1f,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,qx⟩,rfl⟩;exact qx
  . intro qm;have zj:=zy qm;simp only [j6,a0k,a0j,a0i] at zj;rcases zj with ⟨⟨u,zb,rfl⟩,qv,qu⟩;rcases zd u zb with (h0 | h1) | m
    . exact absurd h0 qv
    . exact absurd h1 qu
    . obtain ⟨w,qd,zk⟩:=a0i.mp m;exact ⟨w,⟨qd,zk.symm ▸ qm⟩,zk⟩
 have hpor':l6 (e6 M) (f1 M) target 1 0 zs (l.map J.tt).toFinset:=zo ▸ qa;have htr':=m3 hpor'
 have zq:l.length <= K+1:=by
  have:=m4 htr';rw [a00 z1,a02] at this;omega
 have ql:=L6 K lanes (by omega)
  (fun p hp=>⟨(t p hp).1,by have:=(t p hp).2;omega⟩)
 have zm:=G5 f (by omega)
 have z2:=k7 lanes.length (j9 K lanes) (e9 l) ql.1 zm.1 (fun idx e=>by
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [a05,a1g e];exact a01 e
  have:=t _ m;rw [ql.2 idx e,(zm.2 idx e).1];have:=(zm.2 idx e).2;omega)
 have zv:p0 (fun M'=>j6 M' A) lanes K 1 (k - e9 l) l:=by
  rw [zx];refine ⟨z2.1,fun idx e=>?_⟩
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [a05,a1g e];exact a01 e
  have xi:=z _ m;have hlb:=t _ m;rw [z2.2 idx e,ql.2 idx e,(zm.2 idx e).1];have hsl:=(zm.2 idx e).2;refine ⟨by omega,0,0,j6 (lanes.getD idx (0,0)).1 A,by omega,a16 _,?_,by omega⟩;intro w hw;have zl:w ∈ v:=(a1f.mp hw).1;obtain ⟨u,zb,qe⟩:=a0i.mp (zc w zl)
  have qw:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- qe,a03,a0y M _,xi.1]
  rw [qw]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact a0d h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact a0c (a0d h1)
    . exact a0c (a0c (a0k.mpr ⟨a0j.mpr (a0i.mpr ⟨u,zb,rfl⟩),h0,h1⟩))
 have qk:(k - e9 l)&&&j=j:=by
  rw [zw];exact F8 (avM_fn:=fun M'=>j6 M' A) z z1 f zv htr' o
 have xh:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=C7 s f htr';rw [hl,y3] at h1
    have zt:0 < pairs.length:=by
     have qr:∃ b < i3,M.testBit b=true/\target.testBit b=true:=by
      by_contra za;push Not at za
      apply xa;apply ar;intro b;rw [a15]
      by_cases hb':b < i3
      . by_cases y:M.testBit b=true
        . exact a1n.mpr (za b hb' y)
        . have qj:M.testBit b=false:=a1n.mpr y;rw [i,ap,qj,a1u]
      . have y:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zf;rw [ap,x8] at this;simp [hb'] at this;exact this
        rw [i,ap,y,a1u]
     have qs:∃ b < i3,M.testBit b=true/\target.testBit b=false:=by
      by_contra za;push Not at za
      apply qz;apply ar;intro b
      by_cases hb':b < i3
      . by_cases y:M.testBit b=true
        . have qy:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (za b hb' y)
           . rfl
          rw [qy,y]
        . have qj:M.testBit b=false:=a1n.mpr y;rw [i,ap,qj,a1u]
      . have y:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zf;rw [ap,x8] at this;simp [hb'] at this;exact this
        rw [i,ap,y,a1u]
     obtain ⟨p,qi,xf,xe⟩:=qr;obtain ⟨q,xd,xc,xb⟩:=qs
     have m:(p,q) ∈ pairs:=by
      simp only [pairs,U7,G4,a2c,a0i,a1f,List.mem_range,
       af,a06]
      exact ⟨p,⟨qi,xf,xe⟩,q,⟨xd,xc,xb⟩,rfl⟩
     exact List.length_pos_of_mem m
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt zt) (by decide);omega
  . rfl
 have xg:t0 m60 j k K l=true:=by
  unfold t0;simp only [xh,ah,ai,af,a0h,a0e,i2];refine ⟨⟨⟨zq,qk⟩,?_⟩,?_⟩
  . rw [qb]
    cases qt:beq l.length (K+1)
    . simp only [ah];exact C7 s f htr'
    . simp only [ag];exact A7 s z1 f htr' o (a0e.mp qt)
  . split_ifs with h
    . rw [qb];exact U0 s z1 f htr' o h
    . rfl
 have zr:G9 M req l=true:=by
  simp only [G9,a08,i2,a1c];intro r hr;have qq:=qp r hr;rw [<- zo] at qq;exact a0j.mp qq
 have zn:l ∈ v.sublists.filter (fun l=>G9 M req l&&t0 m60 j k K l) :=
  a1f.mpr ⟨zu,by simp [zr,xg]⟩
 exact zz l zn zs o hpor'
theorem Cu {M target zc m60 m j K:ℕ} {lanes:List (ℕ×ℕ)} {e:List J}
  {A:List ℕ}
  (zp:v0 M target zc m60 m j K lanes e A=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (zr:t0 m60 m j K e=true ->
   !i7 M target zc m60 m K true 0 (a0f j (e9 e)) e=true) :
  Z M A K A:=by
 unfold v0 at zp
 simp only [af,a06,a0e,a0h,i2,q4,
  decide_eq_true_eq,a08,ad,a1c] at zp
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zi,r⟩,qa⟩,zz⟩,zu⟩,zo⟩,zh⟩,zv⟩,hK15⟩,zj⟩,
  f⟩,zk⟩,ze⟩,z0⟩:=zp
 have ql:target≠0:=fun he=>by simp [he] at qa
 have qk:target≠M:=fun he=>by simp [he] at zz
 let pairs:=r7 M target (a1j i3)
 have o:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=V6 M target (a1j i3)
 have s:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j2 (e6 p.1) (f1 p.1) (target&&&p.1) (p.2 - 1) 1 (j6 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zf,qj⟩,qi⟩,qb⟩,_⟩:=zj p hp
  have z2:target&&&p.1=h9&&&p.1:=by
   rw [r,a03,a0y M p.1,zf]
  refine ⟨zf,?_,?_,qb,?_⟩
  . rw [z2];intro he;simp [he] at qj
  . rw [z2];intro he;simp [he] at qi
  . rw [z2];exact hL p hp
 have y:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K:=by
  intro p hp;have hc:=zj p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S v zw qn zx;rw [<- r] at zx;let l:=e.filter (fun w=>decide (w.tt ∈ S))
 have qe:l=e:=by
  apply List.filter_eq_self.mpr;intro w hw;obtain ⟨u,z,zd⟩:=a0i.mp (z0 w hw);have qm:=qn u z;rw [zd] at qm;exact decide_eq_true qm
 have k:∀ w ∈ e,d5 M pairs lanes w:=fun w hw=>M8 (zk w hw)
 have qd:(e.map J.tt).toFinset=S:=by
  rw [<- qe];ext x;simp only [l,a0j,a0i,a1f,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,qu⟩,rfl⟩;exact qu
  . intro qh;have zl:=zw qh;simp only [j6,a0k,a0j,a0i] at zl;rcases zl with ⟨⟨u,z,rfl⟩,qs,qr⟩;rcases ze u z with (h0 | h1) | t
    . exact absurd h0 qs
    . exact absurd h1 qr
    . obtain ⟨w,zy,zm⟩:=a0i.mp t;exact ⟨w,⟨zy,zm.symm ▸ qh⟩,zm⟩
 have hpor':l6 (e6 M) (f1 M) target 1 0 zs (e.map J.tt).toFinset:=qd ▸ zx;have htr':=m3 hpor'
 have zq:e.length <= K+1:=by
  have:=m4 htr';rw [a00 f,a02] at this;omega
 have qg:=L6 K lanes (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zn:=G5 k (by omega)
 have za:=k7 lanes.length (j9 K lanes) (e9 e) qg.1 zn.1 (fun idx i=>by
  have t:lanes.getD idx (0,0) ∈ lanes:=by
   rw [a05,a1g i];exact a01 i
  have:=y _ t;rw [qg.2 idx i,(zn.2 idx i).1];have:=(zn.2 idx i).2;omega)
 have zg:p0 (fun M'=>j6 M' A) lanes K 1 (j - e9 e) e:=by
  rw [zv];refine ⟨za.1,fun idx i=>?_⟩
  have t:lanes.getD idx (0,0) ∈ lanes:=by
   rw [a05,a1g i];exact a01 i
  have xd:=s _ t;have hlb:=y _ t;rw [za.2 idx i,qg.2 idx i,(zn.2 idx i).1];have hsl:=(zn.2 idx i).2;refine ⟨by omega,0,0,j6 (lanes.getD idx (0,0)).1 A,by omega,a16 _,?_,by omega⟩;intro w hw;obtain ⟨u,z,zd⟩:=a0i.mp (z0 w hw)
  have qt:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- zd,a03,a0y M _,xd.1]
  rw [qt]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact a0d h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact a0c (a0d h1)
    . exact a0c (a0c (a0k.mpr ⟨a0j.mpr (a0i.mpr ⟨u,z,rfl⟩),h0,h1⟩))
 have qf:(j - e9 e)&&&m=m:=by
  rw [zh];exact F8 (avM_fn:=fun M'=>j6 M' A) s f k zg htr' v
 have xc:e.isEmpty=false:=by
  cases hl:e
  . exfalso;have h1:=C7 o k htr';rw [hl,y3] at h1
    have zt:0 < pairs.length:=by
     have qo:∃ b < i3,M.testBit b=true/\target.testBit b=true:=by
      by_contra zb;push Not at zb
      apply ql;apply ar;intro b;rw [a15]
      by_cases hb':b < i3
      . by_cases z1:M.testBit b=true
        . exact a1n.mpr (zb b hb' z1)
        . have qc:M.testBit b=false:=a1n.mpr z1;rw [r,ap,qc,a1u]
      . have z1:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zi;rw [ap,x8] at this;simp [hb'] at this;exact this
        rw [r,ap,z1,a1u]
     have qp:∃ b < i3,M.testBit b=true/\target.testBit b=false:=by
      by_contra zb;push Not at zb
      apply qk;apply ar;intro b
      by_cases hb':b < i3
      . by_cases z1:M.testBit b=true
        . have qv:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (zb b hb' z1)
           . rfl
          rw [qv,z1]
        . have qc:M.testBit b=false:=a1n.mpr z1;rw [r,ap,qc,a1u]
      . have z1:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zi;rw [ap,x8] at this;simp [hb'] at this;exact this
        rw [r,ap,z1,a1u]
     obtain ⟨p,qb,xa,qz⟩:=qo;obtain ⟨q,qy,qx,qw⟩:=qp
     have t:(p,q) ∈ pairs:=by
      simp only [pairs,U7,G4,a2c,a0i,a1f,List.mem_range,
       af,a06]
      exact ⟨p,⟨qb,xa,qz⟩,q,⟨qy,qx,qw⟩,rfl⟩
     exact List.length_pos_of_mem t
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt zt) (by decide);omega
  . rfl
 have xb:t0 m60 m j K e=true:=by
  unfold t0;simp only [xc,ah,ai,af,a0h,a0e,i2];refine ⟨⟨⟨zq,qf⟩,?_⟩,?_⟩
  . rw [zo]
    cases qq:beq e.length (K+1)
    . simp only [ah];exact C7 o k htr'
    . simp only [ag];exact A7 o f k htr' v (a0e.mp qq)
  . split_ifs with h
    . rw [zo];exact U0 o f k htr' v h
    . rfl
 have h1:=Dk (avM_fn:=fun M'=>j6 M' A) ql qk o s K true 0
  (j - e9 e) zs e f k zg hpor' v
 rw [<- zu,<- zo,<- zh] at h1;have h2:=zr xb;change !i7 M target zc m60 m K true 0 (j - e9 e) e=true at h2;rw [h1] at h2;exact a3g h2
theorem Sf {M target j m60 f i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (k:a4 M target j m60 f i K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (e:!t0 m60 f i K (i8 M target lanes A)=true) :
  Z M A K A :=
 Cu (M1 k) hL (fun h=>by rw [h] at e;exact a3g e)
theorem T8 {M target e m60 f h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (j:a4 M target e m60 f h K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (i:([⟨0,a0f h (e9 (i8 M target lanes A)),i8 M target lanes A⟩]:List h8).all
   (fun s=>!i7 M target e m60 f K true s.ls s.pz s.ws)=true) :
  Z M A K A :=
 Cu (M1 j) hL (fun _=>by simpa using i)
theorem Sm {K m:ℕ}
  (e:X.all (fun x=>(land x b3==x)&&(x != 0)&&(x != b3))=true)
  (h:Z b3 (B m) K (B m)) (zs:List ℕ) (hk:zs.length <= K) :
  ¬ l6 (e6 b3) (f1 b3) h9 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&b3=x/\x≠0/\x≠b3:=by
  have hp:=a08.mp e x (M2 X m x hx);simpa [af,i2,and_assoc] using hp
 have ht:h9&&&b3=h9:=Dp.2.2;rw [<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=a0j.mp hx;have hp:=valid hm;exact a0k.mpr ⟨a0j.mpr (a0i.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw [(valid hx).1];exact a0j.mpr hx
theorem a3 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':V M A' k):V M A k:=Sq h h'
theorem Y (am:ℕ) {M k:ℕ} (h:a8 M k):V M (B am) k:=Sb am h
theorem a1 {M k:ℕ} (h:a8 M k):V M X k:=h
theorem b4 {M k:ℕ} (h:V M X k):a8 M k:=h
theorem c8 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:Z M A' K req) (h2:Z M A K (w::req)):Z M A K req:=Ty w hA h1 h2
theorem c7 {M K:ℕ} {A req req':List ℕ} (e:req'.all (fun r=>req.contains r)=true) (h:Z M A K req'):Z M A K req:=Sz e h
theorem Y7 {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:V M A K):Z M A K req:=Rv req h
theorem k6 {M K:ℕ} {A:List ℕ} (h:Z M A K []):V M A K:=T4 h
theorem q6 {a b:Bool} (h:(a&&b)=true):a=true:=(af a b ▸ h).1
theorem q0 {a b:Bool} (h:(a&&b)=true):b=true:=(af a b ▸ h).2
theorem G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=q6 (q6 (q6 h))
theorem I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=q0 (q6 (q6 h))
theorem F {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=q0 (q6 h)
theorem H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=q0 h
def N6 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Cp {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ N6 M A<->x ∈ j6 M A:=by
 simp only [N6,j6,a1f,a0i,a0k,a0j,
  af,a06,a0e,i2]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,a1n.mpr (fun h=>h0 (a0e.mp h)),a1n.mpr (fun h=>h1 (a0e.mp h))⟩
def O (n:ℕ):List (ℕ×ℕ) :=
 if h:n=0 then [] else (n % 64,(n/64) % 64)::O (n/4096)
def N (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 beq (k4 xs M) M' &&
 beq (k4 xs (land h9 M)) (land h9 M') &&
 (N6 M A).all (fun x=>(N6 M' A').contains (k4 xs x))
theorem U {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ}
  (e:N xs M M' A A'=true)
  (h:V M' A' k):V M A k:=by
 unfold N at e;simp only [af,a0e,i2,a08,a1c] at e;obtain ⟨⟨hM,hT⟩,f⟩:=e;intro hb;have hb':=Ct xs M (h9&&&M) k 1 (j6 M A) hb;rw [hM,hT] at hb';apply h;apply C9 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Cp.mp (f x (Cp.mpr hx))
lemma V0:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(y4 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,e=>by
  rw [a0u] at e
  unfold y4
  split_ifs
  . rw [a0u]
    exact ⟨fun f=>e.1 (M2 xs (m/2) x f),V0 xs (m/2) e.2⟩
  . exact V0 xs (m/2) e.2
def f4 (M_sub K_sub K:ℕ) (A:List ℕ):Bool :=
 beq (land M_sub b3) M_sub &&
 !beq (land h9 M_sub) 0 &&
 !beq (land h9 M_sub) M_sub &&
 ble K ((A.filter (fun u=>f0 M_sub u)).length+K_sub)
theorem f7 {M_sub K_sub K m:ℕ}
  (r:X.all (fun x=>(land x b3==x)&&(x != 0)&&(x != b3))=true)
  (za:X.Nodup)
  (e:f4 M_sub K_sub K (B m)=true)
  (hL:V M_sub (B m) K_sub) :
  Z b3 (B m) K (B m):=by
 unfold f4 at e;simp only [af,a06,a0e,a0h,i2] at e;obtain ⟨⟨⟨l,q⟩,p⟩,hlen_ge⟩:=e;have z2:h9&&&M_sub≠0:=fun h=>by simp [h] at q
 have z1:h9&&&M_sub≠M_sub:=fun h=>by simp [h] at p
 have ht:h9&&&b3=h9:=Dp.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&b3=x/\x≠0/\x≠b3:=by
  have hp:=a08.mp r x (M2 X m x hx);simpa [af,i2,and_assoc] using hp
 intro zs S hzs_le k y n;rw [ht] at n
 have v:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have z:=k hx;simp only [j6,a0k,a0j,a0i] at z;rcases z with ⟨⟨u,hu,rfl⟩,_,_⟩;rw [(valid hu).1];exact a0j.mpr hu
  . intro hx;have hu:=a0j.mp hx;have hr:=y x hu
    rwa [(valid hu).1] at hr
 subst v;have z0:=m3 n
 have j:∀ t ∈ (B m).toFinset,i9 M_sub (j6 M_sub (B m)) (t&&&M_sub):=by
  intro t o;have hu:=a0j.mp o
  by_cases h0:t&&&M_sub=0
  . exact a0d h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact a0c (a0d h1)
    . exact a0c (a0c (a0k.mpr ⟨a0j.mpr (a0i.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,zb⟩:=Cq l z2 z1 zs 1 (B m).toFinset (j6 M_sub (B m)) z0 j;have s:(B m).Nodup:=V0 X m za
 have i:((B m).toFinset.filter (fun w=>f0 M_sub w=true)) =
   ((B m).filter (fun w=>f0 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>f0 M_sub w=true)).card =
   ((B m).filter (fun w=>f0 M_sub w)).length:=by
  rw [i,a00 (s.filter _)]
 have f:mc <= K_sub:=by omega
 exact hL (M4 zb f (le_refl 1))
def D0 (m60 e K:ℕ) (req:List ℕ) (M:ℕ) :
  List J->List ℕ->ℕ->ℕ->ℕ->List J->List h8
 | [],_,len,pz,cut1,acc =>
   a0a (motive:=fun _=>List h8) []
    (let l:=acc.reverse
     a0a (motive:=fun _=>List h8) [] [⟨0,pz,l⟩]
      (a0a (motive:=fun _=>Bool)
       (a0a (motive:=fun _=>Bool) true (p4 m60 l) (beq len K))
       (beq (b7 false l) m60)
       (beq len (K+1))))
    (!acc.isEmpty&&beq cut1 m60)
 | w::ws,sufs,len,pz,cut1,acc =>
   a0z (motive:=fun _=>List h8) []
    (fun suf sufsTl _ =>
     let om :=
      a0a (motive:=fun _=>List h8)
       (a0a (motive:=fun _=>List h8) []
        (D0 m60 e K req M ws sufsTl len pz cut1 acc)
        (beq (lor cut1 suf) m60))
       []
       (req.any (fun r=>beq (land r M) w.tt))
     let incl :=
      a0a (motive:=fun _=>List h8) []
       (K8 (a0f pz w.c) fun pz' =>
        a0a (motive:=fun _=>List h8) []
         (K8 (lor cut1 w.s1) fun cut1' =>
          a0a (motive:=fun _=>List h8) []
           (D0 m60 e K req M ws sufsTl (a0b len) pz' cut1' (w::acc))
           (beq (lor cut1' suf) m60))
         (beq (land pz' e) e))
       (ble (a0b len) (K+1))
     om++incl)
    sufs
def l7 (m60 f h K:ℕ) (req:List ℕ) (M:ℕ) (e:List J):List h8 :=
 D0 m60 f K req M e (D8 true e) 0 h 0 []
lemma Uu (l1 l2:List J):e9 (l1++l2)=e9 l1+e9 l2:=by
 induction l1 with
 | nil=>simp [e9]
 | cons w ws ih=>change w.c+e9 (ws++l2)=(w.c+e9 ws)+e9 l2;omega
lemma Vo {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d5 M pairs lanes w) (r:ℕ) (hr:pairs.length <= r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,a0p,o6,o5];have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma T6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool}
  {ws:List J} (e:∀ w ∈ ws,d5 M pairs lanes w) (r:ℕ) (hr:pairs.length <= r) :
  (b7 d ws).testBit r=false:=by
 rw [k8];simp only [a2e];intro w hw;have h1:=Vo (e w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true);rw [(e w hw).hs0,ap,h1,a1u];decide
 . change ¬ (w.s1.testBit r=true);rw [h1];decide
lemma Cs {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (f:∀ w ∈ ws,d5 M pairs lanes w) (h:b7 false ws=2^pairs.length - 1) :
  b7 true ws=2^pairs.length - 1:=by
 apply ar;intro r
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [au];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) h;rw [hm,k8,a0w] at hf;obtain ⟨w,hw,e⟩:=hf;rw [k8,a0w];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw [(f w hw).hs0,ap,af] at e;exact e.2
 . have i:pairs.length <= r:=by omega
   rw [T6 f r i,au];simp [hr]
lemma Cn {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {l1 l2 ws:List J} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,d5 M pairs lanes w) (f:∀ w ∈ ws,d5 M pairs lanes w)
  (e:b7 true (l1++l2)=2^pairs.length - 1) :
  lor (b7 true l1) (b7 true ws)=2^pairs.length - 1:=by
 apply ar;intro r;change ((b7 true l1)|||(b7 true ws)).testBit r=_;rw [aq]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [au];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) e;rw [hm,x7,aq,ad] at hf;rcases hf with h1 | h2
   . rw [h1,ak]
   . rw [k8,a0w] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(b7 true ws).testBit r=true:=by
      rw [k8,a0w];exact ⟨w,i.subset hw,l⟩
     rw [k,a2v]
 . have j:pairs.length <= r:=by omega
   rw [T6 h r j,T6 f r j,au];simp [hr]
lemma Sv {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hK15:K <= 15) (h:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K)
  {p q:List J} (l:∀ w ∈ p,d5 M pairs lanes w) (n:∀ w ∈ q,d5 M pairs lanes w)
  (s:(p++q).length <= K+1)
  (hg:(j9 K lanes - e9 (p++q))&&&g3 lanes.length=g3 lanes.length) :
  (j9 K lanes - e9 p)&&&g3 lanes.length=g3 lanes.length:=by
 have t:=L6 K lanes (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have m:∀ w ∈ p++q,d5 M pairs lanes w:=fun w hw=>by
  rcases a1e.mp hw with hp | hq
  . exact l w hp
  . exact n w hq
 have f:=G5 m (by omega);have j:=G5 l (by simp at s;omega)
 have i:=k7 lanes.length (j9 K lanes) (e9 (p++q)) t.1 f.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [a05,a1g e];exact a01 e
  have:=h _ o;rw [t.2 idx e,(f.2 idx e).1];have:=(f.2 idx e).2;omega)
 have k:=k7 lanes.length (j9 K lanes) (e9 p) t.1 j.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [a05,a1g e];exact a01 e
  have:=h _ o;rw [t.2 idx e,(j.2 idx e).1];have:=(j.2 idx e).2;simp at s;omega)
 rw [x3 lanes.length _ i.1] at hg;rw [x3 lanes.length _ k.1];intro idx e;have h1:=hg idx e;rw [i.2 idx e,(f.2 idx e).1] at h1;rw [k.2 idx e,(j.2 idx e).1]
 have hle_sl:g4 p idx <= g4 (p++q) idx:=by
  clear h1 i k f j t hg m l n s
  induction p with
  | nil=>simp [g4]
  | cons w ws ih=>simp only [a2d,g4];exact Nat.add_le_add_left ih _
 omega
lemma Co {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {req:List ℕ}
  (zt:K <= 15) (zi:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K) :
  ∀ (ws acc l2:List J),
   l2.Sublist ws ->
   ((acc.reverse++ws).map J.tt).Nodup ->
   (∀ w ∈ acc.reverse++ws,d5 M pairs lanes w) ->
   G9 M req (acc.reverse++l2)=true ->
   t0 (2^pairs.length - 1) (g3 lanes.length) (j9 K lanes) K (acc.reverse++l2)=true ->
   (⟨0,j9 K lanes - e9 (acc.reverse++l2),acc.reverse++l2⟩:h8) ∈
    D0 (2^pairs.length - 1) (g3 lanes.length) K req M ws (D8 true ws)
     acc.length (j9 K lanes - e9 acc.reverse) (b7 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 t _ o _ q
  cases t
  simp only [List.append_nil] at o q ⊢;unfold t0 at q;simp only [af,a06,a0h,a0e,i2] at q;obtain ⟨⟨⟨⟨zv,hlen⟩,hgd⟩,hnc⟩,zr⟩:=q
  have z2:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at zv
   | cons _ _=>rfl
  have zp:b7 true acc.reverse=2^pairs.length - 1:=by
   cases e:acc.length.beq (K+1)
   . simp [e] at hnc;exact hnc
   . simp [e] at hnc;exact Cs o hnc
  unfold D0
  have zh:(!acc.isEmpty&&beq (b7 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [z2,zp]
  have zg:a0a (motive:=fun _=>Bool)
    (a0a (motive:=fun _=>Bool) true (p4 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
    (beq (b7 false acc.reverse) (2^pairs.length - 1))
    (beq acc.length (K+1))=true:=by
   cases h1:acc.length.beq (K+1)
   . simp only [d7,ac,↓reduceIte]
     cases h2:acc.length.beq K
     . rfl
     . simp only [d7,↓reduceIte];have zs:acc.length=K:=a0e.mp h2;simp [zs] at zr;exact zr
   . simp only [d7,↓reduceIte];simp [h1] at hnc;exact a0e.mpr hnc
  rw [zh]
  change (⟨0,j9 K lanes - e9 acc.reverse,acc.reverse⟩:h8) ∈
   a0a (motive:=fun _=>List h8) [] [⟨0,j9 K lanes - e9 acc.reverse,acc.reverse⟩]
    (a0a (motive:=fun _=>Bool)
     (a0a (motive:=fun _=>Bool) true (p4 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
     (beq (b7 false acc.reverse) (2^pairs.length - 1))
     (beq acc.length (K+1)))
  rw [zg];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro acc l2 t zf o z1 q;have h:∀ x ∈ acc.reverse,d5 M pairs lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zk:d5 M pairs lanes w:=o w (a3h _ (List.mem_cons_self));have j:∀ x ∈ ws,d5 M pairs lanes x:=fun x hx=>o x (a3h _ (a1x _ hx))
  have zl:∀ x ∈ acc.reverse++l2,d5 M pairs lanes x:=fun x hx=>by
   rcases a1e.mp hx with ha | hl
   . exact h x ha
   . exact o x (a3h _ (t.subset hl))
  have i:=q;unfold t0 at i;simp only [af,a06,a0h,a0e,i2] at i
  have l:b7 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=i.1.2
   cases e:(acc.length+l2.length).beq (K+1)
   . simp [e] at hnc;exact hnc
   . simp [e] at hnc;exact Cs zl hnc
  rw [Us true (w::ws)];unfold D0;simp only [a1e]
  cases t with
  | cons _ hsub' =>
   left
   have v:req.any (fun r=>beq (land r M) w.tt)=false:=by
    cases zd:req.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zm,zn⟩:=a0w.mp zd;have f:=a08.mp z1 r zm;rw [a1c] at f;have zb:land r M=w.tt:=a0e.mp zn;rw [zb] at f;rw [List.map_append,List.nodup_append] at zf;obtain ⟨hnd1,zj,zo⟩:=zf;rw [a04,a0u] at zj;rw [List.map_append,a1e] at f;rcases f with z0 | za
      . exact zo w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zj.1 ((a2x.map J.tt hsub').subset za)
   have k:lor (b7 true acc.reverse) (b7 true ws)=2^pairs.length - 1 :=
    Cn hsub' h j l
   simp only [v,k,Nat.beq_refl,d7,ac,↓reduceIte]
   have hnd':((acc.reverse++ws).map J.tt).Nodup:=by
    have u:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     a2x.append (a2x.refl _) (List.sublist_cons_self w ws)
    exact zf.sublist (u.map J.tt)
   have hwf':∀ x ∈ acc.reverse++ws,d5 M pairs lanes x:=fun x hx=>by
    rcases a1e.mp hx with ha | zu
    . exact h x ha
    . exact j x zu
   exact ih acc l2 hsub' hnd' hwf' z1 q
  | cons_cons _ hsub' =>
   rename_i l2'
   right
   have s:ble (a0b acc.length) (K+1)=true:=by
    apply a0h.mpr;have hl:=i.1.1.1.2;simp only [a22,List.length_reverse,a0r] at hl;omega
   have n:(w::acc).reverse++l2'=acc.reverse++(w::l2'):=by simp
   have zc:e9 (w::acc).reverse=e9 acc.reverse+w.c:=by
    rw [a0t,Uu];change e9 acc.reverse+(w.c+0)=_;omega
   have ze:a0f (j9 K lanes - e9 acc.reverse) w.c =
     j9 K lanes - e9 (w::acc).reverse:=by
    rw [zc];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::acc).reverse,d5 M pairs lanes x:=fun x hx=>by
    rw [a0t,a1e,List.mem_singleton] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zk
   have hwf_l2':∀ x ∈ l2',d5 M pairs lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(j9 K lanes - e9 (w::acc).reverse)&&&g3 lanes.length =
     g3 lanes.length:=by
    apply Sv zt zi m hwf_l2'
    . rw [n];exact i.1.1.1.2
    . rw [n];exact i.1.1.2
   have z:lor (b7 true acc.reverse) w.s1=b7 true (w::acc).reverse:=by
    rw [a0t,x7];change (b7 true acc.reverse)|||w.s1=(b7 true acc.reverse)|||(w.s1|||0);simp
   have k:lor (b7 true (w::acc).reverse) (b7 true ws)=2^pairs.length - 1:=by
    apply Cn hsub' m j;rw [n];exact l
   simp only [s,d7,↓reduceIte,y7,ze,i2,y,Nat.beq_refl,z,k]
   have hnd':(((w::acc).reverse++ws).map J.tt).Nodup:=by
    simpa [a0t,a0s] using zf
   have hwf':∀ x ∈ (w::acc).reverse++ws,d5 M pairs lanes x:=by
    simpa [a0t,a0s] using o
   have zq:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [n];exact z1) (by rw [n];exact q);simpa [n] using zq
theorem Tp {M target z m60 j f K:ℕ} {lanes:List (ℕ×ℕ)} {k:List J}
  {A req:List ℕ}
  (za:v0 M target z m60 j f K lanes k A=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (zn:(l7 m60 j f K req M k).all
   (fun s=>!i7 M target z m60 j K true s.ls s.pz s.ws)=true) :
  Z M A K req:=by
 have zv:=za;unfold v0 at za
 simp only [af,a06,a0e,a0h,i2,q4,
  decide_eq_true_eq,a08,ad,a1c] at za
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zq⟩,zt⟩,zr⟩,zl⟩,zf⟩,q⟩,r⟩,zz⟩,t⟩,
  m⟩,zb⟩,hcov_inpw⟩,z0⟩:=za
 have qc:target≠0:=fun he=>by simp [he] at zt
 have qb:target≠M:=fun he=>by simp [he] at zr
 let pairs:=r7 M target (a1j i3)
 have zk:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=V6 M target (a1j i3)
 have n:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j2 (e6 p.1) (f1 p.1) (target&&&p.1) (p.2 - 1) 1 (j6 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨z1,zy⟩,zx⟩,qd⟩,_⟩:=t p hp
  have o:target&&&p.1=h9&&&p.1:=by
   rw [zq,a03,a0y M p.1,z1]
  refine ⟨z1,?_,?_,qd,?_⟩
  . rw [o];intro he;simp [he] at zy
  . rw [o];intro he;simp [he] at zx
  . rw [o];exact hL p hp
 have h:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K:=fun p hp=>⟨(t p hp).1.2,(t p hp).2⟩;have v:∀ w ∈ k,d5 M pairs lanes w:=fun w hw=>M8 (zb w hw);apply Dw zv hL;intro l hl zs zi hpor';obtain ⟨y,zh⟩:=a1f.mp hl;have i:l.Sublist k:=a3f.mp y;obtain ⟨zj,zu⟩:=af _ _ ▸ zh
 have zc:(⟨0,f - e9 l,l⟩:h8) ∈ l7 m60 j f K req M k:=by
  unfold l7;rw [zf,q,r]
  have h1:=Co zz h k [] l i
   (by simpa using m) (by simpa using v)
   (by simpa using zj) (by simpa [zf,q,r] using zu)
  simpa [e9,b7] using h1
 have zd:∀ w ∈ l,d5 M pairs lanes w:=fun w hw=>v w (i.subset hw);have zg:(l.map J.tt).Nodup:=m.sublist (i.map J.tt);have htr':=m3 hpor'
 have hcard_l:l.length <= K+1:=by
  have:=m4 htr';rw [a00 zg,a02] at this;omega
 have zw:=L6 K lanes (by omega)
  (fun p hp=>⟨(h p hp).1,by have:=(h p hp).2;omega⟩)
 have ze:=G5 zd (by omega)
 have x:=k7 lanes.length (j9 K lanes) (e9 l) zw.1 ze.1 (fun idx e=>by
  have z2:lanes.getD idx (0,0) ∈ lanes:=by
   rw [a05,a1g e];exact a01 e
  have:=h _ z2;rw [zw.2 idx e,(ze.2 idx e).1];have:=(ze.2 idx e).2;omega)
 have zm:p0 (fun M'=>j6 M' A) lanes K 1 (f - e9 l) l:=by
  rw [r];refine ⟨x.1,fun idx e=>?_⟩
  have z2:lanes.getD idx (0,0) ∈ lanes:=by
   rw [a05,a1g e];exact a01 e
  have qe:=n _ z2;have hlb:=h _ z2;rw [x.2 idx e,zw.2 idx e,(ze.2 idx e).1];have hsl:=(ze.2 idx e).2;refine ⟨by omega,0,0,j6 (lanes.getD idx (0,0)).1 A,by omega,a16 _,?_,by omega⟩;intro w hw;obtain ⟨u,zo,zp⟩:=a0i.mp (z0 w (i.subset hw))
  have qa:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- zp,a03,a0y M _,qe.1]
  rw [qa]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact a0d h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact a0c (a0d h1)
    . exact a0c (a0c (a0k.mpr ⟨a0j.mpr (a0i.mpr ⟨u,zo,rfl⟩),h0,h1⟩))
 have h1:=Dk (avM_fn:=fun M'=>j6 M' A) qc qb zk n K true 0
  (f - e9 l) zs l zg zd zm hpor' zi
 rw [<- zl,<- zf,<- q] at h1;have h2:=a08.mp zn ⟨0,f - e9 l,l⟩ zc;change !i7 M target z m60 j K true 0 (f - e9 l) l=true at h2;rw [h1] at h2;exact a3g h2
theorem c0 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (j:a4 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (i:(l7 m60 e h K req M (i8 M target lanes A)).all
   (fun s=>!i7 M target f m60 e K true s.ls s.pz s.ws)=true) :
  Z M A K req :=
 Tp (M1 j) hL i
theorem e7 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (j:a4 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (i:(l7 m60 e h K [] M (i8 M target lanes A)).all
   (fun s=>!i7 M target f m60 e K true s.ls s.pz s.ws)=true) :
  V M A K :=
 T4 (c0 j hL i)
theorem q1 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)}
  (j:a4 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,a8 p.1 (p.2 - 1))
  (i:(l7 m60 e h K [] M (i8 M target lanes X)).all
   (fun s=>!i7 M target f m60 e K true s.ls s.pz s.ws)=true) :
  a8 M K :=
 Dh (e7 j (fun p hp=>Ta (hL p hp)) i)
theorem Sa {M target e m60 h i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {f:List J}
  (hI:f=i8 M target lanes A)
  (k:a4 M target e m60 h i K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (j:([⟨0,a0f i (e9 f),f⟩]:List h8).all
   (fun s=>!i7 M target e m60 h K true s.ls s.pz s.ws)=true) :
  Z M A K A:=by
 subst hI;exact T8 k hL j
theorem F6 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ} {j:List J}
  (hI:j=i8 M target lanes A)
  (k:a4 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (i:(l7 m60 e h K req M j).all
   (fun s=>!i7 M target f m60 e K true s.ls s.pz s.ws)=true) :
  Z M A K req:=by
 subst hI;exact c0 k hL i
theorem Th {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {j:List J}
  (hI:j=i8 M target lanes A)
  (k:a4 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,V p.1 A (p.2 - 1))
  (i:(l7 m60 e h K [] M j).all
   (fun s=>!i7 M target f m60 e K true s.ls s.pz s.ws)=true) :
  V M A K:=by
 subst hI;exact e7 k hL i
noncomputable abbrev u6 (h target e m60 f k:ℕ) (s:h8):Bool :=
 !i7 h target e m60 f k true s.ls s.pz s.ws
noncomputable abbrev v7 (h target e m60 f k:ℕ) (q:Bool×h8):Bool :=
 !i7 h target e m60 f k q.1 q.2.ls q.2.pz q.2.ws
noncomputable abbrev a6 (M T NG M60 GD BI K:ℕ) (req:List ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool :=
 (l7 M60 GD BI K req M (i8 M T L A)).all (u6 M T NG M60 GD K)
theorem Up {K m60 u:ℕ} {masks:List ℕ}
  (z1:a4 b3 h9 u m60 0 0 K []=true)
  (v:X.all (fun x=>(land x b3==x)&&(x != 0)&&(x != b3))=true)
  (z0:(l7 m60 0 0 K [] b3 (i8 b3 h9 [] X)).all
   (fun s=>masks.any (fun m=>s.ws.map J.tt==B m))=true)
  (every:∀ m ∈ masks,Z b3 (B m) K (B m)) :
  a8 b3 K:=by
 have f:=M1 (A:=X) z1;have z:=f;unfold v0 at f
 simp only [af,a06,a0e,a0h,i2,q4,
  decide_eq_true_eq,a08,ad,a1c] at f
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,t⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  k⟩,j⟩,_⟩,_⟩:=f
 let pairs:=r7 b3 h9 (a1j i3)
 have o:∀ w ∈ i8 b3 h9 [] X,d5 b3 pairs [] w :=
  fun w hw=>M8 (j w hw)
 apply Dh;apply T4;apply Dw z a5;intro l hl zs hz hp;obtain ⟨i,p⟩:=a1f.mp hl;have r:l.Sublist (i8 b3 h9 [] X):=a3f.mp i;obtain ⟨q,y⟩:=af _ _ ▸ p
 have n:(⟨0,0 - e9 l,l⟩:h8) ∈
   l7 m60 0 0 K [] b3 (i8 b3 h9 [] X):=by
  unfold l7
  have h1:=Co (lanes:=[]) z2 (fun _ h=>by cases h)
   (i8 b3 h9 [] X) [] l r
   (by simpa using k) (by simpa using o)
   (by simpa using q) (by simpa [t,g3,j9] using y)
  rw [t];simpa [e9,b7,g3,j9] using h1
 have h:=a08.mp z0 ⟨0,0 - e9 l,l⟩ n;obtain ⟨m,hm,he⟩:=a0w.mp h;have e:=beq_iff_eq.mp he;rw [e] at hp;exact Sm v (every m hm) zs hz hp
abbrev aw:=0x7ffffffffffffffffffffffff
abbrev ax:=2080
abbrev ay:=8521760
abbrev az:=133152
abbrev aA:=0xfffffffffffffffffffffffff
abbrev aB:=0x7fffffffffffffff
abbrev aC:=545392672
abbrev aD:=46892494891
abbrev aE:=34905131040
abbrev aF:=46182349504
abbrev aG:=29444124699
abbrev aH:=0xffffffffffffffff
abbrev aI:=0xfffffffffffffffffffffffffffffffffffffff
abbrev aJ:=34359738367
abbrev aK:=46171077355
abbrev aL:=2181570690
abbrev aM:=0xffffffffffffffffffffffff
abbrev aN:=16515072
abbrev aO:=67645734912
abbrev aP:=1056964608
abbrev aQ:=46903590955
abbrev aR:=50478382016
abbrev aS:=38177341475
abbrev aT:=46892321515
abbrev aU:=258048
abbrev aV:=1090785345
abbrev aW:=8726282760
abbrev aX:=4032
abbrev aY:=4363141380
abbrev aZ:=8912930
abbrev bc:=46903593707
abbrev bd:=33806217247
abbrev be:=920346678
abbrev bf:=44034333248
abbrev bg:=48330365760
abbrev bh:=664694823
abbrev bi:=63265546298
abbrev bj:=91542
abbrev bk:=42530402343
abbrev bl:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev bn:=11022749699
abbrev bo:=46892497643
abbrev bp:=851968050
abbrev bq:=50164064302
abbrev br:=29444014107
abbrev bs:=64356093691
abbrev bt:=45801974400
abbrev bu:=17452565520
abbrev bv:=988520506
abbrev bw:=369188886
abbrev bx:=15032442894
abbrev bz:=9663676425
abbrev bA:=66588503998
abbrev bB:=920350134
abbrev bC:=937393655
abbrev bD:=4096
abbrev bE:=44722196480
abbrev bF:=20719861779
abbrev bG:=46903593664
abbrev bH:=29444015835
abbrev bI:=46171077312
abbrev bJ:=64356331579
abbrev bK:=62292467770
abbrev bL:=11995754507
abbrev bM:=24960
abbrev bN:=3221237760
abbrev bO:=26843547225
abbrev bP:=46182349547
abbrev bQ:=41886316992
abbrev bR:=46903769792
abbrev bS:=11299457219
abbrev bT:=35604136488
abbrev bU:=22783467548
abbrev bV:=60144225792
abbrev bW:=67628687422
abbrev bX:=1048575
abbrev bY:=16106188815
abbrev bZ:=54774411315
abbrev b9:=45108341376
abbrev ca:=24582
abbrev cb:=51254587439
abbrev cc:=16106189760
abbrev cd:=49404373888
abbrev ce:=0x3fffffffffffffffffffffffffffffffffffff
abbrev cf:=11022733315
abbrev cg:=60144455168
abbrev ch:=42540628416
abbrev ci:=24696157655
abbrev cj:=44034165312
abbrev ck:=28353496704
abbrev cl:=33286125535
abbrev cm:=61083746304
abbrev cn:=732868651
abbrev co:=29451202587
abbrev cp:=61083975680
abbrev cq:=46903767083
abbrev cr:=11568012483
abbrev cs:=57151464252
abbrev ct:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev cu:=0xffffffffffffffc00000000000000000000000000000003fffff00000000
abbrev cv:=0x30020004003000c002000000000000000000400180020006000400300008400008c60c340080400
abbrev cw:=0xffffffffffffffc0000000000000000000000000000000339f3c00000000
abbrev cx:=0x30020004003000c0020ffffffffffffffc0040018002000600040030000840000b39f3c40080400
abbrev cy:=0x30020004003000c0020000000000000000004001800200060004003000084000080000040080400
abbrev cz:=0x7ffffffffff00000000000000000000000000000000000000000007fffc000000000000000
abbrev cA:=0xc00c00000000000001c01c001800c0070007000e000c0038001801c0020238e38001020000201000
abbrev cB:=0x7ffffffffff0000000000000000000000000000000000000000000471c4000000000000000
abbrev cC:=0xc00c007ffffffffff1c01c001800c0070007000e000c0038001801c00202471c4001020000201000
abbrev cD:=0xc00c00000000000001c01c001800c0070007000e000c0038001801c0020200000001020000201000
abbrev cE:=0xffffff800000000000000000000000000000000000000000000000003fff80000000000000000000
abbrev cF:=0x7001c007000e00e001e00700380038007000f001c001e00e003c3c41042020040884010020
abbrev cG:=0xffffff8000000000000000000000000000000000000000000000000003c380000000000000000000
abbrev cH:=0xfffffff001c007000e00e001e00700380038007000f001c001e00e0003c3c1042020040884010020
abbrev cI:=0x7001c007000e00e001e00700380038007000f001c001e00e00000041042020040884010020
abbrev cJ:=0xfff800000000000000000000000000000000000fffe0001fff000003f800000000000003e1fc0
abbrev cK:=0x490000014009001400600480090048011001140248000008a0000045000388208204204100381c00
abbrev cL:=0xfff800000000000000000000000000000000000fffe0001fff000003c000000000000000603c0
abbrev cM:=0x490fff814009001400600480090048011001140248fffe08a1fff045003c082082042041000603c0
abbrev cN:=0x490000014009001400600480090048011001140248000008a0000045000008208204204100000000
abbrev cO:=0x7ffe0000000fff000000000000003fff80000000000000000000007e003fc00000f8000000
abbrev cP:=0x24024000102240880008009002401200200004014803100510048022020460020c84082c8000208
abbrev cQ:=0x7ffe0000000fff000000000000003fff800000000000000000000038001f00000030000000
abbrev cR:=0x240247fff0224088fff800900240120023fffc01480310051004802202038001f08408230000208
abbrev cS:=0x2402400010224088000800900240120020000401480310051004802202000000008408200000208
abbrev cT:=25769805312
abbrev cU:=0xfffffffffffffff
abbrev cV:=158118
abbrev cW:=28353601536
abbrev cX:=28353601562
abbrev cY:=51254590447
abbrev cZ:=10745845952
abbrev c4:=35436503552
abbrev c5:=604127232
abbrev c6:=14380470
abbrev c9:=11567893699
abbrev da:=52788199992
abbrev db:=45108166698
abbrev dc:=664697319
abbrev dd:=0x3fffffffffffff
abbrev de:=27262976025
abbrev df:=10745862336
abbrev dg:=39732519680
abbrev dh:=851971250
abbrev di:=937390135
abbrev dj:=49085337600
abbrev dk:=51266911168
abbrev dl:=11995710144
abbrev dm:=20406153235
abbrev dn:=11291105475
abbrev dp:=35601392168
abbrev dq:=50478382063
abbrev dr:=49404370990
abbrev ds:=0x3ffffffffffffffe0000000000000000000000ffffe000
abbrev dt:=0x8018003000c00300180030004002000c0000000000000000003000c08000000000102031866000
abbrev du:=0x3ffffffffffffffe0000000000000000000000ce798000
abbrev dv:=0x8018003000c00300180030004002000c3ffffffffffffffe003000c080000000001020ce798000
abbrev dw:=0x8018003000c00300180030004002000c0000000000000000003000c08000000000102000000000
abbrev dx:=0xfff000000000000000000000000000000000000000000003fc0000000000000
abbrev dy:=0x3c03c00f803c00f0000003c007803c00f000f801e003c0078007803c010100105f10810402108810
abbrev dz:=0xfff0000000000000000000000000000000000000000000020c0000000000000
abbrev dA:=0x3c03c00f803c00f00fff03c007803c00f000f801e003c0078007803c0101001060d0810402108810
abbrev dB:=0x3c03c00f803c00f0000003c007803c00f000f801e003c0078007803c010100104010810402108810
abbrev dC:=0x7fff00000000000003fffc00000000001fffe000fffc0000007c000000f0001e03f
abbrev dD:=0x4004010804400000200204020810400000808102010400000208000040400044100000c00018030
abbrev dE:=0x7fff00000000000003fffc00000000001fffe000fffc0000003800000030000600f
abbrev dF:=0x4004010804407fff20020402081043fffc80810201041fffe208fffc4040003810000030000600f
abbrev dG:=0x4004010804400000200204020810400000808102010400000208000040400000100000000000000
abbrev dH:=0x7ffc000000000000000000000000000000000000007f000000000
abbrev dI:=0x909488a212904921148949125248000a245220a48124825102491288480810410400073010822041
abbrev dJ:=0x7ffc000000000000000000000000000000000000000c000000000
abbrev dK:=0x909488a21290492114894912524fffca245220a4812482510249128848081041040000c010822041
abbrev dL:=0x909488a212904921148949125248000a245220a48124825102491288480810410400000010822041
abbrev dM:=0xfff000000000000000000001fff800000000000000000000000000003fc000000001f80000000000
abbrev dN:=0x9110424209042211212240000924448844109020904220412211083c020820801980021044082
abbrev dO:=0xfff000000000000000000001fff800000000000000000000000000003c0000000000600000000000
abbrev dP:=0xfff911042420904221121225fff89244488441090209042204122110bc0020820800600021044082
abbrev dQ:=0x91104242090422112122400009244488441090209042204122110800020820800000021044082
abbrev dR:=0x1fff8000000fffe000000000000007fff00000000000000000001f8003e000007c00000
abbrev dS:=0x20220248080002804804000084122090812082000042088408840420101001181032000006400104
abbrev dT:=0x1fff8000000fffe000000000000007fff00000000000000000000e0000c000001800000
abbrev dU:=0x2022024809fffa804804fffe841220908120827fff42088408840420101000e0100c000001800104
abbrev dV:=0x20220248080002804804000084122090812082000042088408840420101000001000000000000104
abbrev dW:=0x1ffffffc00000000000000000001fff
abbrev dX:=0x7007800e003800f007000e003801c003c0038007001e001e0000000040020800420810084003cf
abbrev dY:=0x1ffffffc00000000000000000001c30
abbrev dZ:=0x7007800e003800f007000e003801c003c0038007001e001fffffffc04002080042081008401c30
abbrev d0:=0x7007800e003800f007000e003801c003c0038007001e001e000000004002080042081008400000
abbrev d4:=40970
abbrev ea:=44023585344
abbrev eb:=49392315264
abbrev ec:=149760
abbrev ed:=11811205824
abbrev ee:=886259712
abbrev ef:=10119552
abbrev eg:=16357785615
abbrev eh:=6442475520
abbrev ei:=11022632131
abbrev ej:=44023417449
abbrev ek:=11299454979
abbrev el:=42530404839
abbrev em:=8785920
abbrev en:=19327426560
abbrev eo:=45801799722
abbrev ep:=813780098
abbrev er:=106570036
abbrev es:=13048945
abbrev et:=1005567739
abbrev eu:=11299494080
abbrev ev:=35604275712
abbrev ew:=11995754496
abbrev ex:=9814671360
abbrev ey:=67628691328
abbrev ez:=262144
abbrev eA:=266305
abbrev eB:=32212379520
abbrev eC:=41886317031
abbrev eD:=63265312384
abbrev eE:=33814343711
abbrev eF:=64340868859
abbrev eG:=11551211522
abbrev eH:=51714334776
abbrev eI:=108186
abbrev eJ:=28353495066
abbrev eK:=13045809
abbrev eL:=45097331328
abbrev eM:=436314138
abbrev eN:=11291119619
abbrev eO:=39963467820
abbrev eP:=7516221447
abbrev eQ:=28991139867
abbrev eR:=7633661952
abbrev eS:=5858710
abbrev eT:=37590282275
abbrev eU:=10745845955
abbrev eV:=35436503592
abbrev eW:=10915881
abbrev eX:=596377635
abbrev eY:=46892318763
abbrev eZ:=35604135976
abbrev e0:=37590138915
abbrev e1:=906194304
abbrev e3:=62174761017
abbrev fa:=9850917
abbrev fb:=11184810
abbrev fc:=830561475
abbrev fd:=106832180
abbrev fe:=920350080
abbrev ff:=14159286
abbrev fg:=637692288
abbrev fh:=14646775
abbrev fj:=18421383704
abbrev fk:=9663676992
abbrev fl:=20401172499
abbrev fm:=28991141595
abbrev fn:=41886314535
abbrev fo:=55629840435
abbrev fp:=62292471424
abbrev fq:=12779520
abbrev fr:=971477049
abbrev fs:=262145
abbrev ft:=5506389
abbrev fu:=44722028585
abbrev fv:=46903767040
abbrev fw:=51266908207
abbrev fx:=13847860
abbrev fy:=11299491843
abbrev fz:=35604275240
abbrev fA:=27917395610
abbrev fB:=10385895
abbrev fC:=10737457347
abbrev fD:=35433620008
abbrev fE:=27917393946
abbrev fF:=16357847055
abbrev fG:=32715573120
abbrev fH:=25081937943
abbrev fI:=369100182
abbrev fJ:=51254397935
abbrev fK:=10119590
abbrev fL:=62292471482
abbrev fM:=63366479611
abbrev fN:=37590141155
abbrev fO:=0xffffffffffffff
abbrev fP:=922975735
abbrev fQ:=18421391384
abbrev fR:=15208122
abbrev fS:=15445690
abbrev fT:=44034330624
abbrev fU:=47244823296
abbrev fV:=9054370
abbrev fW:=839068850
abbrev fX:=813780096
abbrev fY:=106569984
abbrev fZ:=32715694110
abbrev f5:=562434048
abbrev f8:=654473664
abbrev ga:=26172456960
abbrev gb:=44034333289
abbrev gc:=7516221888
abbrev ge:=38177484835
abbrev gf:=59070447095
abbrev gg:=64356089915
abbrev gh:=11995709451
abbrev gi:=23991508992
abbrev gj:=570425378
abbrev gk:=42960158720
abbrev gl:=63265308730
abbrev gm:=18428469272
abbrev gn:=42540625920
abbrev gp:=50478379055
abbrev gq:=61203521145
abbrev gr:=903303221
abbrev gt:=11551227906
abbrev gu:=56077459516
abbrev gv:=0xffffffffffffffffffffffffffffffffffff
abbrev gw:=65447116800
abbrev gx:=55616679987
abbrev gy:=11291121859
abbrev gz:=39963468588
abbrev gA:=33806092255
abbrev gB:=46182346795
abbrev gC:=38177484800
abbrev gD:=25082032151
abbrev gE:=50164067200
abbrev gF:=16357786560
abbrev gG:=50163878784
abbrev gH:=11299510464
abbrev gI:=39967400704
abbrev gJ:=2147570883
abbrev gK:=38177343715
abbrev gL:=62292233914
abbrev gM:=1005563963
abbrev gN:=28998219483
abbrev gO:=7518056896
abbrev gP:=27924209690
abbrev gQ:=63265546240
abbrev gR:=60129775104
abbrev gS:=61218229881
abbrev gT:=54539059200
abbrev gU:=2233928386592
abbrev gV:=22791594012
abbrev gW:=10745862339
abbrev gX:=39732519724
abbrev gY:=11559607491
abbrev gZ:=52781261368
abbrev hB:=25082033623
abbrev hC:=7518056455
abbrev hE:=11299508227
abbrev hG:=39967399980
abbrev hH:=24702092759
abbrev hJ:=64440487680
abbrev hO:=63250341888
abbrev hQ:=15036112910
abbrev hU:=0xffc000000000000ffc0000000
abbrev hV:=0x20820820820820820820
abbrev hW:=0x41041041041041000000000000
abbrev hX:=0x1000040001040000000001000
abbrev hY:=0x1000000041000001040000001
abbrev hZ:=0x40001040040000000040040
abbrev ia:=0x40001041040040040041000000
abbrev ib:=0x40001040040040040000040000
abbrev ic:=0x1001001000001000000000000
abbrev ie:=0x41040041001041041000001040
abbrev ig:=0x40041040040040000041000000
abbrev ii:=0x40001040040000001000001
abbrev ij:=0x1000000041000041000000000
abbrev ik:=0x1041041000000000040001000
abbrev il:=0x1000001001000000000000
abbrev im:=0x1041041000040040001000000
abbrev io:=0x1041041040040041000040040
abbrev ip:=0x40001040000000000040001
abbrev iq:=0x41040001000000000001040
abbrev ir:=0x41040040000001000000000
abbrev it:=0x1001000041041001000000001
abbrev iu:=0x40001040000040041040000
abbrev iv:=0x1040041000001001041000000
abbrev iw:=0x1001000040040000000000
abbrev ix:=0x41001040001000000000
abbrev iy:=0x41041000040000000040
abbrev iz:=0x1000000000040000000
abbrev iA:=0x1000000000000000
abbrev iB:=0x41001000040000041001
abbrev iC:=0x40040001001041000040
abbrev iD:=0x1001000001000000
abbrev iE:=0x41040040040000000000
abbrev iF:=0x1040000000000001000
abbrev iG:=0x41001041040000001
abbrev iH:=0x1001000000000000
abbrev iI:=0x1000040041040040000
abbrev iJ:=0x1000000040001000000
abbrev iK:=0x40000000040000000
abbrev iL:=0x41001040001040000
abbrev iM:=0x1000041001000000000
abbrev iN:=0x1041001001001001040
abbrev iO:=0x1000040040000000001
abbrev iP:=0x1041000041000001041001001001000040000000001001001000000
abbrev iQ:=0x40000000000000001000000000000040040000001000000000000040000
abbrev iR:=0x40041000041000040040000000000000000000000000000000000000000
abbrev iS:=0x1041000040040000041000040040001001000040000000000001001
abbrev iT:=0x1001040041001041000041040001041001040000040000040040040000040
abbrev iU:=0x1041040001041040001000001041040000000000001041040000000000000
abbrev iV:=0x1001041001000041000000000040001000001000000000001040000000000
abbrev iW:=0x41000000001041001001000000000000000000000000000000000000000
abbrev iX:=0x1041040001041040001040001041040000000041041041040001040000000
abbrev iY:=0x1000000041000040040001000040000041041041040001000000001041040
abbrev iZ:=0x1041001000000000040000000000000000000000000000000000001
abbrev i6:=0x40001001000040040000000
abbrev ja:=0x1040041041000000040001
abbrev jb:=0x41001040040000000000000
abbrev jc:=0x1000000000040000001000
abbrev jd:=0x41000001000001000000
abbrev je:=0x40001001000041041041000
abbrev jf:=0x40001041040000000000
abbrev jg:=0x41040041040041001000040
abbrev jh:=0x1040001000040000000
abbrev ji:=0x41000000000001000000001
abbrev jj:=0x41000041040000040041000001000000001040000000040000000040000000
abbrev jk:=0x40040041001041041001040000041040000001000001001000000001000000
abbrev jl:=0x1000000000040000000000040000000000000040000000001000000000000
abbrev jm:=0x41001040040040040041040000000000000001001000000040000040000
abbrev jn:=0x1000001000001000041041000001041000000040000040001000001000
abbrev jo:=0x40000000041001000000001000041041000000000000000000000000000041
abbrev jp:=0x41000001040000000040001001040001040000000000041040000000000000
abbrev jq:=0x40000040001000000000000041000000000000000000000000000000000000
abbrev jr:=0x1041040040040041040040041041001040041041040000001041000000040
abbrev js:=0x40040001001001041001041000000040000000000000000000000000000001
abbrev jt:=0x40041000040041000000001040001041041040000000000041041000
abbrev ju:=0x1001000041000000041040000000000000000001000000000000000000
abbrev jv:=B 3839
abbrev jw:=B 4079
abbrev jx:=B 4087
abbrev jy:=B 2047
abbrev jz:=B 3583
abbrev jA:=B 4093
abbrev jB:=B 4031
abbrev jC:=B 3967
abbrev jD:=B 4094
abbrev jE:=B 4091
abbrev jF:=B 3071
abbrev jG:=B 4063
abbrev jH:=B 3039
abbrev jI:=B 3063
abbrev jJ:=B 3581
abbrev jK:=B 3069
abbrev jL:=B 2046
abbrev jM:=B 3575
abbrev jN:=(aD,10)
abbrev jO:=(aF,10)
abbrev jP:=(aG,10)
abbrev jQ:=(aZ,4)
abbrev jR:=(aS,8)
abbrev jS:=(aQ,10)
abbrev jT:=(aT,10)
abbrev jU:=(br,8)
abbrev jV:=(bf,8)
abbrev jW:=(bO,6)
abbrev jX:=(bz,4)
abbrev jY:=(aK,10)
abbrev jZ:=(bM,4)
abbrev ka:=(bN,4)
abbrev kb:=(ca,4)
abbrev kc:=(bj,7)
abbrev kd:=(bt,8)
abbrev ke:=(bE,8)
abbrev kf:=(bG,9)
abbrev kg:=(bF,7)
abbrev kh:=(bq,9)
abbrev kk:=(bp,7)
abbrev kl:=(cg,8)
abbrev km:=(dh,8)
abbrev kn:=(bh,9)
abbrev ko:=(ch,11)
abbrev kp:=(bv,9)
abbrev kq:=(bK,9)
abbrev kr:=(bg,9)
abbrev ks:=(bA,12)
abbrev kt:=(di,11)
abbrev ku:=(eC,11)
abbrev kv:=(co,11)
abbrev kx:=(bc,11)
abbrev ky:=(bs,12)
abbrev kz:=[jN]
abbrev kA:=[jP]
abbrev kB:=[jO]
abbrev kC:=[jS]
abbrev kD:=[kv]
abbrev kE:=[(ea,7),(eL,7)]
abbrev kF:=[jV,(b9,8)]
abbrev kG:=[jV,(b9,8),(ed,6)]
abbrev kH:=[(bk,10)]
abbrev kI:=[kt]
abbrev kJ:=[ko]
abbrev kK:=[jT]
abbrev kL:=[ku]
abbrev kM:=[(fb,9)]
abbrev kN:=[(13312050,8),(53700403200,8),(eK,7)]
abbrev kO:=[(10117158,8),(8650785,4)]
abbrev kP:=[(eM,6),(fE,6),(eJ,6),(cW,6)]
abbrev kQ:=[jY,(eb,8),jZ,(ec,4)]
abbrev kR:=[(bw,6),(bp,6),(ee,6)]
abbrev kS:=[jN,(eP,7),(bx,7),(c5,4)]
abbrev kT:=[jN,(bk,9),kh,(fF,9),(c5,4)]
abbrev kU:=[jN,(eR,7),kh,(eg,8),(eh,4)]
abbrev kV:=[jU,jW,(fG,7),(fH,7),(fI,5)]
abbrev kW:=[(cb,11),(cV,7),(cc,8),(fJ,10),(ec,4)]
abbrev kX:=[(174762,6),(ej,6),(ed,6),(46171074603,7)]
abbrev kY:=[jO,(aK,9),(d4,4),jX]
abbrev kZ:=[jO,(aK,9),jQ,(ej,6),(eW,6)]
abbrev k3:=[(eX,7),(eY,8),jX,jQ]
abbrev la:=[(9318435,7),(e0,7),(em,4)]
abbrev lc:=[(eT,9),(9320675,8),(fN,8),(8788032,5),(36516137088,5)]
abbrev ld:=[(eM,7),jU,jX,(73746,4)]
abbrev le:=[(9318435,7),(fa,7),jQ]
abbrev lf:=[(241338,9),(fb,9),(15445632,9),(fR,8)]
abbrev lg:=[(9853248,7),(fT,7),(fU,7),(10918464,7)]
abbrev lh:=[(46182170667,9),(eX,7),(eo,7)]
abbrev li:=[(46182346752,9),(bQ,10),(bg,10),(cd,10),(45108169344,7),(10918464,7)]
abbrev lj:=[(fK,8),(fW,8),(fe,9),(920128950,9),(216320,5)]
abbrev lk:=[(bB,11),(es,8),km,(654473703,9),(29120,5)]
abbrev ll:=[(fg,7),(ee,7),kc,(cV,7),(73746,4)]
abbrev lm:=[(bB,11),(fg,7),kn,(em,4),(77843,5)]
abbrev ln:=[(c6,10),(fg,7),(be,9),(c5,4)]
abbrev lp:=[(bw,6),(bF,6),(eR,6)]
abbrev lq:=[(cX,8),(bw,6),(bx,6)]
abbrev lr:=[kf,(49085153280,7),(gF,7),(gG,7)]
abbrev lt:=[(bR,11),(664697280,9),(gE,9),(dj,9),(51266718656,10)]
abbrev lu:=[jO,(dl,7),ke,(ew,7),(f5,5)]
abbrev lv:=[jO,kd,(3271557120,4)]
abbrev lw:=[jO,(44722028544,7),kd,(671252480,4),(ex,4)]
abbrev lx:=[jO,ke,kd,kf,(37077647360,4),(f5,5)]
abbrev ly:=[(bh,10),(f8,8),(8652897,5)]
abbrev lz:=[(162279,8),(13578291,8),(14114165,9)]
abbrev lA:=[(cW,7),(58888249344,8),(ga,4)]
abbrev lB:=[jR,(596379875,7),(fN,7),(38168168675,7),(38177343680,7)]
abbrev lC:=[jS,(dl,7),(gK,9),(8652897,5),(fk,4)]
abbrev lD:=[(ck,7),(301989906,4)]
abbrev lE:=[jT,jR,kf,jQ,(cj,6)]
abbrev lF:=[jR,(eY,8),kf,(cj,6)]
abbrev lG:=[(eI,6),jW,(ed,6),(fl,6)]
abbrev lH:=[km,(54539062400,8),(gL,9),(cT,4),(42949675520,4)]
abbrev lI:=[(ck,7),(cW,7),(en,4)]
abbrev lJ:=[kc,(eP,7),(gc,7),(fl,7)]
abbrev lK:=[(13958696973,6),(30064887552,6),(26843648025,6)]
abbrev lL:=[(bY,9),(ci,10),(eQ,9),(eB,9),kc,(31138633565,9)]
abbrev lM:=[(44034162729,8),(cj,7),(10649600,4)]
abbrev lN:=[ku,(54774414579,11)]
abbrev lO:=[jO,(fp,10),(61218463296,9),(em,4)]
abbrev lP:=[(cn,9),(fr,9),kp,(d4,4)]
abbrev lQ:=[(fm,9),jW,(6923930,7),(dm,7),(11814089408,7),(28998108891,8)]
abbrev lR:=[(gh,7),(ew,7),(453095451,8),ka,jX]
abbrev lS:=[(gh,7),(cW,7),(de,7),(en,4),ka]
abbrev lT:=[jP,(gi,7),(eg,8),(eh,4)]
abbrev lU:=[(bw,7),kg,(ew,6),(bx,6)]
abbrev lV:=[jU,(gD,9),(eR,6),(de,6)]
abbrev lW:=[(eS,7),(gO,7),(dm,7),(ft,4)]
abbrev lX:=[(db,7),(eo,7),(gj,4),(gk,4)]
abbrev lY:=[(38168166435,7),(eo,7),(fu,8),(ex,4)]
abbrev lZ:=[(e1,8),(301989906,4),(fq,4)]
abbrev ma:=[(ea,7),(es,8),(gR,7),(15179385,9),(gS,9),(cT,4)]
abbrev mb:=[(gl,10),kg,(fu,8),(ex,4)]
abbrev md:=[(ge,10),(gl,10),(gQ,10),(gM,11),(fv,10),(63250341946,10),kv,(e3,11),jN,(gg,11),kg,(61069295616,7),(gC,8)]
abbrev me:=[(ck,8),(gT,7),(bV,7),(cm,7)]
abbrev mf:=[(ea,7),(eL,7),(41600,4)]
abbrev mg:=[(bL,9),(45801974442,10),jY,jT,jN,(46892497600,10),(44711280681,7)]
abbrev mh:=[jP,(11998593035,8)]
abbrev mi:=[jU,(dl,6),jW,(ck,6)]
abbrev mj:=[(bo,11),(gR,7),(fW,8),(bH,9)]
abbrev mk:=[jP,(973319808,8),(gq,9),(ck,7),(74898,5)]
abbrev ml:=[(220533,8),(39728601445,7)]
abbrev mm:=[(237177,8),(48318569325,9),(56908537205,9),jX,(fk,4)]
abbrev mo:=[(bY,9),(fA,9),(cc,9),(ci,10),(eB,9),kc,(bx,7)]
abbrev mq:=[(gD,9),(gc,6),(23622411648,6),(20719862995,7)]
abbrev mr:=[(bd,11),(cc,8),(eB,8),(gA,10),(hB,10),jZ]
abbrev ms:=[(fF,9),(eg,7),(hC,7)]
abbrev mt:=[(cb,11),kn,(dj,9),(dr,9),(16361779215,10),jR]
abbrev mu:=[(11451115,10),(721599211,10)]
abbrev mv:=[(cd,10),(cV,7),(dr,9)]
abbrev mw:=[(eQ,8),(bZ,9),kq,(fq,4)]
abbrev mx:=[(13897077,7),(41886157248,7),(ff,7),(hH,7)]
abbrev my:=[(14945913,7),(732692523,7),(fR,7),(436209306,5),(460064475,7)]
abbrev mz:=[jP,(28360417306,9)]
abbrev mA:=[(fa,7),(9853248,7),(es,8),(fx,8)]
abbrev mB:=[jP,(28360417280,8),(dm,7)]
abbrev mC:=[(bH,10),(fo,9),(28360312448,8),(bV,6)]
abbrev mD:=[(954433536,7),(fE,7),(988520448,8)]
abbrev mE:=[(bi,11),(ee,7),(bx,7)]
abbrev mF:=[(gQ,10),(eo,7),(be,9),(fZ,9),(gw,9),kh]
abbrev mG:=[(eJ,7),(cp,8),(54539264000,8),kp,(gj,4)]
abbrev mH:=[kk,(cX,8),(hO,8),kq,jQ]
abbrev mI:=[(cX,8),(cp,8),kp,kq,(gk,4)]
abbrev mJ:=[(cX,8),(cp,8),kp,kq,(bp,6),(db,6)]
abbrev mK:=[(bi,11),(be,9),(dr,9),(fZ,9),(gw,9)]
abbrev mL:=[(e0,7),(db,7),(664535079,7)]
abbrev mM:=[(cq,11),kn,(dj,9),(dr,9),(fn,9),(51266715695,10),(hQ,7)]
abbrev mN:=[kx,km,(bH,9),(eD,9),(gS,9)]
abbrev mO:=[jT,(bV,7),jR,(de,7)]
abbrev mP:=[jN,kd,(aK,9),(aT,9)]
abbrev mQ:=[jN,jR,(cn,9),(fv,9),jQ]
abbrev mR:=[jN,jR,ke,(cn,9),jQ]
abbrev mS:=[jO,(bQ,9),(eb,8),kr,jZ]
abbrev mT:=[jO,(ef,7),kr,(eh,4)]
abbrev mU:=[jO,(bQ,9),kr,(cd,9),(9584640,4)]
abbrev mV:=[jO,(eb,8),kr,(eh,4)]
abbrev mW:=[(cY,12),(fM,12),ky,ks,(dc,11),(fP,11),(29444126427,11),(443131546,9),(e3,10),jQ,jU,kb,(eW,6),kk,(886259764,7),(eT,8),(de,6),(852172850,9)]
abbrev mX:=[(et,12),ks,(ey,12),(fh,11),(el,11),ko,(gb,10),(ci,9),kx,(fm,9),(63265312442,11),(es,8),(29120,5),(fU,7),(cT,4),(ec,4),(bI,9)]
abbrev mY:=[(et,12),(gf,12),ky,(64356335296,12),(dc,11),(bB,11),kt,(gN,10),ko,(bd,11),(44034330665,9),(24702186967,10),(gP,7),(dm,7)]
abbrev mZ:=[(eE,12),(dq,12),(dk,12),(eF,12),(732871403,11),(66521911357,11),(bk,10),(453095451,8),jR,(ci,9),jS,ke,(117469632,6)]
abbrev m2:=[(33806219231,12),(dq,12),(cY,12),(fw,12),(dk,12),(gf,12),(59993193920,12),ks,(ey,12),(fh,11),(dc,11),(fP,11),kt,ku,(el,11),ko,(50164067246,11),(gp,11),(aR,11),jN,(fp,10),(228855,9),(14646720,9),(647653798,9),(922975680,9),(33286125504,9),kr,(59070221815,10),(gr,9),(fJ,10),(hJ,9),(ec,4),(ft,4),(937168375,10),jZ,(cc,8),(fG,7),(ff,7),(fx,7),(903086133,7),(fK,9)]
abbrev m6:=[(eE,12),(gq,10),(bV,7),(704817834,9),(fr,9),(cm,7),(fk,4),(fu,9),(bI,9)]
abbrev m9:=[(eE,12),ky,ks,(bW,12),(988524218,11),(58902408576,11),(28360312474,9),kl,(gr,9),(62159818809,9),(cp,8),(gx,9),(e1,8),(fr,9),(eQ,8),(28353603200,9)]
abbrev nd:=[(bC,12),(et,12),(dq,12),(cY,12),(fw,12),(dk,12),(fM,12),(eF,12),ky,ks,(bW,12),(ey,12),(bd,11),(bP,11),(bo,11),kx,(cq,11),(bR,11),(aR,11),(fL,11),(fS,9),kn,(cn,9),kp,kl,jW,(bj,6),(fl,6),(gn,9),kd,(bZ,9),(38168309760,6),(391999511,8),jU,(fa,6),(704817792,6),(gi,6),ke,(fm,9),(gx,9),(eD,9),(ee,6)]
def nf (n:ℕ):List (ℕ×ℕ) :=
 if h:n=0 then [] else (let d:=n % 128;if d<36 then (List.range 6).map (fun c=>(6*(d/6)+c,6*(d % 6)+c)) else if d<72 then (List.range 6).map (fun r=>(6*r+(d-36)/6,6*r+(d-36) % 6)) else ((List.range 36).filter (fun i=>i/6<(i % 6))).map (fun i=>(i,6*(i % 6)+i/6)))++nf (n/128)
lemma ng:((((((((N (nf 0x33) eI bj jK jK&&N (nf 0x27682cbc8) cT d4 jF jE)&&jK.all (fun a=>jF.contains a))&&((N (nf 0x2658ec0881e5cec8) bY fA (B 4030) jK&&N (nf 0x285c10511) bL fA (B 3966) jK)&&N (nf 0x2f6b0418f) 13312050 10117158 jI jL))&&((N (nf 0x17b5820c897) 53700403200 10117158 jI jL&&N (nf 0x12ba8240b9d) eK eJ jx jw)&&jI.all (fun a=>jx.contains a)))&&((N (nf 0x142f6810b1d) be bZ (B 3838) jI&&N (nf 0x142f7410b1d) bv bZ (B 3582) jI)&&N (nf 0x255eec18f) 8650785 d4 jD jE))&&(((((jL.all (fun a=>jD.contains a)&&N (nf 0x142e6aea084103cec8) 869216307 fB (B 3070) jL)&&N (nf 0x12ad7704288) ea eI jA jE)&&((N (nf 0x16bb8208591) eL eI jA jE&&N (nf 0xb9a3a8210410) eM cV X X)&&N (nf 0xd1d0b) fE bj X X))&&((N (nf 0x1a3a822c81d) eJ cV X X&&N (nf 0x17347410411) cW bj X X)&&N (nf 0x52bd9ba1e5cec8) eb cX X X))&&((N (nf 0x58cc108) bM d4 jA jE&&N (nf 0x58ec108) ec d4 jA jE)&&N (nf 0x956c10a2c896) bf cX X X)))&&(((((N (nf 0x1385) bN d4 jE jE&&N (nf 0x1) 41600 d4 jE jE)&&N (nf 0x2d8208416) b9 cX X X)&&((N (nf 0x1291) aF aF jG jE&&N (nf 0x12ac1644bc8) bN d4 jB jE)&&N (nf 0x1291) aF aF jC jB))&&((N (nf 0x1) ed 11811205131 X X&&X.all (fun a=>a==aX||jA.contains a))&&X.all (fun a=>a==aU||jE.contains a)))&&((X.all (fun a=>a==aN||jx.contains a)&&X.all (fun a=>a==aO||jG.contains a))&&X.all (fun a=>a==aV||jB.contains a))))&&(((((X.all (fun a=>a==aL||jC.contains a)&&X.all (fun a=>a==aW||jz.contains a))&&X.all (fun a=>a==aE||jy.contains a))&&((N (nf 0x9963b105cec8) aD aF X X&&N (nf 0x17348210410) bw cV X X)&&N (nf 0xbdac10628796) bp cV X X))&&((N (nf 0xbc503) ee bj X X&&N (nf 0x2f7410b1d) bq be X X)&&N (nf 0xb1982) ca d4 jD jE))&&((N (nf 0x2768e828b) eP eI jE jE&&N (nf 0xd1d0b) bx eI jE jE)&&N (nf 0x5ed5d84) c5 d4 jE jE)))=true:=by decide +kernel
lemma nh:((((((((N (nf 0x1783) ef cV X X&&N (nf 0x4cb1d811044ec8) bk c6 X X)&&N (nf 0x9563b1644bc8) bL eQ jw jF)&&((N (nf 0x58ec110) c5 d4 jw jE&&N (nf 0x9d6b4741081d) eR eJ jG jw)&&N (nf 0x2858cddc10444b1d) eg 920346624 jG jE))&&((N (nf 0x58cc111) eh d4 jG jE&&X.all (fun a=>a==63||jD.contains a))&&X.all (fun a=>a==aP||jw.contains a)))&&((N (nf 0x14af680c848) cV eJ jv jw&&N (nf 0x1a01) cc eQ jv jF)&&N (nf 0x2858ee0811458ec8) br cX X X))&&(((((N (nf 0x82cd291) bO cV X X&&N (nf 0x9da3a1640ec8) fG eS X X)&&N (nf 0x50b9a3a02288c8) fH eS X X)&&((N (nf 0x99734042cec8) fI 216372 X X&&N (nf 0x41) fJ gA X X)&&N (nf 0xa47c8) ec d4 jv jE))&&((X.all (fun a=>a==aY||jv.contains a)&&N (nf 0x996350420797) eT fK jD jA)&&N (nf 0x1682) d4 d4 jD jE))&&((N (nf 0x4ab4291) bz d4 jD jE&&N (nf 0x13b3022cbc8) bz d4 jB jE)&&N (nf 0x1291) bP bP jC jB)))&&(((((N (nf 0x33) 174762 cV X X&&N (nf 0xcd291) ej cV X X)&&N (nf 0x3b585c448) 46171074603 11814088715 X X)&&((N (nf 0x334a3c0c8) d4 d4 jz jE&&N (nf 0x665c0c8) bz d4 jz jE)&&N (nf 0x6a940c8) aZ d4 jy jE))&&((N (nf 0x256aec40f) eW cV X X&&N (nf 0x285cd1d410220bc8) fL cb X X)&&N (nf 0x4ebddc10628796) eX eI jD jE))&&((N (nf 0x52b1d011458ec8) eY cX X X&&N (nf 0x5eec18f) aZ d4 jD jE)&&N (nf 0x17ba820cb9d) bp eJ jD jw)))&&(((((N (nf 0x6894848) ef eJ jv jw&&N (nf 0x4a3c0c8) ca d4 jv jE)&&N (nf 0x829cb05) e0 eJ jx jw)&&((N (nf 0x2096) db eJ jx jw&&N (nf 0x12b474148c8) cd aQ jv jx)&&N (nf 0x997340620848) bj eI jC jE))&&((N (nf 0x14af6a044c8) aZ d4 jC jE&&N (nf 0x52bdabb02288c8) bk c6 jw jC)&&N (nf 0xbcb84) dc el jD jw))&&((N (nf 0x957410240b48) 9318435 eJ jy jw&&N (nf 0x1741025cec8) e0 eJ jy jw)&&N (nf 0xd4448) em d4 jy jE)))=true:=by decide +kernel
lemma ni:((((((((N (nf 0x132c6b042081e5cec8) 9320675 e1 jy jE&&N (nf 0x266b0410b1e58ec8) fN e1 jy jE)&&N (nf 0x6a04448) 8788032 45067 jy jE)&&((N (nf 0x256a045c8) 36516137088 45067 jy jE&&N (nf 0x285e10b1d) 852176050 37590284515 jC jy)&&N (nf 0x12b576048c8) fP 869219571 jD jC))&&((N (nf 0xb8884) eM eJ jD jw&&N (nf 0xb9d02) 73746 d4 jD jE)&&N (nf 0x66b8884) 369190294 28353496730 jD jw))&&((N (nf 0x33) 443131546 374957462 jD jD&&N (nf 0xb5d410a2c896) cg cX X X)&&N (nf 0x256b0440f) eK cV X X))&&(((((N (nf 0x7620817) e3 61218463353 X X&&N (nf 0xbc503) 886259764 eS X X)&&N (nf 0x41669488a) de cV X X)&&((N (nf 0x4cd20811040b48) fa eJ jy jw&&N (nf 0x142e6aea084103cec8) 852172850 10383399 jD jy)&&N (nf 0x4cb1d881e5cec8) cc fA (B 4029) jK))&&((N (nf 0x50b8211) 11995755200 fA (B 3965) jK&&N (nf 0x12b41644bc8) en d4 jF jE)&&jH.all (fun a=>jF.contains a)))&&((N (nf 0x5cd1d410820848) 241338 23991510400 jJ jH&&N (nf 0x957bb022c897) fb eT jz jy)&&jJ.all (fun a=>jz.contains a))))&&(((((N (nf 0xb9abb103cb48) 15445632 23991510400 jJ jH&&N (nf 0x1a82103cb48) fR 374957440 jJ jI)&&N (nf 0x33) c6 fS (B 3837) jJ)&&((N (nf 0x275acc111) 46182346752 10383399 jy jy&&N (nf 0x50bc197) bQ c6 jy jC)&&N (nf 0x132c6a20848) 9853248 eI jy jE))&&((N (nf 0x1d41105cec8) fT eJ jy jw&&N (nf 0x4cea0881e5cec8) fU eJ jy jw)&&N (nf 0x13ad6a20848) 10918464 eI jy jE))&&((N (nf 0xcd291) 46182170667 10383399 jy jy&&N (nf 0x6a940c8) eX eI jy jE)&&N (nf 0x4eb5d41022cbc8) eo eJ jy jw)))&&(((((N (nf 0x956b30a2c81d) cd aQ jy jy&&N (nf 0x276a2cec8) 45108169344 eI jy jE)&&(B 2045).all (fun a=>jy.contains a))&&((N (nf 0x66b8884) bw eJ jD jw&&N (nf 0x95abb023cbc8) be be jC jD)&&N (nf 0xbda82125cec8) dh e1 jC jE))&&((N (nf 0x2658207c8) bM d4 jC jE&&N (nf 0x95abb023cbc8) di bB jD jC)&&N (nf 0x50b9d41042881d) fW 26843649625 jA jE))&&((N (nf 0x52bdd831440b1d) dh 26843649625 jA jE&&N (nf 0x142c68ec108) 216320 45067 jA jE)&&N (nf 0xecb88) es 26843649625 jA jE)))=true:=by decide +kernel
lemma nj:((((((((N (nf 0x16) 637692326 fK jA jA&&N (nf 0x58cc108) 29120 45067 jA jE)&&N (nf 0x5ecddc1082889d) fg eJ jE jw)&&((N (nf 0x2f6aec18a) ee eI jE jE&&N (nf 0x33) bj eI jE jE)&&N (nf 0x19bb822889d) cV eJ jE jw))&&((N (nf 0x3a) 73746 d4 jE jE&&N (nf 0x95abb023cbc8) bh c6 X X)&&N (nf 0x4abdd83) em d4 jE jE))&&((N (nf 0x3a) 77843 45067 jE jE&&N (nf 0x25683cb48) fg eJ jv jw)&&N (nf 0x291440b48) c5 d4 jv jE))&&(((((N (nf 0x95abb023cbc8) di bB jx jv&&N (nf 0x95abb023cbc8) bC bC jB jA)&&N (nf 0x95abb023cbc8) bC bC jC jD)&&((N (nf 0x95abb023cbc8) bC bC jv jx&&N (nf 0x95abb023cbc8) bC bC jy jE)&&N (nf 0x33) et bC X X))&&((N (nf 0x132c042889d) gC fK jw jA&&N (nf 0x5b04108) bt cX X X)&&N (nf 0x12af770419d) bE cX X X))&&((N (nf 0x13340a2c81d) bF bj X X&&N (nf 0x14af6a10411) eR cV X X)&&N (nf 0x12ac6aea081163cbc8) bG gD X X)))&&(((((N (nf 0x28) 664697280 fe jw jw&&N (nf 0x13af820c79d) aS cX X X)&&N (nf 0x4ab5985163cb1d) gE aQ X X)&&((N (nf 0x1d0b) bx bj X X&&N (nf 0x12af770419d) dj fZ X X)&&N (nf 0x4ab5d05) 49085153280 920125494 jw jw))&&((N (nf 0x13b31640ec8) gF eS X X&&N (nf 0x9dabb1640ec8) gG eS X X)&&N (nf 0x1405) ch bB jv jv))&&((N (nf 0x13b31658ec8) dl eI jB jE&&N (nf 0x4ab598b2258ec8) ew eI jB jE)&&N (nf 0xa5a841240b48) f5 45067 jB jE)))&&(((((N (nf 0x585c548) 3271557120 d4 jC jE&&N (nf 0x7428ec8) 44722028544 eJ jz jw)&&N (nf 0xa59bb1440b48) 671252480 d4 jz jE)&&((N (nf 0x665c548) ex d4 jz jE&&N (nf 0x12b51658ec8) 37077647360 d4 jy jE)&&N (nf 0x350820848) f5 45067 jy jE))&&((N (nf 0x28) ey dk X X&&N (nf 0x12af6a047c8) f8 26843649625 jB jE)&&N (nf 0x296a044c8) 8652897 45067 jB jE))&&((N (nf 0x95abb023cbc8) fh dc jA jB&&N (nf 0xa5a811240b48) 162279 26843649625 jB jE)&&N (nf 0x4ad5d41023cbc8) 13578291 fK jB jA)))=true:=by decide +kernel
lemma nl:((((((((N (nf 0x4ad5d84143cbc8) 14114165 fe jB jA&&N (nf 0x52bdabb02288c8) el fh jA jB)&&N (nf 0x1405) ch bB jA jA)&&((N (nf 0x4ab5a0b2258ec8) cW eI jF jE&&N (nf 0x4cb9a3b1044ec8) 58888249344 fK jF jA)&&N (nf 0x13b41658ec8) ga d4 jF jE))&&((N (nf 0x26750420b2058ec8) gb 67612434432 jA jF&&N (nf 0x17358208bc8) 24696157632 11995710155 jA jC)&&N (nf 0x13ba0a2c81d) bF eI jw jE))&&((N (nf 0x255a1481d) ex d4 jw jE&&N (nf 0x41) aT bH jw jw)&&N (nf 0x132c66e8211) dl bj X X))&&(((((N (nf 0x41) aT bH jG jG&&N (nf 0xb8548) aQ aQ jB jD)&&N (nf 0x354a3c0c8) 596379875 95703 X X)&&((N (nf 0x6a3c0c8) fN 162279 X X&&N (nf 0xa57b502288c8) 38168168675 95703 X X)&&N (nf 0x5ed408a2258ec8) 38177343680 162279 X X))&&((N (nf 0x27662cbc8) fk d4 jB jE&&N (nf 0xa17340228bc8) bF eI jC jE)&&N (nf 0x41) aT bH jC jC))&&((N (nf 0xb8548) aQ aQ jz jx&&N (nf 0x3a52741c8) ej eJ jz jw)&&N (nf 0xe8ec8) cj eJ jz jw)))&&(((((N (nf 0x13b41658ec8) ck eI jF jE&&N (nf 0x344a580c8) 301989906 d4 jF jE)&&N (nf 0x41) aT bH jy jF)&&((N (nf 0x255ecc191) cj cV X X&&N (nf 0x33) eI bj X X)&&N (nf 0x4cd028b) fl bj X X))&&((N (nf 0x14af760c510) 54539062400 26843649625 jA jE&&N (nf 0xa0248) gL gL jA jC)&&N (nf 0x2d7414591) cT d4 jA jE))&&((N (nf 0x2d7614591) 42949675520 d4 jA jE&&N (nf 0xb59c10a2c81d) fU eJ jA jw)&&N (nf 0x2658ea0881e5cec8) bI 28353603200 jA jF)))&&(((((N (nf 0xa57b31e5cec8) bI fA (B 4027) jK&&N (nf 0x95abb023cbc8) fB fB (B 3963) jL)&&N (nf 0x142e66ee0811e5cec8) bY 28353603200 jE jF)&&((N (nf 0x4cb00881e5cec8) eP eI jC jE&&N (nf 0x996081e5cec8) gc eI jC jE)&&N (nf 0x285cd00881e5cec8) fl eI jC jE))&&((N (nf 0x285cd20811044ec8) ci ci jE jC&&N (nf 0x2658cdd811e5cec8) eQ 28353603200 jE jF)&&N (nf 0x5ccddc11e5cec8) eB 28353603200 jE jF))&&((N (nf 0x959ba0244ec8) 13958696973 369190272 jE jF&&N (nf 0x17337444ec8) 30064887552 369190272 jE jF)&&N (nf 0x12b30244ec8) 26843648025 369190272 jE jF)))=true:=by decide +kernel
lemma nm:(((((((((B 3835).all (fun a=>jE.contains a)&&N (nf 0xa173a082089d) bL fA (B 3579) jK)&&(B 3067).all (fun a=>jE.contains a))&&(((B 2043).all (fun a=>jy.contains a)&&N (nf 0x12b576048c8) bh fS (B 4023) jJ)&&N (nf 0x957b5760c797) 44034162729 10117158 jM jL))&&((jM.all (fun a=>jz.contains a)&&N (nf 0x5aec10f) 10649600 d4 jx jE)&&jM.all (fun a=>jx.contains a)))&&((N (nf 0xb4502) ge gb (B 3959) jM&&N (nf 0x34) fn bZ (B 3831) jI)&&(B 2039).all (fun a=>jy.contains a)))&&(((((N (nf 0x285e0cb9d) eC bB jx jD&&N (nf 0x132f680cb9d) bZ be jx jD)&&N (nf 0x99a3a8214816) fo fZ X X)&&((N (nf 0xbd9bb820c511) cm cV X X&&N (nf 0x28) fp aF X X)&&N (nf 0x12ad8214896) fT eJ jx jw))&&((N (nf 0x4aec10f) em d4 jx jE&&N (nf 0x4cb1d811044ec8) bk c6 jG jv)&&N (nf 0xbcb84) dc el jx jG))&&((N (nf 0x12b5023cbc8) cn c6 X X&&N (nf 0x5cec10f) fq d4 jx jE)&&N (nf 0x12b5023cbc8) fr fe jz jx)))&&(((((N (nf 0x33) bv be X X&&N (nf 0x12b576048c8) bB gM jx jz)&&N (nf 0x33) 6923930 eS X X)&&((N (nf 0x4cd028b) dm eS X X&&N (nf 0x1) 11814089408 11814088715 X X)&&N (nf 0x17348210410) 385970199 162279 X X))&&((N (nf 0x956b4741441d) 28998108891 391999511 X X&&N (nf 0x255ad5dc1022c8c8) ch gM jx jz)&&N (nf 0x9d9811658ec8) gh eI jB jE))&&((N (nf 0x9d73382087c8) 453095451 26843649625 jB jE&&N (nf 0x2758cdd821644bc8) aG aG jE jB)&&N (nf 0x2d741481d) ga d4 jw jE)))&&(((((N (nf 0xa56348208817) fH 920346624 jw jE&&N (nf 0x285c10511) gh eI jG jE)&&N (nf 0x2e7410411) cW eI jG jE)&&((N (nf 0xe929d) de eJ jG jw&&N (nf 0x5ce8111) en d4 jG jE)&&N (nf 0x4eb4111) bN d4 jG jE))&&((N (nf 0x2e661081d) gi eJ jG jw&&N (nf 0x2658d6081103cb48) bw eJ jC jw)&&N (nf 0x132c7410411) ew bj X X))&&((N (nf 0x2758cdd821644bc8) aG aG jz jD&&N (nf 0x2758cdd821644bc8) aG aG jF jw)&&X.all (fun a=>a==bu||jF.contains a))))=true:=by decide +kernel
lemma nn:((((((((N (nf 0xcdd821044bc8) 44034330665 10383399 jx jy&&N (nf 0x1405) gO eS X X)&&N (nf 0xd1d0b) gP eS X X)&&((N (nf 0x99741022cbc8) ge 67612434432 jw jF&&N (nf 0x275aea081165cec8) db eJ jy jw)&&N (nf 0x354a580c8) gj d4 jy jE))&&((N (nf 0x6a9c5c8) gk d4 jy jE&&N (nf 0x275aea081165cec8) gl gl jw jy)&&N (nf 0x9ddc10a2c81d) 38168166435 eI jw jE))&&((N (nf 0x41) eo eJ jw jw&&N (nf 0x669488a) fu fK jw jA)&&N (nf 0xb5402) gQ aQ jw jw))&&(((((N (nf 0x957b482047c8) e1 26843649625 jF jE&&N (nf 0x14b482247c8) fq d4 jF jE)&&N (nf 0x12b5023cbc8) gM bB jw jF)&&((N (nf 0x1682) fv aQ jw jw&&N (nf 0x275aec10b225cec8) 63250341946 aQ jw jy)&&N (nf 0x5aec288) gR eI jA jE))&&((N (nf 0x95a84143cbc8) 15179385 fe jA jF&&N (nf 0xcd291) 44034165353 fK jA jA)&&N (nf 0xa) e3 61218463353 jw jA))&&((N (nf 0x16bb0a2081d) 61069295616 eI jw jE&&(B 4015).all (fun a=>jw.contains a))&&N (nf 0x2d4c58148) 51254587392 gb (B 3951) jM)))&&(((((N (nf 0x2766e8296) bq bZ (B 3823) jI&&(B 3567).all (fun a=>jw.contains a))&&(B 3055).all (fun a=>jw.contains a))&&(((B 2031).all (fun a=>jw.contains a)&&N (nf 0x2658ec0881e5cec8) bk fS (B 3999) jJ)&&N (nf 0x3352747c8) bI fA (B 3935) jK))&&((N (nf 0x68bcb84) gn bZ (B 3807) jI&&N (nf 0x265acdd81103cec8) bY fA (B 3551) jK)&&N (nf 0x956c10a2cb1d) ck eX jH jL))&&((N (nf 0x2f750419d) gT eJ jG jw&&jH.all (fun a=>jG.contains a))&&N (nf 0x17ba0624b1d) bV eJ jG jw)))&&(((((N (nf 0x74bce83) cm eJ jG jw&&N (nf 0x52bd9bb1e5cec8) ea eI jz jE)&&N (nf 0x14b3763cec8) eL eI jz jE)&&((N (nf 0x66947c8) 41600 d4 jz jE&&N (nf 0x9963b105cec8) bL bI jG jz)&&N (nf 0x58e818a1e58ec8) 45801974442 67612434432 jG jF))&&((N (nf 0x1291) aK aK jG jE&&N (nf 0x5b04108) 46892497600 aG jG jG)&&N (nf 0x4aee09d) 44711280681 eJ jG jw))&&(((B 2015).all (fun a=>jG.contains a)&&N (nf 0x997011240b48) 11998593035 920346624 jB jE)&&N (nf 0x285e0cb9d) eC bB jv jv)))=true:=by decide +kernel
lemma no:((((((((N (nf 0x66b8884) ck bj X X&&N (nf 0x957b476047c8) 973319808 26843649625 jF jE)&&N (nf 0x4acdd841444ec8) gq fe jF jw)&&((N (nf 0x344a3c0c8) 74898 45067 jF jE&&N (nf 0x33) 732871403 dc jB jB)&&N (nf 0x4abe084) 153957 369190272 jB jF))&&((N (nf 0x33) 237177 220533 jB jB&&N (nf 0x12b47620797) 48318569325 gL jB jC)&&N (nf 0xa57b576108c8) 39728601445 ff jB jA))&&((N (nf 0xa) 66521911357 65498505085 jB jB&&N (nf 0x2c6a08817) bk bh jB jB)&&N (nf 0x285cd20811044ec8) ci ci jB jA))&&(((((N (nf 0x28) 117469632 369190272 jB jF&&N (nf 0x5ad4088) bY bI jC jz)&&N (nf 0xb8884) fA 28353603200 jC jF)&&((N (nf 0xd5688) cc bI jC jz&&N (nf 0x285ad2088) eB bI jC jz)&&N (nf 0x4cb5981103cec8) bx eI jC jE))&&((N (nf 0xa1a01) eB eQ jv jF&&N (nf 0x1405) gc bj X X)&&N (nf 0x5) 23622411648 bj X X))&&((N (nf 0xa173402288c8) 20719862995 95703 X X&&N (nf 0x947c8) bM d4 jv jE)&&N (nf 0x74bce83) dr be X X)))&&(((((N (nf 0x9d733770410b2058ec8) fF fF jv jw&&N (nf 0x9d9811640ec8) eg eS X X)&&N (nf 0xa028b) hC eS X X)&&((N (nf 0x50b9a81103cbc8) fh el jv jG&&N (nf 0x957bb022479d) 704817834 eT jz jy)&&N (nf 0x33) dc 732871403 jv jz))&&((N (nf 0x33) fP 990101243 jv jz&&N (nf 0x33) di gM jv jz)&&N (nf 0x66bcb84) el 732871403 jv jz))&&((N (nf 0x16) 50164067246 49404373934 jv jv&&N (nf 0x132f680cb9d) bZ be X X)&&N (nf 0x2f68e819d) bK be X X)))&&(((((N (nf 0x34) gp 63366475835 jv jF&&N (nf 0x50bc197) bQ c6 jv jv)&&N (nf 0x9d6bb820841d) 38168309795 28353496730 jG jw)&&((N (nf 0xa173502208c8) 228855 38168312035 jv jG&&N (nf 0x2658ea0881e5cec8) 48318569280 28353496730 jy jw)&&N (nf 0x2d66ec417) 14646720 65498505024 jv jy))&&((N (nf 0x33) 647653798 715827882 jv jz&&N (nf 0x996411044ec8) f8 fW jv jD)&&N (nf 0x5b04108) bI eQ jy jF))&&((N (nf 0xd5688) 33286125504 63351013056 jv jy&&N (nf 0x4abddc10624b1d) bg fZ X X)&&N (nf 0x4ad5d82103cb48) 13897077 374957440 jv jx)))=true:=by decide +kernel
lemma np:((((((((N (nf 0x13af6aee089225cec8) 41886157248 374957440 jv jx&&N (nf 0xd5d82103cb48) ff 374957440 jv jx)&&N (nf 0x4166747c8) hH hH jv jx)&&((N (nf 0x95abb023cbc8) gr fe jv jx&&N (nf 0x17ba0624b1d) hJ fZ X X)&&N (nf 0x95a82103cb48) 14945913 374957440 jz jx))&&((N (nf 0x354a3c0c8) 732692523 eS X X&&N (nf 0x1a82103cb48) fR 374957440 jz jx)&&N (nf 0x9d734042cec8) 436209306 216372 X X))&&((N (nf 0x940c8) 460064475 460064475 jz jx&&N (nf 0x33) 937168375 1005326075 jv jz)&&N (nf 0x1783) fx eS X X))&&(((((N (nf 0x12b576047c8) 903086133 374957440 jv jx&&N (nf 0x957b5022c897) fK eT jv jy)&&N (nf 0x2f740c59d) 28360417306 60144455224 jz jF)&&((N (nf 0x95a84143cbc8) es e1 jy jE&&N (nf 0xd5d84143cbc8) fx 920346624 jy jE)&&N (nf 0x6aec417) gq 14114165 jz jy))&&((N (nf 0x50e8ec8) bV eJ jz jw&&N (nf 0x287428ec8) cm eJ jz jw)&&N (nf 0xccbc8) fk d4 jz jE))&&((N (nf 0x2f7610817) fu eT jz jy&&N (nf 0x16347424848) 28360417280 920346624 jF jE)&&N (nf 0x16341240b48) 28360312448 920346624 jF jE)))&&(((((N (nf 0x17b37704191) bV cV X X&&N (nf 0xbc503) 954433536 eI jE jE)&&N (nf 0x1d0b) fE eI jE jE)&&((N (nf 0x33) 988520448 920346624 jE jE&&N (nf 0x74bce83) bW bW jx jD)&&N (nf 0x74bce83) gw fZ X X))&&((N (nf 0x74bce83) bW bW jG jw&&N (nf 0x74bce83) bi bi jx jD)&&N (nf 0x74bce83) cp cX X X))&&((N (nf 0x1734042889d) 54539264000 fK jw jA&&N (nf 0x1d90) gj d4 jw jE)&&N (nf 0x74bce83) bi bi jG jw)))&&(((((N (nf 0x285c04548) bp eJ jC jw&&N (nf 0x295ece08a2058ec8) hO cX X X)&&N (nf 0x14b37624bc8) gk d4 jz jE)&&((N (nf 0x74bce83) bi bi jF jz&&N (nf 0x74bce83) bi bi jy jC)&&N (nf 0x35762c797) db cV X X))&&((N (nf 0x33) 988524218 bB jF jF&&N (nf 0x5) 58902408576 bB jF jF)&&N (nf 0x5acc209205cec8) eS 920346624 jC jE))&&((N (nf 0x66b8884) 28360312474 374957462 jF jC&&N (nf 0x95abb023cbc8) gr fe jF jw)&&N (nf 0x959bb0244ec8) 62159818809 fe jF jw)))=true:=by decide +kernel
lemma nq:((((((((N (nf 0x1a90) gx gD X X&&N (nf 0x12b5023cbc8) fr fe jF jw)&&N (nf 0x285e0cb9d) fn be X X)&&((N (nf 0x12b576047c8) 664535079 eS X X&&N (nf 0x1d0b) hQ eS X X)&&N (nf 0x4ad5d81163cbc8) eD gD X X))&&((N (nf 0x1291) aK aK jC jB&&N (nf 0x41) aT bH X X)&&N (nf 0x1682) fv aQ X X))&&((N (nf 0x1682) cq cq jz jC&&N (nf 0x50bc197) bQ c6 X X)&&N (nf 0x5ecddc10624817) ef eJ jE jw))&&(((((N (nf 0x1985) eh d4 jE jE&&N (nf 0x956b30a2c81d) cd aQ X X)&&N (nf 0x58ec10f) 9584640 d4 jx jE)&&((N (nf 0x33) fS c6 X X&&N (nf 0x1405) gn be X X)&&N (nf 0x132c042889d) 38168309760 cV X X))&&((N (nf 0x4ad440f) fa cV X X&&N (nf 0xcd784) 704817792 cV X X)&&N (nf 0x17348210411) gi cV X X))&&((f4 bY 9 14 (B 4030)&&f4 bL 9 14 (B 3966))&&f4 be 10 14 (B 3838))))&&(((((f4 bv 10 14 (B 3582)&&f4 869216307 10 14 (B 3070))&&f4 fB 10 14 jL)&&((f4 cc 9 14 (B 4029)&&f4 11995755200 9 14 (B 3965))&&f4 c6 10 14 (B 3837)))&&((f4 fS 10 14 jJ&&f4 fA 9 14 jK)&&f4 aR 11 14 (B 2045)))&&((f4 bI 9 14 (B 4027)&&f4 fB 10 14 (B 3963))&&f4 cl 11 14 (B 3835))))&&(((((f4 bL 9 14 (B 3579)&&f4 cl 11 14 (B 3067))&&f4 aR 11 14 (B 2043))&&((f4 cl 11 14 jE&&f4 bh 10 14 (B 4023))&&f4 ge 10 14 (B 3959)))&&((f4 fn 10 14 (B 3831)&&f4 gb 10 14 jM)&&f4 bZ 10 14 jI))&&((f4 aR 11 14 (B 2039)&&f4 bJ 12 14 (B 4015))&&f4 51254587392 10 14 (B 3951))))=true:=by decide +kernel
lemma nr:((((((f4 bq 10 14 (B 3823)&&f4 bJ 12 14 (B 3567))&&f4 bJ 12 14 (B 3055))&&f4 bJ 12 14 (B 2031))&&(((f4 bJ 12 14 jw&&f4 bk 10 14 (B 3999))&&f4 bI 9 14 (B 3935))&&f4 gn 10 14 (B 3807)))&&((f4 bY 9 14 (B 3551)&&f4 eD 10 14 jH)&&f4 bo 11 14 (B 2015)))&&((f4 bo 11 14 jG&&f4 cl 11 14 jC)&&f4 aR 11 14 jy))=true:=by decide +kernel
lemma nt:((((((a4 bj 83074 8468 bX 0 0 6 []&&a4 d4 32770 8200 15 0 0 3 [])&&a4 fA 10737517698 17179877912 aJ ax 2402 9 [(eI,7),(cT,4)])&&a4 10117158 8404994 1712164 262143 0 0 7 [])&&(((a4 eJ 11005853698 17347641368 bX 0 0 6 []&&a4 bZ 2155941891 52618469424 cU az 145570 10 kN)&&a4 fB 8411331 1974564 aH ax 2466 10 kO)&&a4 eI 99458 8728 bX 0 0 6 []))&&(((a4 aK fC fD aB ax 2210 9 kE&&a4 cV 18562 139556 bX 0 0 5 [])&&a4 bj 83074 8468 bX 0 0 5 [])&&a4 cX 11005952002 17347649560 b3 ay 8788065 7 kP))&&(((a4 50466061295 10737473731 39728587564 aA ay 10119328 10 kQ&&a4 cY gy gz aI 32 32 11 [(50466061295,11)])&&a4 aF cZ c4 aH ax 2210 9 kE)&&a4 aF cZ c4 aH az 153953 9 [jV,ka,(41600,4)]))=true:=by decide +kernel
lemma nv:((((((a4 aF cZ c4 aH ax 2145 9 kF&&a4 aF cZ c4 aH ax 2401 9 [jV,ka])&&a4 11811205131 10737455107 1073750024 262143 0 0 5 [])&&a4 aF cZ c4 aH az 145505 9 kG)&&(((a4 be 813776898 106569780 cU az 141474 8 kR&&a4 cb eN eO aw az 157792 10 [jN,kh,kb])&&a4 cb eN eO aw ay 10107104 10 kS)&&a4 c6 8473730 5906740 aB ax 2210 8 [(bj,6),(ef,6)]))&&(((a4 eQ 10737520643 18253619224 aJ 0 0 7 []&&a4 fF 10754248707 5603598348 aH 32 32 8 [(bL,8)])&&a4 cb eN eO aw aC 646322272 10 kT)&&a4 920346624 813776896 106569728 aJ 0 0 7 []))&&(((a4 cb eN eO aw aC 646584544 10 kU&&a4 cb eN eO aw az 137312 10 [jN,(bk,9),kh])&&a4 eS 83074 5775636 aJ 0 0 6 [])&&a4 216372 84992 131380 bX 0 0 4 []))=true:=by decide +kernel
lemma nx:((((((a4 gA ei 22783460124 aw aC 613034209 9 kV&&a4 cY gy gz aI aC 663107872 11 kW)&&a4 cY gy gz aI 32 33 11 kz)&&a4 fK 8407170 1712420 aJ 0 0 7 [])&&(((a4 gB 10745843715 35436503080 aB az 153953 9 [(eT,8),(d4,4),jX]&&a4 bP eU eV aA 32 32 10 [(gB,10)])&&a4 aK fC fD aB ax 2405 9 [ka,jX])&&a4 bP eU eV aA ax ax 10 [jY,jO]))&&(((a4 11814088715 10737455107 1076633608 b3 0 0 6 []&&a4 aK fC fD aB ay 8792226 8 kX)&&a4 bP eU eV aA ay 10119264 10 kY)&&a4 bP eU eV aA aC 613574752 10 kZ))&&(((a4 bP eU eV aA 32 32 10 kB&&a4 fM 10745912515 52620567096 aI ax ax 11 [(bP,11),(fL,11)])&&a4 aQ ek eZ aB ay 9853026 9 k3)&&a4 bs c9 da aI ay 9845025 11 [jS,kk,jU,jW]))=true:=by decide +kernel
lemma ny:((((((a4 c6 8473730 5906740 aB az 153762 9 [(cV,7),(ef,7),kb]&&a4 aQ ek eZ aB ax 2210 9 [(e0,7),(db,7)])&&a4 bA 10745924738 55842579260 ce ax 2145 11 [(c6,10),(cd,10)])&&a4 bA 10745924738 55842579260 ce 32 32 11 [(fL,11)])&&(((a4 c6 8473730 5906740 aB ax 2402 9 [kc,jQ]&&a4 el 2701154499 39829250340 aA 32 32 10 kH)&&a4 eT 2155876355 35434405920 aJ az 149601 8 la)&&a4 e1 805391488 100802816 aJ 0 0 7 []))&&(((a4 45067 36867 8200 255 0 0 4 []&&a4 37590284515 2155878595 35434405920 fO aC 613554272 9 lc)&&a4 869219571 830545091 38674480 aM 32 32 10 [(852176050,10)])&&a4 aG cf fQ aB ay 9853026 9 ld))&&(((a4 29444126427 11022734531 18421391896 aM 32 32 10 kA&&a4 28353496730 11005854850 17347641880 b3 0 0 7 [])&&a4 374957462 268518530 106438932 dd 32 32 8 [(369190294,8)])&&a4 61218463353 8598428737 52620034616 aw ay 9320545 9 [jV,kl,(eK,6),jW]))=true:=by decide +kernel
lemma nz:((((((a4 10383399 8409091 1974308 aJ az 149601 8 le&&a4 23991510400 2416002176 21575508224 b3 32 36 8 [(en,4)])&&a4 374957440 268518528 106438912 aJ 0 0 7 [])&&a4 fS 8490114 6955576 aB ay 9050209 10 lf)&&(((a4 bg 8598378560 39731987200 aB ay fV 9 lg&&a4 aQ ek eZ aB az 141472 9 lh)&&a4 aR df dg aw aE 39267473506 11 li)&&a4 be 813776898 106569780 cU az 153762 9 [(bw,7),kk,kb]))&&(((a4 bB ep er aw ay 10103008 10 [(be,10),kc,km,jZ]&&a4 bC fc fd aI 32 32 11 kI)&&a4 26843649625 8590038081 18253611544 aJ 0 0 7 [])&&a4 fe fX fY aH 32 36 8 [jZ]))&&(((a4 ff 8391810 5767476 aJ 0 0 6 []&&a4 920128950 813698178 106430772 aB az 145504 8 [km,(ff,7),(fI,5)])&&a4 bB ep er aw aC 629545122 10 lj)&&a4 654473703 553670851 100802852 aB 32 32 8 [(637692326,8)]))=true:=by decide +kernel
lemma nA:((((((a4 bC fc fd aI aC 646592736 11 lk&&a4 bB ep er aw aC 646854883 10 ll)&&a4 bC fc fd aI aC 647899424 11 lm)&&a4 bB ep er aw ay 10098912 10 ln)&&(((a4 bC fc fd aI az 153954 11 [kn,(bw,6),(bp,6)]&&a4 gD 2432782339 22649249812 aH az 141474 8 lp)&&a4 bR eu ev aA ay 8792226 10 [(gC,8),kd,ke,kf])&&a4 fe fX fY aH 32 36 8 [(c5,4)]))&&(((a4 aQ ek eZ aB ax ax 8 [jR,(eY,8)]&&a4 fZ 11005968386 21709725724 aB az 141472 8 lq)&&a4 920125494 813694978 106430516 4294967295 0 0 6 [])&&a4 51266718656 11299457216 39967261440 aM ay 9054368 9 lr))&&(((a4 dk gH gI bl aC 562702496 11 lt&&a4 dk gH gI bl 32 32 11 kJ)&&a4 bR eu ev aA aC 630073568 10 lu)&&a4 bR eu ev aA az 157856 10 lv))=true:=by decide +kernel
lemma nB:((((((a4 bR eu ev aA aC 647637216 10 lw&&a4 bR eu ev aA aE 40374773920 10 lx)&&a4 bR eu ev aA 32 32 10 kB)&&a4 dk gH gI bl 32 32 11 [(bR,11)])&&(((a4 bh 562057219 102637604 aB 0 0 9 []&&a4 dc 562059459 102637860 aA az 153760 10 ly)&&a4 fh 8477891 6168884 aA az 137378 10 lz)&&a4 67612434432 11542839296 56069595136 fO az 153698 9 lA))&&(((a4 11995710155 10754195651 1241514504 aJ 0 0 6 []&&a4 ci gJ 22548586772 aB 32 33 8 [(24696157632,7)])&&a4 bc bS bT aA 32 32 10 kC)&&a4 bH ei fj aB az 153762 9 [kg,(eJ,7),(ex,4)]))&&(((a4 bc bS bT aA 32 32 10 kK&&a4 bH ei fj aB ax 2273 9 [jU,(dl,6)])&&a4 95703 87235 8468 4294967295 0 0 6 [])&&a4 162279 22723 139556 aJ 0 0 6 []))=true:=by decide +kernel
lemma nC:((((((a4 gK 2709522627 35467821088 dd aC 562436192 8 lB&&a4 bc bS bT aA aC 647370976 10 lC)&&a4 bH ei fj aB 32 34 9 [kg])&&a4 bc bS bT aA ay 10098848 10 [jT,jR,kf,jQ])&&(((a4 bc bS bT aA az 145632 10 [jS,(ej,7),(cj,7)]&&a4 bH ei fj aB ax 2402 9 lD)&&a4 bc bS bT aA aC 614078624 10 lE)&&a4 bc bS bT aA ay 9574562 10 lF))&&(((a4 fm 10737521859 18253619736 cU ay fV 8 lG&&a4 gL 10745810050 51546423864 aB 32 36 8 [jQ])&&a4 63265312442 11551116418 51714196024 aw aC 647633058 10 lH)&&a4 28353603200 11005953152 17347650048 aJ az 149601 8 lI))&&(((a4 ci gJ 22548586772 aB ay fV 9 lJ&&a4 369190272 268518528 100671744 bX 0 0 5 [])&&a4 31138633565 8590054465 22548579100 aH az 141474 8 lK)&&a4 cl 10737538243 22548587292 aw aE 37120256098 11 lL))=true:=by decide +kernel
lemma nD:((((((a4 gb 8598362177 35435971112 fO az 157922 10 lM&&a4 bB ep er aw 32 32 10 [(be,10)])&&a4 54774414579 2155945155 52618469424 aA 32 32 10 [(bZ,10)])&&a4 gf 2155961539 56914485556 bl ax ax 11 lN)&&(((a4 gg 11567890435 52788199480 aM az 149600 10 [jS,(fo,9),(cm,6)]&&a4 bs c9 da aI 32 32 11 [(gg,11)])&&a4 61218463296 8598428736 52620034560 aH ax 2144 8 [kl,(fT,7)])&&a4 63366479552 10745912512 52620567040 aA ay 10098720 10 lO))&&(((a4 64356335296 11567996096 52788339200 aI 32 32 11 [(63366479552,11)]&&a4 fe fX fY aH 32 36 8 [(fq,4)])&&a4 gM 830574595 174989368 aw ay 10098785 10 lP)&&a4 391999511 285298691 106700820 aB 32 32 7 [(385970199,7)]))&&(((a4 gN 10737521859 18260697624 aA aE 36012959968 9 lQ&&a4 bd bn bU aA az 157920 10 [jP,(bw,7),kb])&&a4 aG cf fQ aB aC 630593698 9 lR)&&a4 bd bn bU aA az 145632 10 [jP,(eP,7),(bx,7)]))=true:=by decide +kernel
lemma nE:((((((a4 aG cf fQ aB az 153698 9 [kg,(bL,8),(ga,4)]&&a4 bd bn bU aA ax 2208 10 [jP,(fH,8)])&&a4 aG cf fQ aB aC 630597794 9 lS)&&a4 bd bn bU aA ay 10103008 10 lT)&&(((a4 bd bn bU aA 32 32 10 kA&&a4 bd bn bU aA ay 9586915 10 lU)&&a4 bd bn bU aA ay 9586786 10 lV)&&a4 ft 1089 5505300 262143 0 0 3 []))&&(((a4 24702186967 gJ 22554616084 aw ay 9840802 9 lW&&a4 gl 11551113218 51714195512 cU ay 9853090 9 lX)&&a4 aQ ek eZ aB ay 9836706 9 lY)&&a4 bB ep er aw az 158114 10 lZ))&&(((a4 co cf gm aw 32 32 10 kA&&a4 fe fX fY aH 32 32 8 [(e1,8)])&&a4 gS 8598326337 52619903544 cU 32 32 8 [(44034165353,8)])&&a4 61218463353 8598428737 52620034616 aw aE 41364633763 10 ma))=true:=by decide +kernel
lemma nF:((((((a4 gg 11567890435 52788199480 aM ay 10103008 10 mb&&a4 bJ 11567992835 52788338744 bl hV 0x249658628618a28628a2 12 md)&&a4 eX 562036739 34340896 bX 0 0 7 [])&&a4 eD 11551116416 51714195968 aH ay 9320674 10 me)&&(((a4 bI 10737457344 35433619968 aJ az 149601 8 mf&&a4 aK fC fD aB ax 2405 9 [ka,(41600,4)])&&a4 bo dn dp aw gU 2509897078882 11 mg)&&a4 co cf gm aw ax 2208 10 mh))&&(((a4 eE bn gV ce 32 32 11 kD&&a4 gp 10745860099 39732518956 aM ax 2464 10 [(gB,10),kb])&&a4 dq gW gX bl 32 32 11 [(gp,11)])&&a4 dq gW gX bl 32 32 11 kL))&&(((a4 dq gW gX bl 32 32 11 [(bP,11)]&&a4 bo dn dp aw 32 32 10 [jY])&&a4 bH ei fj aB ay 9054368 8 mi)&&a4 eF gY gZ bl ay 9058592 11 mj))=true:=by decide +kernel
lemma nG:((((((a4 eF gY gZ bl aC 647112929 11 mk&&a4 eF gY gZ bl 32 33 11 kz)&&a4 220533 89153 131380 aJ 32 33 7 [(153957,6)])&&a4 56908537205 89153 56908448052 aB ax 2144 8 ml)&&(((a4 65498505085 8590056513 56908448572 aw aC 647632994 10 mm&&a4 cl 10737538243 22548587292 aw gU 2513135085730 11 mo)&&a4 hB 2432783555 22649250068 aw ay 9058528 9 mq)&&a4 33806219231 11022750915 22783468316 aI aE 42438375648 11 mr))&&(((a4 16361779215 10754248707 5607530508 aM az 141472 9 ms&&a4 fw hE hG ce aE 38143666336 11 mt)&&a4 gf 2155961539 56914485556 bl 32 32 11 kL)&&a4 59993193920 2978045120 57015148800 aI 32 32 11 kJ))&&(((a4 11451115 8427715 3023400 aH 32 32 9 kM&&a4 721599211 553687235 167911976 aB 32 32 9 [(704817834,9)])&&a4 732871403 562075843 170795560 aA ax ax 10 mu)&&a4 990101243 822189251 167911992 aM 32 32 10 [(721599211,10)]))=true:=by decide +kernel
lemma nH:((((((a4 49404373934 10745858178 38658515756 aM az 137440 10 mv&&a4 63366475835 10745909251 52620566584 aM ay 10098786 10 mw)&&a4 aR df dg aw 32 32 10 [(bQ,10)])&&a4 38168312035 2701138115 35467173920 dd 32 32 8 [(38168309795,8)])&&(((a4 65498505024 8590056512 56908448512 fO 32 32 8 [(48318569280,8)]&&a4 715827882 545294466 170533416 dd 32 31 8 kM)&&a4 fW 805375106 33693744 aJ 0 0 7 [])&&a4 922975680 822172864 100802816 0x3ffffffffffff 32 32 8 [(f8,8)]))&&(((a4 63351013056 10737523904 52613489152 dd 32 32 8 [(bI,8)]&&a4 374957440 268518528 106438912 aJ 0 0 6 [])&&a4 hH 2147484867 22554607892 cU 0 0 6 [])&&a4 59070221815 2155875523 56914346292 aM ay fV 9 mx))&&(((a4 460064475 285213891 174850584 aB 0 0 6 []&&a4 1005326075 830475459 174850616 aA aC 580004002 9 my)&&a4 60144455224 8598424576 51546030648 dd 32 32 8 [kl])&&a4 co cf gm aw ax 2144 10 mz))=true:=by decide +kernel
lemma nI:((((((a4 14114165 8477761 5636404 aH ay 8788130 9 mA&&a4 co cf gm aw az 145568 10 mB)&&a4 bs c9 da aI ay 9844897 11 mC)&&a4 bi eG eH aM az 137443 10 [(eM,7),kk,kq])&&(((a4 bW gt gu gv ax 2144 11 [(bi,11),(be,10)]&&a4 bi eG eH aM az 141539 10 mD)&&a4 bW gt gu gv az 149792 11 mE)&&a4 bW gt gu gv aE 37086701857 11 mF))&&(((a4 bi eG eH aM aC 646326435 10 mG&&a4 bi eG eH aM aC 646326435 10 mH)&&a4 bi eG eH aM aC 646322338 10 mI)&&a4 bi eG eH aM aE 39267473570 10 mJ))&&(((a4 bW gt gu gv aC 579479712 11 mK&&a4 374957462 268518530 106438932 dd 32 32 8 [(eS,8)])&&a4 cq fy fz aw 32 32 10 kC)&&a4 51266715695 ek 39967260716 0x7ffffffffffffffffffffff az 141474 9 mL))=true:=by decide +kernel
lemma nJ:((((((a4 fw hE hG ce gU 2509914122400 11 mM&&a4 fw hE hG ce 32 33 11 kz)&&a4 bs c9 da aI aC 579479776 11 mN)&&a4 bs c9 da aI ax 2145 11 [(bH,10),jT])&&(((a4 bs c9 da aI ay 9582881 11 mO&&a4 bs c9 da aI 32 32 11 [kx])&&a4 bo dn dp aw ax ax 10 [jY,jN])&&a4 bo dn dp aw ax ax 10 [jY,jT]))&&(((a4 bo dn dp aw ay 8788128 10 mP&&a4 bo dn dp aw ax ax 10 [jT,jN])&&a4 bo dn dp aw 32 32 10 kz)&&a4 cq fy fz aw ax ax 10 [jN,jS]))&&(((a4 cq fy fz aw aC 646322336 10 mQ&&a4 cq fy fz aw aC 646326432 10 mR)&&a4 cq fy fz aw 32 32 10 kz)&&a4 aR df dg aw aC 646326368 10 mS))=true:=by decide +kernel
lemma nK:(((((a4 aR df dg aw ay 10098912 10 mT&&a4 aR df dg aw aC 646322272 10 mU)&&a4 aR df dg aw ay 10098848 10 mV)&&((a4 aR df dg aw 32 32 10 kB&&a4 b3 cr cs ct 0x820820820820820820820820820 0x9689a79e8aa6aa49638e38a28a2 14 mW)&&a4 b3 cr cs ct 0x20820820820820820820820820 0x25aaa9e99a39639648e38e28a2 14 mX))&&((a4 b3 cr cs ct 0x820820820820820820820 0x9e79258e39238e38a28a2 14 mY&&a4 b3 cr cs ct hV 0x289a49669a48e38a28a2 14 mZ)&&a4 b3 cr cs ct 0x20820820820820820820820820820820820820820820820820820820820820 0x259e79e79aa92aaa59259259659659649238e38e38e38e38e28a28a28a28a2 14 m2))&&((a4 b3 cr cs ct 9150170671482912 0x2596a9e5967922 14 m6&&a4 b3 cr cs ct 0x820820820820820820820820 0x9669669669659a58e38a28a2 14 m9)&&a4 b3 cr cs ct 0x820820820820820820820820820820820820820820820820820820820820820 0xa259659a8a289a6a259a5a28a269659658e38e38e38e38a28a28a28a28a28a2 14 nd))=true:=by decide +kernel
lemma nL:X.all (fun x=>(land x b3==x)&&(x != 0)&&(x != b3))=true:=by decide +kernel
lemma nM:X.Nodup:=by decide +kernel
lemma nN:V bj jK 6:=e7 (G (G nt)) a5 (by decide +kernel)
lemma nO:V eI jK 6:=U (q6 (q6 (G (G ng)))) nN
lemma nP:V d4 jE 3:=e7 (I (G nt)) a5 (by decide +kernel)
lemma nQ:V cT jF 3:=U (q0 (q6 (G (G ng)))) nP
lemma nR:V cT jK 3:=a3 (q0 (G (G ng))) nQ
lemma nS:V fA jK 9:=e7 (F (G nt)) (E nO (E nR a5)) (by decide +kernel)
lemma nT:V bY (B 4030) 9:=U (q6 (q6 (I (G ng)))) nS
lemma nU:V bL (B 3966) 9:=U (q0 (q6 (I (G ng)))) nS
lemma nV:V 10117158 jL 7:=e7 (H (G nt)) a5 (by decide +kernel)
lemma nW:V 13312050 jI 7:=U (q0 (I (G ng))) nV
lemma nX:V 53700403200 jI 7:=U (q6 (q6 (F (G ng)))) nV
lemma nY:V eJ jw 6:=e7 (G (I nt)) a5 (by decide +kernel)
lemma nZ:V eK jx 6:=U (q0 (q6 (F (G ng)))) nY
lemma n0:V eK jI 6:=a3 (q0 (F (G ng))) nZ
lemma n1:V bZ jI 10:=e7 (I (I nt)) (E nW (E nX (E n0 a5))) (by decide +kernel)
lemma n2:V be (B 3838) 10:=U (q6 (q6 (H (G ng)))) n1
lemma n3:V bv (B 3582) 10:=U (q0 (q6 (H (G ng)))) n1
lemma n4:V 8650785 jD 3:=U (q0 (H (G ng))) nP
lemma n5:V 8650785 jL 3:=a3 (q6 (q6 (G (I ng)))) n4
lemma n6:V fB jL 10:=e7 (F (I nt)) (E nV (E n5 a5)) (by decide +kernel)
lemma n7:V 869216307 (B 3070) 10:=U (q0 (q6 (G (I ng)))) n6
lemma n8:V eI jE 6:=e7 (H (I nt)) a5 (by decide +kernel)
lemma n9:V ea jA 6:=U (q0 (G (I ng))) n8
lemma oa:V eL jA 6:=U (q6 (q6 (I (I ng)))) n8
lemma ob:V aK jA 9:=e7 (G (F nt)) (E n9 (E oa a5)) (by decide +kernel)
lemma oc:a8 cV 5:=q1 (I (F nt)) a5 (by decide +kernel)
lemma od:a8 eM 5:=b4 (U (q0 (q6 (I (I ng)))) (a1 oc))
lemma oe:a8 bj 5:=q1 (F (F nt)) a5 (by decide +kernel)
lemma og:a8 fE 5:=b4 (U (q0 (I (I ng))) (a1 oe))
lemma oh:a8 eJ 5:=b4 (U (q6 (q6 (F (I ng)))) (a1 oc))
lemma oi:a8 cW 5:=b4 (U (q0 (q6 (F (I ng)))) (a1 oe))
lemma oj:a8 cX 7:=q1 (H (F nt)) (E od (E og (E oh (E oi a5)))) (by decide +kernel)
lemma ol:a8 eb 7:=b4 (U (q0 (F (I ng))) (a1 oj))
lemma on:V bM jA 3:=U (q6 (q6 (H (I ng)))) nP
lemma oo:V ec jA 3:=U (q0 (q6 (H (I ng)))) nP
lemma oq:V 50466061295 jA 10:=e7 (G (H nt)) (E ob (E (Y 4093 ol) (E on (E oo a5)))) (by decide +kernel)
lemma os:V cY jA 11:=e7 (I (H nt)) (E oq a5) (by decide +kernel)
lemma ot:V aF jA 9:=e7 (F (H nt)) (E n9 (E oa a5)) (by decide +kernel)
lemma ou:a8 bf 7:=b4 (U (q0 (H (I ng))) (a1 oj))
lemma ov:V bN jE 3:=U (q6 (q6 (G (F ng)))) nP
lemma ow:V 41600 jE 3:=U (q0 (q6 (G (F ng)))) nP
lemma ox:V aF jE 9:=e7 (H (H nt)) (E (Y 4091 ou) (E ov (E ow a5))) (by decide +kernel)
lemma oy:a8 b9 7:=b4 (U (q0 (G (F ng))) (a1 oj))
lemma oz:V aF jx 9:=e7 (G (G nv)) (E (Y 4087 ou) (E (Y 4087 oy) a5)) (by decide +kernel)
lemma oA:V aF jG 9:=U (q6 (q6 (I (F ng)))) ox
lemma oB:V bN jB 3:=U (q0 (q6 (I (F ng)))) nP
lemma oC:V aF jB 9:=e7 (I (G nv)) (E (Y 4031 ou) (E oB a5)) (by decide +kernel)
lemma oD:V aF jC 9:=U (q0 (I (F ng))) oC
lemma oE:a8 11811205131 5:=q1 (F (G nv)) a5 (by decide +kernel)
lemma oF:a8 ed 5:=b4 (U (q6 (q6 (F (F ng)))) (a1 oE))
lemma oG:V aF jz 9:=e7 (H (G nv)) (E (Y 3583 ou) (E (Y 3583 oy) (E (Y 3583 oF) a5))) (by decide +kernel)
lemma oH:V aF jy 9:=e7 (G (G nv)) (E (Y 2047 ou) (E (Y 2047 oy) a5)) (by decide +kernel)
lemma oJ:Z aF X 9 [aE,aW,aL,aV,aO,aN,aU,aX]:=c0 (H (G nv)) (E ou (E oy (E oF a5))) (by decide +kernel)
lemma oK:Z aF X 9 [aW,aL,aV,aO,aN,aU,aX]:=c8 aE (q0 (G (H ng))) (Y7 [aW,aL,aV,aO,aN,aU,aX] oH) oJ
lemma oL:Z aF X 9 [aL,aV,aO,aN,aU,aX]:=c8 aW (q0 (q6 (G (H ng)))) (Y7 [aL,aV,aO,aN,aU,aX] oG) oK
lemma oM:Z aF X 9 [aV,aO,aN,aU,aX]:=c8 aL (q6 (q6 (G (H ng)))) (Y7 [aV,aO,aN,aU,aX] oD) oL
lemma oN:Z aF X 9 [aO,aN,aU,aX]:=c8 aV (q0 (H (F ng))) (Y7 [aO,aN,aU,aX] oC) oM
lemma oO:Z aF X 9 [aN,aU,aX]:=c8 aO (q0 (q6 (H (F ng)))) (Y7 [aN,aU,aX] oA) oN
lemma oP:Z aF X 9 [aU,aX]:=c8 aN (q6 (q6 (H (F ng)))) (Y7 [aU,aX] oz) oO
lemma oQ:Z aF X 9 [aX]:=c8 aU (q0 (F (F ng))) (Y7 [aX] ox) oP
lemma oR:Z aF X 9 []:=c8 aX (q0 (q6 (F (F ng)))) (Y7 [] ot) oQ
lemma oI:a8 aF 9:=b4 (k6 oR)
lemma oS:a8 aD 9:=b4 (U (q6 (q6 (I (H ng)))) (a1 oI))
lemma oT:a8 bw 5:=b4 (U (q0 (q6 (I (H ng)))) (a1 oc))
lemma oU:a8 bp 5:=b4 (U (q0 (I (H ng))) (a1 oc))
lemma oV:a8 ee 5:=b4 (U (q6 (q6 (F (H ng)))) (a1 oe))
lemma oW:a8 be 8:=q1 (G (I nv)) (E oT (E oU (E oV a5))) (by decide +kernel)
lemma oX:a8 bq 8:=b4 (U (q0 (q6 (F (H ng)))) (a1 oW))
lemma oY:V ca jD 3:=U (q0 (F (H ng))) nP
lemma oZ:V cb jD 10:=e7 (I (I nv)) (E (Y 4094 oS) (E (Y 4094 oX) (E oY a5))) (by decide +kernel)
lemma o0:V eP jE 6:=U (q6 (q6 (H (H ng)))) n8
lemma o2:V bx jE 6:=U (q0 (q6 (H (H ng)))) n8
lemma o3:V c5 jE 3:=U (q0 (H (H ng))) nP
lemma o7:V cb jE 10:=e7 (F (I nv)) (E (Y 4091 oS) (E o0 (E o2 (E o3 a5)))) (by decide +kernel)
lemma pa:a8 ef 5:=b4 (U (q6 (q6 (G (G nh)))) (a1 oc))
lemma pb:a8 c6 8:=q1 (H (I nv)) (E oe (E pa a5)) (by decide +kernel)
lemma pc:a8 bk 8:=b4 (U (q0 (q6 (G (G nh)))) (a1 pb))
lemma pd:V eQ jF 7:=e7 (G (F nv)) a5 (by decide +kernel)
lemma pe:V bL jw 7:=U (q0 (G (G nh))) pd
lemma pf:V fF jw 8:=e7 (I (F nv)) (E pe a5) (by decide +kernel)
lemma pg:V c5 jw 3:=U (q6 (q6 (I (G nh)))) nP
lemma ph:V cb jw 10:=e7 (F (F nv)) (E (Y 4079 oS) (E (Y 4079 pc) (E (Y 4079 oX) (E pf (E pg a5))))) (by decide +kernel)
lemma pk:V eR jG 6:=U (q0 (q6 (I (G nh)))) nY
lemma pl:V 920346624 jE 7:=e7 (H (F nv)) a5 (by decide +kernel)
lemma pm:V eg jG 7:=U (q0 (I (G nh))) pl
lemma pn:V eh jG 3:=U (q6 (q6 (F (G nh)))) nP
lemma po:V cb jG 10:=e7 (G (H nv)) (E (Y 4063 oS) (E pk (E (Y 4063 oX) (E pm (E pn a5))))) (by decide +kernel)
lemma pt:Z cb X 10 [aO,aP,aU,63]:=c0 (I (H nv)) (E oS (E pc (E oX a5))) (by decide +kernel)
lemma pu:Z cb X 10 [aP,aU,63]:=c8 aO (q0 (q6 (H (F ng)))) (Y7 [aP,aU,63] po) pt
lemma pv:Z cb X 10 [aU,63]:=c8 aP (q0 (F (G nh))) (Y7 [aU,63] ph) pu
lemma pw:Z cb X 10 [63]:=c8 aU (q0 (F (F ng))) (Y7 [63] o7) pv
lemma px:Z cb X 10 []:=c8 63 (q0 (q6 (F (G nh)))) (Y7 [] oZ) pw
lemma pp:a8 cb 10:=b4 (k6 px)
lemma py:V cV jv 6:=U (q6 (q6 (H (G nh)))) nY
lemma pA:V cc jv 7:=U (q0 (q6 (H (G nh)))) pd
lemma pB:a8 br 7:=b4 (U (q0 (H (G nh))) (a1 oj))
lemma pC:a8 bO 5:=b4 (U (q6 (q6 (G (I nh)))) (a1 oc))
lemma pD:a8 eS 6:=q1 (F (H nv)) a5 (by decide +kernel)
lemma pE:a8 fG 6:=b4 (U (q0 (q6 (G (I nh)))) (a1 pD))
lemma pF:a8 fH 6:=b4 (U (q0 (G (I nh))) (a1 pD))
lemma pG:a8 216372 4:=q1 (H (H nv)) a5 (by decide +kernel)
lemma pH:a8 fI 4:=b4 (U (q6 (q6 (I (I nh)))) (a1 pG))
lemma pI:a8 gA 9:=q1 (G (G nx)) (E pB (E pC (E pE (E pF (E pH a5))))) (by decide +kernel)
lemma pJ:a8 fJ 9:=b4 (U (q0 (q6 (I (I nh)))) (a1 pI))
lemma pK:V ec jv 3:=U (q0 (I (I nh))) nP
lemma pL:V cY jv 11:=e7 (I (G nx)) (E (Y 3839 pp) (E py (E pA (E (Y 3839 pJ) (E pK a5))))) (by decide +kernel)
lemma pN:Z cY X 11 [aY,aX]:=c0 (F (G nx)) (E oS a5) (by decide +kernel)
lemma pO:Z cY X 11 [aX]:=c8 aY (q6 (q6 (F (I nh)))) (Y7 [aX] pL) pN
lemma pP:Z cY X 11 []:=c8 aX (q0 (q6 (F (F ng)))) (Y7 [] os) pO
lemma pM:a8 cY 11:=b4 (k6 pP)
lemma pQ:V fK jA 7:=e7 (H (G nx)) a5 (by decide +kernel)
lemma pR:V eT jD 7:=U (q0 (q6 (F (I nh)))) pQ
lemma pS:V d4 jD 3:=U (q0 (F (I nh))) nP
lemma pT:V bz jD 3:=U (q6 (q6 (H (I nh)))) nP
lemma pU:V gB jD 9:=e7 (G (I nx)) (E pR (E pS (E pT a5))) (by decide +kernel)
lemma pV:V bP jD 10:=e7 (I (I nx)) (E pU a5) (by decide +kernel)
lemma pW:V bz jB 3:=U (q0 (q6 (H (I nh)))) nP
lemma pX:V aK jB 9:=e7 (F (I nx)) (E oB (E pW a5)) (by decide +kernel)
lemma pY:V bP jB 10:=e7 (H (I nx)) (E pX (E oC a5)) (by decide +kernel)
lemma pZ:V bP jC 10:=U (q0 (H (I nh))) pY
lemma p8:a8 174762 5:=b4 (U (q6 (q6 (G (F nh)))) (a1 oc))
lemma p9:a8 ej 5:=b4 (U (q0 (q6 (G (F nh)))) (a1 oc))
lemma qA:a8 11814088715 6:=q1 (G (F nx)) a5 (by decide +kernel)
lemma qB:a8 46171074603 6:=b4 (U (q0 (G (F nh))) (a1 qA))
lemma qC:a8 aK 8:=q1 (I (F nx)) (E p8 (E p9 (E oF (E qB a5)))) (by decide +kernel)
lemma qD:V d4 jz 3:=U (q6 (q6 (I (F nh)))) nP
lemma qE:V bz jz 3:=U (q0 (q6 (I (F nh)))) nP
lemma qF:V bP jz 10:=e7 (F (F nx)) (E oG (E (Y 3583 qC) (E qD (E qE a5)))) (by decide +kernel)
lemma qG:V aZ jy 3:=U (q0 (I (F nh))) nP
lemma qH:a8 eW 5:=b4 (U (q6 (q6 (F (F nh)))) (a1 oc))
lemma qI:V bP jy 10:=e7 (H (F nx)) (E oH (E (Y 2047 qC) (E qG (E (Y 2047 p9) (E (Y 2047 qH) a5))))) (by decide +kernel)
lemma qK:Z bP X 10 [aE,aW,aL,aV,63]:=c0 (G (H nx)) (E oI a5) (by decide +kernel)
lemma qL:Z bP X 10 [aW,aL,aV,63]:=c8 aE (q0 (G (H ng))) (Y7 [aW,aL,aV,63] qI) qK
lemma qM:Z bP X 10 [aL,aV,63]:=c8 aW (q0 (q6 (G (H ng)))) (Y7 [aL,aV,63] qF) qL
lemma qN:Z bP X 10 [aV,63]:=c8 aL (q6 (q6 (G (H ng)))) (Y7 [aV,63] pZ) qM
lemma qO:Z bP X 10 [63]:=c8 aV (q0 (H (F ng))) (Y7 [63] pY) qN
lemma qP:Z bP X 10 []:=c8 63 (q0 (q6 (F (G nh)))) (Y7 [] pV) qO
lemma qJ:a8 bP 10:=b4 (k6 qP)
lemma qQ:a8 fL 10:=b4 (U (q0 (q6 (F (F nh)))) (a1 pp))
lemma qR:a8 fM 11:=q1 (I (H nx)) (E qJ (E qQ a5)) (by decide +kernel)
lemma qS:V eX jD 6:=U (q0 (F (F nh))) n8
lemma qT:a8 eY 7:=b4 (U (q6 (q6 (H (F nh)))) (a1 oj))
lemma qU:V aZ jD 3:=U (q0 (q6 (H (F nh)))) nP
lemma qV:V aQ jD 9:=e7 (F (H nx)) (E qS (E (Y 4094 qT) (E pT (E qU a5)))) (by decide +kernel)
lemma qW:V bp jD 6:=U (q0 (H (F nh))) nY
lemma qX:V bs jD 11:=e7 (H (H nx)) (E qV (E qW (E (Y 4094 pB) (E (Y 4094 pC) a5)))) (by decide +kernel)
lemma qY:V ef jv 6:=U (q6 (q6 (G (H nh)))) nY
lemma qZ:V ca jv 3:=U (q0 (q6 (G (H nh)))) nP
lemma q5:V c6 jv 9:=e7 (G (G ny)) (E py (E qY (E qZ a5))) (by decide +kernel)
lemma ra:V e0 jx 6:=U (q0 (G (H nh))) nY
lemma rb:V db jx 6:=U (q6 (q6 (I (H nh)))) nY
lemma rc:V aQ jx 9:=e7 (I (G ny)) (E ra (E rb a5)) (by decide +kernel)
lemma rd:V cd jv 9:=U (q0 (q6 (I (H nh)))) rc
lemma re:V bA jv 11:=e7 (F (G ny)) (E q5 (E rd a5)) (by decide +kernel)
lemma rg:Z bA X 11 [aY]:=c0 (H (G ny)) (E qQ a5) (by decide +kernel)
lemma rh:Z bA X 11 []:=c8 aY (q6 (q6 (F (I nh)))) (Y7 [] re) rg
lemma rf:a8 bA 11:=b4 (k6 rh)
lemma ri:V bj jC 6:=U (q0 (I (H nh))) n8
lemma rj:V aZ jC 3:=U (q6 (q6 (F (H nh)))) nP
lemma rk:V c6 jC 9:=e7 (G (I ny)) (E ri (E rj a5)) (by decide +kernel)
lemma rl:V bk jw 9:=U (q0 (q6 (F (H nh)))) rk
lemma rm:V el jw 10:=e7 (I (I ny)) (E rl a5) (by decide +kernel)
lemma rn:V dc jD 10:=U (q0 (F (H nh))) rm
lemma ro:V 9318435 jy 6:=U (q6 (q6 (H (H nh)))) nY
lemma rp:V e0 jy 6:=U (q0 (q6 (H (H nh)))) nY
lemma rq:V em jy 3:=U (q0 (H (H nh))) nP
lemma rr:V eT jy 8:=e7 (F (I ny)) (E ro (E rp (E rq a5))) (by decide +kernel)
lemma rt:V e1 jE 7:=e7 (H (I ny)) a5 (by decide +kernel)
lemma ru:V 9320675 jy 7:=U (q6 (q6 (G (G ni)))) rt
lemma rv:V fN jy 7:=U (q0 (q6 (G (G ni)))) rt
lemma rx:V 45067 jE 4:=e7 (G (F ny)) a5 (by decide +kernel)
lemma ry:V 8788032 jy 4:=U (q0 (G (G ni))) rx
lemma rz:V 36516137088 jy 4:=U (q6 (q6 (I (G ni)))) rx
lemma rA:V 37590284515 jy 9:=e7 (I (F ny)) (E rr (E ru (E rv (E ry (E rz a5))))) (by decide +kernel)
lemma rB:V 852176050 jC 9:=U (q0 (q6 (I (G ni)))) rA
lemma rC:V 869219571 jC 10:=e7 (F (F ny)) (E rB a5) (by decide +kernel)
lemma rD:V fP jD 10:=U (q0 (I (G ni))) rC
lemma rE:V eM jD 6:=U (q6 (q6 (F (G ni)))) nY
lemma rF:V 73746 jD 3:=U (q0 (q6 (F (G ni)))) nP
lemma rG:V aG jD 9:=e7 (H (F ny)) (E rE (E (Y 4094 pB) (E pT (E rF a5)))) (by decide +kernel)
lemma rH:V 29444126427 jD 10:=e7 (G (H ny)) (E rG a5) (by decide +kernel)
lemma rI:V 28353496730 jw 7:=e7 (I (H ny)) a5 (by decide +kernel)
lemma rJ:V 369190294 jD 7:=U (q0 (F (G ni))) rI
lemma rK:V 374957462 jD 8:=e7 (F (H ny)) (E rJ a5) (by decide +kernel)
lemma rL:V 443131546 jD 8:=U (q6 (q6 (H (G ni)))) rK
lemma rM:a8 cg 7:=b4 (U (q0 (q6 (H (G ni)))) (a1 oj))
lemma rN:a8 eK 5:=b4 (U (q0 (H (G ni))) (a1 oc))
lemma rO:a8 61218463353 9:=q1 (H (H ny)) (E ou (E rM (E rN (E pC a5)))) (by decide +kernel)
lemma rP:a8 e3 9:=b4 (U (q6 (q6 (G (I ni)))) (a1 rO))
lemma rQ:a8 886259764 6:=b4 (U (q0 (q6 (G (I ni)))) (a1 pD))
lemma rR:a8 de 5:=b4 (U (q0 (G (I ni))) (a1 oc))
lemma rS:V fa jy 6:=U (q6 (q6 (I (I ni)))) nY
lemma rT:V 10383399 jy 8:=e7 (G (G nz)) (E ro (E rS (E qG a5))) (by decide +kernel)
lemma rU:V 852172850 jD 8:=U (q0 (q6 (I (I ni)))) rT
lemma rV:V cc (B 4029) 9:=U (q0 (I (I ni))) nS
lemma rW:V 11995755200 (B 3965) 9:=U (q6 (q6 (F (I ni)))) nS
lemma rX:V en jF 3:=U (q0 (q6 (F (I ni)))) nP
lemma rY:V en jH 3:=a3 (q0 (F (I ni))) rX
lemma rZ:V 23991510400 jH 8:=e7 (I (G nz)) (E rY a5) (by decide +kernel)
lemma r0:V 241338 jJ 8:=U (q6 (q6 (H (I ni)))) rZ
lemma sc:V fb jz 8:=U (q0 (q6 (H (I ni)))) rr
lemma sd:V fb jJ 8:=a3 (q0 (H (I ni))) sc
lemma se:V 15445632 jJ 8:=U (q6 (q6 (G (F ni)))) rZ
lemma sf:V 374957440 jI 7:=e7 (F (G nz)) a5 (by decide +kernel)
lemma sg:V fR jJ 7:=U (q0 (q6 (G (F ni)))) sf
lemma sh:V fS jJ 10:=e7 (H (G nz)) (E r0 (E sd (E se (E sg a5)))) (by decide +kernel)
lemma si:V c6 (B 3837) 10:=U (q0 (G (F ni))) sh
lemma sj:V 46182346752 jy 8:=U (q6 (q6 (I (F ni)))) rT
lemma sk:V bQ jy 9:=U (q0 (q6 (I (F ni)))) rk
lemma sl:V 9853248 jy 6:=U (q0 (I (F ni))) n8
lemma sn:V fT jy 6:=U (q6 (q6 (F (F ni)))) nY
lemma so:V fU jy 6:=U (q0 (q6 (F (F ni)))) nY
lemma sp:V 10918464 jy 6:=U (q0 (F (F ni))) n8
lemma sq:V bg jy 9:=e7 (G (I nz)) (E sl (E sn (E so (E sp a5)))) (by decide +kernel)
lemma sr:V 46182170667 jy 8:=U (q6 (q6 (H (F ni)))) rT
lemma ss:V eX jy 6:=U (q0 (q6 (H (F ni)))) n8
lemma st:V eo jy 6:=U (q0 (H (F ni))) nY
lemma su:V aQ jy 9:=e7 (I (I nz)) (E sr (E ss (E st a5))) (by decide +kernel)
lemma sv:V cd jy 9:=U (q6 (q6 (G (H ni)))) su
lemma sw:V 45108169344 jy 6:=U (q0 (q6 (G (H ni)))) n8
lemma sx:V aR jy 11:=e7 (F (I nz)) (E sj (E sk (E sq (E sv (E sw (E sp a5)))))) (by decide +kernel)
lemma sy:V aR (B 2045) 11:=a3 (q0 (G (H ni))) sx
lemma sA:V bw jD 6:=U (q6 (q6 (I (H ni)))) nY
lemma sB:V be jD 9:=e7 (H (I nz)) (E sA (E qW (E oY a5))) (by decide +kernel)
lemma sC:V be jC 9:=U (q0 (q6 (I (H ni)))) sB
lemma sD:V dh jC 7:=U (q0 (I (H ni))) rt
lemma sE:V bM jC 3:=U (q6 (q6 (F (H ni)))) nP
lemma sF:V bB jC 10:=e7 (G (F nz)) (E sC (E ri (E sD (E sE a5)))) (by decide +kernel)
lemma sG:V di jD 10:=U (q0 (q6 (F (H ni)))) sF
lemma sH:V bC jD 11:=e7 (I (F nz)) (E sG a5) (by decide +kernel)
lemma sI:V 26843649625 jE 7:=e7 (F (F nz)) a5 (by decide +kernel)
lemma sJ:V fW jA 7:=U (q0 (F (H ni))) sI
lemma sK:V fe jA 8:=e7 (H (F nz)) (E on a5) (by decide +kernel)
lemma sL:V dh jA 7:=U (q6 (q6 (H (H ni)))) sI
lemma sM:V ff jA 6:=e7 (G (H nz)) a5 (by decide +kernel)
lemma sN:V 920128950 jA 8:=e7 (I (H nz)) (E sL (E sM (E (Y 4093 pH) a5))) (by decide +kernel)
lemma sO:V 216320 jA 4:=U (q0 (q6 (H (H ni)))) rx
lemma sP:V bB jA 10:=e7 (F (H nz)) (E pQ (E sJ (E sK (E sN (E sO a5))))) (by decide +kernel)
lemma sQ:V es jA 7:=U (q0 (H (H ni))) sI
lemma sR:V 637692326 jA 7:=U (q6 (q6 (G (G nj)))) pQ
lemma sS:V 654473703 jA 8:=e7 (H (H nz)) (E sR a5) (by decide +kernel)
lemma sT:V 29120 jA 4:=U (q0 (q6 (G (G nj)))) rx
lemma sU:V bC jA 11:=e7 (G (G nA)) (E sP (E sQ (E sL (E sS (E sT a5))))) (by decide +kernel)
lemma sV:V fg jE 6:=U (q0 (G (G nj))) nY
lemma sW:V ee jE 6:=U (q6 (q6 (I (G nj)))) n8
lemma sX:V bj jE 6:=U (q0 (q6 (I (G nj)))) n8
lemma sY:V cV jE 6:=U (q0 (I (G nj))) nY
lemma sZ:V 73746 jE 3:=U (q6 (q6 (F (G nj)))) nP
lemma s2:V bB jE 10:=e7 (I (G nA)) (E sV (E sW (E sX (E sY (E sZ a5))))) (by decide +kernel)
lemma s3:a8 bh 8:=b4 (U (q0 (q6 (F (G nj)))) (a1 pb))
lemma s4:V em jE 3:=U (q0 (F (G nj))) nP
lemma s5:V 77843 jE 4:=U (q6 (q6 (H (G nj)))) rx
lemma s6:V bC jE 11:=e7 (F (G nA)) (E s2 (E sV (E (Y 4091 s3) (E s4 (E s5 a5))))) (by decide +kernel)
lemma s7:V fg jv 6:=U (q0 (q6 (H (G nj)))) nY
lemma s8:V c5 jv 3:=U (q0 (H (G nj))) nP
lemma s9:V bB jv 10:=e7 (H (G nA)) (E q5 (E s7 (E (Y 3839 oW) (E s8 a5)))) (by decide +kernel)
lemma ta:V di jx 10:=U (q6 (q6 (G (I nj)))) s9
lemma tb:V bC jx 11:=e7 (I (F nz)) (E ta a5) (by decide +kernel)
lemma tc:V bC jB 11:=U (q0 (q6 (G (I nj)))) sU
lemma td:V bC jC 11:=U (q0 (G (I nj))) sH
lemma te:V bC jv 11:=U (q6 (q6 (I (I nj)))) tb
lemma tf:V bC jy 11:=U (q0 (q6 (I (I nj)))) s6
def ti:List J:=[⟨55,0x3fff00000000003ff,0x303038606181c06030701c0001100882090077,0x3fff0000000000388,0x303038606181c06030701ffff1100882090388,0x303038606181c06030701c0001100882090000,0,0,0,4161⟩,⟨3520,0x3ffffffffc00000000003ffc00,0x40404080800200000000001010000004121400,0x3ffffffffc00000000002de800,0x4040408080023ffffffffc10100000042de800,0x40404080800200000000001010000004000000,4161,0,4161,0⟩,⟨225280,0x1fffffc00000000000000007ffc00000,0x8181810000000080c080602062001318e02080,0x1fffffc00000000000000004e7000000,0x8181811fffffc080c0806020620014e7202080,0x8181810000000080c080602062001000202080,bD,0,bD,65⟩,⟨14417920,0x7e000000000000000000001f800000000,0xf0e0e00070e1c0f07070381c38023e421044908,0x7e0000000000000000000001800000000,0xf0e0e07e70e1c0f07070381c380221c21044908,0xf0e0e00070e1c0f07070381c380220421044908,64,0,64,4097⟩,⟨922746880,0xffffff80000000000000000000ffe0000000000,0x61810603018080c020c0ccc0040008200,0xffffff800000000000000000003320000000000,0xffffffe1810603018080c020c03320040008200,0x61810603018080c020c00000040008200,0,0,0,4161⟩,⟨17043521,0xff800007fc000000ffc0ff00e0001c00c0f,0x102000001020001010100004000022001000808,0xff800007fc000000ffc0ff00c0000c00407,0x1020ff801027fc101010ffc4ff00c2000c00407,0x102000001020001010100004000002000000000,4160,0,4160,1⟩,⟨34087042,0xff003f00000000000f3f0,0x28482830a1424128a4004a004a444410840e380,0xff003f000000000001070,0x28482830a1424128a4ff4a3f4a4444108401070,0x28482830a1424128a4004a004a4444108400000,0,0,0,4161⟩,⟨68174084,0x1f800000000000000000007e000000,0x458544cb4a04a64341a19069918888066121411,0x1f8000000000000000000018000000,0x458544cb4bfca64341a19069918888018121411,0x458544cb4a04a64341a19069918888000121411,bD,0,bD,65⟩,⟨272696336,0xff0001fe000001ff000000000f00780070000,0x820081040089088400422090200310480050022,0xff0001fe000001ff000000000c00300020000,0x82ff8105fe890885ff422090200c10300020022,0x820081040089088400422090200010000000022,1,0,1,4160⟩,⟨aC,0xff00007e000003fe0000000000f01f800380000,0x121200041010000a0c0502043001a10a80044,0xff00007e000003fe0000000000c01e000100000,0xff12127e041013fe0a0c050204c01e210900044,0x121200041010000a0c0502040000210800044,64,0,64,4097⟩]
lemma tj:ti=i8 bC fc [kn,(bw,6),(bp,6)] X:=by rfl
abbrev tk:=l7 aI az 153954 11 [aE,aY,aL,aV,aN,aU,aX,63] bC ti
noncomputable abbrev tp:=u6 bC fc fd aI az
abbrev tm:=tk.flatMap (fun s=>k5 bC aI az 10 (true,s))
noncomputable abbrev tn:=v7 bC fc fd aI az 10
lemma tq:(tm.take 11).all (tn)=true:=by decide +kernel
lemma tr:((tm.drop 11).take 24).all (tn)=true:=by decide +kernel
lemma ts:((tm.drop 35).take 13).all (tn)=true:=by decide +kernel
lemma tu:((tm.drop 48).take 53).all (tn)=true:=by decide +kernel
lemma tv:((tm.drop 101).take 66).all (tn)=true:=by decide +kernel
lemma tw:((tm.drop 167).take 57).all (tn)=true:=by decide +kernel
lemma tx:((tm.drop 224).take 33).all (tn)=true:=by decide +kernel
lemma ty:((tm.drop 257).take 24).all (tn)=true:=by decide +kernel
lemma tz:((tm.drop 281).take 16).all (tn)=true:=by decide +kernel
lemma tA:((tm.drop 297).take 9).all (tn)=true:=by decide +kernel
lemma tB:((tm.drop 306).take 34).all (tn)=true:=by decide +kernel
lemma tC:(tm.drop 340).all (tn)=true:=by decide +kernel
lemma tD:tm.all (tn)=true:=t5 tq (i4 tr (i4 ts (i4 tu (i4 tv (i4 tw (i4 tx (i4 ty (i4 tz (i4 tA (i4 tB tC))))))))))
lemma tE:tk.all (tp 11)=true:=A6 bC fc fd aI az 8 tk (by decide +kernel) tD
lemma th:Z bC X 11 [aE,aY,aL,aV,aN,aU,aX,63]:=F6 tj (G (I nA)) (E s3 (E oT (E oU a5))) tE
lemma tF:Z bC X 11 [aY,aL,aV,aN,aU,aX,63]:=c8 aE (q0 (G (H ng))) (Y7 [aY,aL,aV,aN,aU,aX,63] tf) th
lemma tG:Z bC X 11 [aL,aV,aN,aU,aX,63]:=c8 aY (q6 (q6 (F (I nh)))) (Y7 [aL,aV,aN,aU,aX,63] te) tF
lemma tH:Z bC X 11 [aV,aN,aU,aX,63]:=c8 aL (q6 (q6 (G (H ng)))) (Y7 [aV,aN,aU,aX,63] td) tG
lemma tI:Z bC X 11 [aN,aU,aX,63]:=c8 aV (q0 (H (F ng))) (Y7 [aN,aU,aX,63] tc) tH
lemma tJ:Z bC X 11 [aU,aX,63]:=c8 aN (q6 (q6 (H (F ng)))) (Y7 [aU,aX,63] tb) tI
lemma tK:Z bC X 11 [aX,63]:=c8 aU (q0 (F (F ng))) (Y7 [aX,63] s6) tJ
lemma tL:Z bC X 11 [63]:=c8 aX (q0 (q6 (F (F ng)))) (Y7 [63] sU) tK
lemma tM:Z bC X 11 []:=c8 63 (q0 (q6 (F (G nh)))) (Y7 [] sH) tL
lemma tg:a8 bC 11:=b4 (k6 tM)
lemma tN:a8 et 11:=b4 (U (q0 (I (I nj))) (a1 tg))
lemma tO:V gC jw 7:=U (q6 (q6 (F (I nj)))) pQ
lemma tP:a8 bt 7:=b4 (U (q0 (q6 (F (I nj)))) (a1 oj))
lemma tQ:a8 bE 7:=b4 (U (q0 (F (I nj))) (a1 oj))
lemma tR:a8 bF 5:=b4 (U (q6 (q6 (H (I nj)))) (a1 oe))
lemma tS:a8 eR 5:=b4 (U (q0 (q6 (H (I nj)))) (a1 oc))
lemma tT:a8 gD 8:=q1 (I (I nA)) (E oT (E tR (E tS a5))) (by decide +kernel)
lemma tU:a8 bG 8:=b4 (U (q0 (H (I nj))) (a1 tT))
lemma tV:V bR jw 10:=e7 (F (I nA)) (E tO (E (Y 4079 tP) (E (Y 4079 tQ) (E (Y 4079 tU) a5)))) (by decide +kernel)
lemma tW:V fe jw 8:=e7 (H (I nA)) (E pg a5) (by decide +kernel)
lemma tX:V 664697280 jw 8:=U (q6 (q6 (G (F nj)))) tW
lemma tY:a8 aS 7:=b4 (U (q0 (q6 (G (F nj)))) (a1 oj))
lemma tZ:a8 aQ 8:=q1 (G (F nA)) (E tY (E qT a5)) (by decide +kernel)
lemma t1:a8 gE 8:=b4 (U (q0 (G (F nj))) (a1 tZ))
lemma t4:a8 bx 5:=b4 (U (q6 (q6 (I (F nj)))) (a1 oe))
lemma uf:a8 fZ 8:=q1 (I (F nA)) (E oj (E oT (E t4 a5))) (by decide +kernel)
lemma ug:a8 dj 8:=b4 (U (q0 (q6 (I (F nj)))) (a1 uf))
lemma uh:V 920125494 jw 6:=e7 (F (F nA)) a5 (by decide +kernel)
lemma ui:V 49085153280 jw 6:=U (q0 (I (F nj))) uh
lemma uj:a8 gF 6:=b4 (U (q6 (q6 (F (F nj)))) (a1 pD))
lemma uk:a8 gG 6:=b4 (U (q0 (q6 (F (F nj)))) (a1 pD))
lemma ul:V 51266718656 jw 9:=e7 (H (F nA)) (E (Y 4079 tU) (E ui (E (Y 4079 uj) (E (Y 4079 uk) a5)))) (by decide +kernel)
lemma um:V dk jw 11:=e7 (G (H nA)) (E tV (E tX (E (Y 4079 t1) (E (Y 4079 ug) (E ul a5))))) (by decide +kernel)
lemma uo:V ch jv 10:=U (q0 (F (F nj))) s9
lemma up:V dk jv 11:=e7 (I (H nA)) (E uo a5) (by decide +kernel)
lemma uq:V dl jB 6:=U (q6 (q6 (H (F nj)))) n8
lemma ur:V ew jB 6:=U (q0 (q6 (H (F nj)))) n8
lemma ut:V f5 jB 4:=U (q0 (H (F nj))) rx
lemma uu:V bR jB 10:=e7 (F (H nA)) (E oC (E uq (E (Y 4031 tQ) (E ur (E ut a5))))) (by decide +kernel)
lemma uv:V 3271557120 jC 3:=U (q6 (q6 (G (H nj)))) nP
lemma uw:V bR jC 10:=e7 (H (H nA)) (E oD (E (Y 3967 tP) (E uv a5))) (by decide +kernel)
lemma ux:V 44722028544 jz 6:=U (q0 (q6 (G (H nj)))) nY
lemma uy:V 671252480 jz 3:=U (q0 (G (H nj))) nP
lemma uz:V ex jz 3:=U (q6 (q6 (I (H nj)))) nP
lemma uA:V bR jz 10:=e7 (G (G nB)) (E oG (E ux (E (Y 3583 tP) (E uy (E uz a5))))) (by decide +kernel)
lemma uB:V 37077647360 jy 3:=U (q0 (q6 (I (H nj)))) nP
lemma uC:V f5 jy 4:=U (q0 (I (H nj))) rx
lemma uD:V bR jy 10:=e7 (I (G nB)) (E oH (E (Y 2047 tQ) (E (Y 2047 tP) (E (Y 2047 tU) (E uB (E uC a5)))))) (by decide +kernel)
lemma uF:Z bR X 10 [aE,aW,aL,aV,aP]:=c0 (F (G nB)) (E oI a5) (by decide +kernel)
lemma uG:Z bR X 10 [aW,aL,aV,aP]:=c8 aE (q0 (G (H ng))) (Y7 [aW,aL,aV,aP] uD) uF
lemma uH:Z bR X 10 [aL,aV,aP]:=c8 aW (q0 (q6 (G (H ng)))) (Y7 [aL,aV,aP] uA) uG
lemma uI:Z bR X 10 [aV,aP]:=c8 aL (q6 (q6 (G (H ng)))) (Y7 [aV,aP] uw) uH
lemma uJ:Z bR X 10 [aP]:=c8 aV (q0 (H (F ng))) (Y7 [aP] uu) uI
lemma uK:Z bR X 10 []:=c8 aP (q0 (F (G nh))) (Y7 [] tV) uJ
lemma uE:a8 bR 10:=b4 (k6 uK)
lemma uM:Z dk X 11 [aY,aP]:=c0 (H (G nB)) (E uE a5) (by decide +kernel)
lemma uN:Z dk X 11 [aP]:=c8 aY (q6 (q6 (F (I nh)))) (Y7 [aP] up) uM
lemma uO:Z dk X 11 []:=c8 aP (q0 (F (G nh))) (Y7 [] um) uN
lemma uL:a8 dk 11:=b4 (k6 uO)
lemma uQ:a8 ey 11:=b4 (U (q6 (q6 (F (H nj)))) (a1 uL))
lemma uR:V bh jB 9:=e7 (G (I nB)) a5 (by decide +kernel)
lemma uS:V f8 jB 7:=U (q0 (q6 (F (H nj)))) sI
lemma uT:V 8652897 jB 4:=U (q0 (F (H nj))) rx
lemma uU:V dc jB 10:=e7 (I (I nB)) (E uR (E uS (E uT a5))) (by decide +kernel)
lemma uV:V fh jA 10:=U (q6 (q6 (H (H nj)))) uU
lemma uW:V 162279 jB 7:=U (q0 (q6 (H (H nj)))) sI
lemma uX:V 13578291 jB 7:=U (q0 (H (H nj))) pQ
lemma uY:V 14114165 jB 8:=U (q6 (q6 (G (G nl)))) sK
lemma uZ:V fh jB 10:=e7 (F (I nB)) (E uW (E uX (E uY a5))) (by decide +kernel)
lemma u5:V el jA 10:=U (q0 (q6 (G (G nl)))) uZ
lemma u8:V ch jA 10:=U (q0 (G (G nl))) sP
lemma u9:V cW jF 6:=U (q6 (q6 (I (G nl)))) n8
lemma va:V 58888249344 jF 7:=U (q0 (q6 (I (G nl)))) pQ
lemma vb:V ga jF 3:=U (q0 (I (G nl))) nP
lemma vc:V 67612434432 jF 9:=e7 (H (I nB)) (E u9 (E va (E vb a5))) (by decide +kernel)
lemma vd:V gb jA 9:=U (q6 (q6 (F (G nl)))) vc
lemma ve:V 11995710155 jC 6:=e7 (G (F nB)) a5 (by decide +kernel)
lemma vf:V 24696157632 jA 6:=U (q0 (q6 (F (G nl)))) ve
lemma vg:V ci jA 8:=e7 (I (F nB)) (E vf a5) (by decide +kernel)
lemma vh:V bc jD 10:=e7 (F (F nB)) (E qV a5) (by decide +kernel)
lemma vi:V bc jx 10:=e7 (F (F nB)) (E rc a5) (by decide +kernel)
lemma vj:V bF jw 6:=U (q0 (F (G nl))) n8
lemma vk:V ex jw 3:=U (q6 (q6 (H (G nl)))) nP
lemma vl:V bH jw 9:=e7 (H (F nB)) (E vj (E nY (E vk a5))) (by decide +kernel)
lemma vm:V aT jw 9:=U (q0 (q6 (H (G nl)))) vl
lemma vn:V bc jw 10:=e7 (G (H nB)) (E vm a5) (by decide +kernel)
lemma vo:a8 dl 5:=b4 (U (q0 (H (G nl))) (a1 oe))
lemma vp:V bH jG 9:=e7 (I (H nB)) (E (Y 4063 pB) (E (Y 4063 vo) a5)) (by decide +kernel)
lemma vq:V aT jG 9:=U (q6 (q6 (G (I nl)))) vp
lemma vr:V bc jG 10:=e7 (G (H nB)) (E vq a5) (by decide +kernel)
lemma vs:V aQ jB 9:=U (q0 (q6 (G (I nl)))) qV
lemma vt:a8 95703 6:=q1 (F (H nB)) a5 (by decide +kernel)
lemma vu:a8 596379875 6:=b4 (U (q0 (G (I nl))) (a1 vt))
lemma vv:a8 162279 6:=q1 (H (H nB)) a5 (by decide +kernel)
lemma vw:a8 fN 6:=b4 (U (q6 (q6 (I (I nl)))) (a1 vv))
lemma vx:a8 38168168675 6:=b4 (U (q0 (q6 (I (I nl)))) (a1 vt))
lemma vy:a8 38177343680 6:=b4 (U (q0 (I (I nl))) (a1 vv))
lemma vz:a8 gK 8:=q1 (G (G nC)) (E tY (E vu (E vw (E vx (E vy a5))))) (by decide +kernel)
lemma vA:V fk jB 3:=U (q6 (q6 (F (I nl)))) nP
lemma vB:V bc jB 10:=e7 (I (G nC)) (E vs (E uq (E (Y 4031 vz) (E uT (E vA a5))))) (by decide +kernel)
lemma vC:V bF jC 6:=U (q0 (q6 (F (I nl)))) n8
lemma vD:V bH jC 9:=e7 (F (G nC)) (E vC a5) (by decide +kernel)
lemma vE:V aT jC 9:=U (q0 (F (I nl))) vD
lemma vF:V bc jC 10:=e7 (H (G nC)) (E vE (E (Y 3967 tY) (E (Y 3967 tU) (E rj a5)))) (by decide +kernel)
lemma vG:V aQ jz 9:=U (q6 (q6 (H (I nl)))) rc
lemma vH:V ej jz 6:=U (q0 (q6 (H (I nl)))) nY
lemma vI:V cj jz 6:=U (q0 (H (I nl))) nY
lemma vJ:V bc jz 10:=e7 (G (I nC)) (E vG (E vH (E vI a5))) (by decide +kernel)
lemma vK:V ck jF 6:=U (q6 (q6 (G (F nl)))) n8
lemma vL:V 301989906 jF 3:=U (q0 (q6 (G (F nl)))) nP
lemma vM:V bH jF 9:=e7 (I (I nC)) (E vK (E vL a5)) (by decide +kernel)
lemma vN:V aT jy 9:=U (q0 (G (F nl))) vM
lemma vO:a8 cj 5:=b4 (U (q6 (q6 (I (F nl)))) (a1 oc))
lemma vQ:V bc jy 10:=e7 (F (I nC)) (E vN (E (Y 2047 tY) (E (Y 2047 tU) (E qG (E (Y 2047 vO) a5))))) (by decide +kernel)
def vT:List J:=[⟨43,0xfff00000000ff,0x10c10c2041830000404024033,0xfff00000000cc,0x10c10c204183fff04040240cc,0x10c10c2041830000404024000,266240,0,266240,65⟩,⟨2752,0x1fffff000000001ff00,0x102104000000410800008900,0x1fffff0000000017600,0x102105fffff0410800017600,0x102104000000410800000000,65,0,65,266240⟩,⟨11272192,0x3e0000000000003e0000,0x661c6003860c18610405c1244,0x3e000000000000220000,0x661c63e3860c1861040621244,0x661c6003860c1861040401244,64,0,64,266241⟩,⟨721420288,0x3ffc000000000003fc00000,0x8800018c08302182099802080,0x3ffc0000000000026400000,0x883ffd8c083021820a6402080,0x8800018c08302182080002080,ez,0,ez,4161⟩,⟨46170898432,hU,0x2082103040c20c322210408,0xffc0000000000003cc0000000,0xffe082103040c203ce2210408,0x2082103040c200022210408,0,0,0,eA⟩,⟨1090781249,0xfc00007f03f0003c0070f,0x222402109200480410244060c,0xfc00007f03f0001800103,0x2224fe10927f4bf4101840103,0x2224021092004804100040000,0,0,0,eA⟩,⟨2181562498,0xfc000003f80fc003c00038f0,0xc0082085001400a00c88830c0,0xfc000003f80fc00300000830,0xcfc820853f94fca0308880830,0xc0082085001400a0008880000,ez,0,ez,4161⟩,⟨8726249992,0xf00000000000000fc00000000,0xd53556a4ca93553c11108911,0xf00000000000000c000000000,0xfd53556a4ca9355c011108911,0xd53556a4ca93550011108911,1,0,1,266304⟩,⟨34904999968,0x3f03ffc000000003c3fc000,0x1080880021428208224234022,0x3f03ffc00000000181c8000,0x10bf8bffe14282082181c8022,0x1080880021428208200000022,0,0,0,eA⟩]
lemma vU:vT=i8 bc bS lF X:=by rfl
abbrev vV:=l7 aA ay 9574562 10 [aE,aW,aL,aV,aO,aP,aN,63] bc vT
noncomputable abbrev vY:=u6 bc bS bT aA ay
abbrev vW:=vV.flatMap (fun s=>k5 bc aA ay 9 (true,s))
noncomputable abbrev vX:=v7 bc bS bT aA ay 9
lemma vZ:(vW.take 80).all (vX)=true:=by decide +kernel
lemma wc:((vW.drop 80).take 45).all (vX)=true:=by decide +kernel
lemma wd:(vW.drop 125).all (vX)=true:=by decide +kernel
lemma we:vW.all (vX)=true:=t5 vZ (i4 wc wd)
lemma wf:vV.all (vY 10)=true:=A6 bc bS bT aA ay 7 vV (by decide +kernel) we
lemma vS:Z bc X 10 [aE,aW,aL,aV,aO,aP,aN,63]:=F6 vU (H (I nC)) (E tY (E qT (E tU (E vO a5)))) wf
lemma wg:Z bc X 10 [aW,aL,aV,aO,aP,aN,63]:=c8 aE (q0 (G (H ng))) (Y7 [aW,aL,aV,aO,aP,aN,63] vQ) vS
lemma wh:Z bc X 10 [aL,aV,aO,aP,aN,63]:=c8 aW (q0 (q6 (G (H ng)))) (Y7 [aL,aV,aO,aP,aN,63] vJ) wg
lemma wi:Z bc X 10 [aV,aO,aP,aN,63]:=c8 aL (q6 (q6 (G (H ng)))) (Y7 [aV,aO,aP,aN,63] vF) wh
lemma wj:Z bc X 10 [aO,aP,aN,63]:=c8 aV (q0 (H (F ng))) (Y7 [aO,aP,aN,63] vB) wi
lemma wk:Z bc X 10 [aP,aN,63]:=c8 aO (q0 (q6 (H (F ng)))) (Y7 [aP,aN,63] vr) wj
lemma wl:Z bc X 10 [aN,63]:=c8 aP (q0 (F (G nh))) (Y7 [aN,63] vn) wk
lemma wm:Z bc X 10 [63]:=c8 aN (q6 (q6 (H (F ng)))) (Y7 [63] vi) wl
lemma wn:Z bc X 10 []:=c8 63 (q0 (q6 (F (G nh)))) (Y7 [] vh) wm
lemma vR:a8 bc 10:=b4 (k6 wn)
lemma wo:a8 eI 5:=b4 (U (q0 (q6 (I (F nl)))) (a1 oe))
lemma wp:a8 fl 5:=b4 (U (q0 (I (F nl))) (a1 oe))
lemma wq:a8 fm 8:=q1 (G (F nC)) (E wo (E pC (E oF (E wp a5)))) (by decide +kernel)
lemma wr:V 54539062400 jA 7:=U (q6 (q6 (F (F nl)))) sI
lemma wt:V gL jC 8:=e7 (I (F nC)) (E rj a5) (by decide +kernel)
lemma wu:V gL jA 8:=U (q0 (q6 (F (F nl)))) wt
lemma wv:V cT jA 3:=U (q0 (F (F nl))) nP
lemma ww:V 42949675520 jA 3:=U (q6 (q6 (H (F nl)))) nP
lemma wx:V 63265312442 jA 10:=e7 (F (F nC)) (E sL (E wr (E wu (E wv (E ww a5))))) (by decide +kernel)
lemma wy:V fU jA 6:=U (q0 (q6 (H (F nl)))) nY
lemma wz:V 28353603200 jF 8:=e7 (H (F nC)) (E vK (E u9 (E rX a5))) (by decide +kernel)
lemma wA:V bI jA 8:=U (q0 (H (F nl))) wz
lemma wB:V bI (B 4027) 9:=U (q6 (q6 (G (H nl)))) nS
lemma wC:V fB (B 3963) 10:=U (q0 (q6 (G (H nl)))) n6
lemma wD:V bY jE 8:=U (q0 (G (H nl))) wz
lemma wE:V eP jC 6:=U (q6 (q6 (I (H nl)))) n8
lemma wF:V gc jC 6:=U (q0 (q6 (I (H nl)))) n8
lemma wG:V fl jC 6:=U (q0 (I (H nl))) n8
lemma wH:V ci jC 9:=e7 (G (H nC)) (E ri (E wE (E wF (E wG a5)))) (by decide +kernel)
lemma wI:V ci jE 9:=U (q6 (q6 (F (H nl)))) wH
lemma wJ:V eQ jE 8:=U (q0 (q6 (F (H nl)))) wz
lemma wK:V eB jE 8:=U (q0 (F (H nl))) wz
lemma wL:V 369190272 jF 5:=e7 (I (H nC)) a5 (by decide +kernel)
lemma wM:V 13958696973 jE 5:=U (q6 (q6 (H (H nl)))) wL
lemma wN:V 30064887552 jE 5:=U (q0 (q6 (H (H nl)))) wL
lemma wO:V 26843648025 jE 5:=U (q0 (H (H nl))) wL
lemma wP:V 31138633565 jE 8:=e7 (F (H nC)) (E wM (E wN (E wO a5))) (by decide +kernel)
lemma wQ:V cl jE 11:=e7 (H (H nC)) (E wD (E wI (E wJ (E wK (E sX (E wP a5)))))) (by decide +kernel)
lemma wR:V cl (B 3835) 11:=a3 (q6 (q6 (G (G nm)))) wQ
lemma wS:V bL (B 3579) 9:=U (q0 (q6 (G (G nm)))) nS
lemma wT:V cl (B 3067) 11:=a3 (q0 (G (G nm))) wQ
lemma wU:V aR (B 2043) 11:=a3 (q6 (q6 (I (G nm)))) sx
lemma wV:V bh (B 4023) 10:=U (q0 (q6 (I (G nm)))) sh
lemma wX:V 44034162729 jM 7:=U (q0 (I (G nm))) nV
lemma wY:V cj jM 6:=a3 (q6 (q6 (F (G nm)))) vI
lemma wZ:V 10649600 jx 3:=U (q0 (q6 (F (G nm)))) nP
lemma w3:V 10649600 jM 3:=a3 (q0 (F (G nm))) wZ
lemma w4:V gb jM 10:=e7 (G (G nD)) (E wX (E wY (E w3 a5))) (by decide +kernel)
lemma w5:V ge (B 3959) 10:=U (q6 (q6 (H (G nm)))) w4
lemma w6:V fn (B 3831) 10:=U (q0 (q6 (H (G nm)))) n1
lemma w7:V aR (B 2039) 11:=a3 (q0 (H (G nm))) sx
lemma w8:V bB jD 10:=e7 (I (G nD)) (E sB a5) (by decide +kernel)
lemma w9:V eC jx 10:=U (q6 (q6 (G (I nm)))) w8
lemma xA:V bZ jx 9:=U (q0 (q6 (G (I nm)))) sB
lemma xB:V 54774414579 jx 10:=e7 (F (G nD)) (E xA a5) (by decide +kernel)
lemma xC:V gf jx 11:=e7 (H (G nD)) (E w9 (E xB a5)) (by decide +kernel)
lemma xD:a8 fo 8:=b4 (U (q0 (G (I nm))) (a1 uf))
lemma xE:a8 cm 5:=b4 (U (q6 (q6 (I (I nm)))) (a1 oc))
lemma xF:V gg jx 10:=e7 (G (I nD)) (E rc (E (Y 4087 xD) (E (Y 4087 xE) a5))) (by decide +kernel)
lemma xG:V bs jx 11:=e7 (I (I nD)) (E xF a5) (by decide +kernel)
lemma xH:a8 fp 9:=b4 (U (q0 (q6 (I (I nm)))) (a1 oI))
lemma xI:V fT jx 6:=U (q0 (I (I nm))) nY
lemma xJ:V 61218463296 jx 8:=e7 (F (I nD)) (E (Y 4087 rM) (E xI a5)) (by decide +kernel)
lemma xK:V em jx 3:=U (q6 (q6 (F (I nm)))) nP
lemma xL:V 63366479552 jx 10:=e7 (H (I nD)) (E oz (E (Y 4087 xH) (E xJ (E xK a5)))) (by decide +kernel)
lemma xM:V 64356335296 jx 11:=e7 (G (F nD)) (E xL a5) (by decide +kernel)
lemma xN:V bk jG 9:=U (q0 (q6 (F (I nm)))) q5
lemma xO:V el jG 10:=e7 (I (I ny)) (E xN a5) (by decide +kernel)
lemma xP:V dc jx 10:=U (q0 (F (I nm))) xO
lemma xQ:a8 cn 8:=b4 (U (q6 (q6 (H (I nm)))) (a1 pb))
lemma xR:V fq jx 3:=U (q0 (q6 (H (I nm)))) nP
lemma xS:V fe jx 8:=e7 (I (F nD)) (E xR a5) (by decide +kernel)
lemma xT:V fr jz 8:=U (q0 (H (I nm))) xS
lemma xU:a8 bv 8:=b4 (U (q6 (q6 (G (F nm)))) (a1 oW))
lemma xV:V gM jz 10:=e7 (F (F nD)) (E (Y 3583 xQ) (E xT (E (Y 3583 xU) (E qD a5)))) (by decide +kernel)
lemma xW:V bB jx 10:=U (q0 (q6 (G (F nm)))) xV
lemma xX:a8 6923930 6:=b4 (U (q0 (G (F nm))) (a1 pD))
lemma xY:a8 dm 6:=b4 (U (q6 (q6 (I (F nm)))) (a1 pD))
lemma xZ:a8 11814089408 6:=b4 (U (q0 (q6 (I (F nm)))) (a1 qA))
lemma x0:a8 385970199 6:=b4 (U (q0 (I (F nm))) (a1 vv))
lemma x1:a8 391999511 7:=q1 (H (F nD)) (E x0 a5) (by decide +kernel)
lemma x5:a8 28998108891 7:=b4 (U (q6 (q6 (F (F nm)))) (a1 x1))
lemma yA:a8 gN 9:=q1 (G (H nD)) (E wq (E pC (E xX (E xY (E xZ (E x5 a5)))))) (by decide +kernel)
lemma yB:V ch jx 10:=U (q0 (q6 (F (F nm)))) xV
lemma yC:V bd jD 10:=e7 (I (H nD)) (E rG (E sA (E oY a5))) (by decide +kernel)
lemma yD:V gh jB 6:=U (q0 (F (F nm))) n8
lemma yE:V 453095451 jB 7:=U (q6 (q6 (H (F nm)))) sI
lemma yF:V aG jB 9:=e7 (F (H nD)) (E yD (E ur (E yE (E oB (E pW a5))))) (by decide +kernel)
lemma yG:V aG jE 9:=U (q0 (q6 (H (F nm)))) yF
lemma yH:V bd jE 10:=e7 (H (H nD)) (E yG (E o0 (E o2 a5))) (by decide +kernel)
lemma yI:V ga jw 3:=U (q0 (H (F nm))) nP
lemma yJ:V aG jw 9:=e7 (G (G nE)) (E vj (E pe (E yI a5))) (by decide +kernel)
lemma yK:V fH jw 7:=U (q6 (q6 (G (H nm)))) pl
lemma yL:V bd jw 10:=e7 (I (G nE)) (E yJ (E yK a5)) (by decide +kernel)
lemma yM:V gh jG 6:=U (q0 (q6 (G (H nm)))) n8
lemma yN:V cW jG 6:=U (q0 (G (H nm))) n8
lemma yO:V de jG 6:=U (q6 (q6 (I (H nm)))) nY
lemma yP:V en jG 3:=U (q0 (q6 (I (H nm)))) nP
lemma yQ:V bN jG 3:=U (q0 (I (H nm))) nP
lemma yR:V aG jG 9:=e7 (F (G nE)) (E yM (E yN (E yO (E yP (E yQ a5))))) (by decide +kernel)
lemma yS:V gi jG 6:=U (q6 (q6 (F (H nm)))) nY
lemma yT:V bd jG 10:=e7 (H (G nE)) (E yR (E yS (E pm (E pn a5)))) (by decide +kernel)
lemma yU:V bd jB 10:=e7 (G (I nE)) (E yF a5) (by decide +kernel)
lemma yV:V bw jC 6:=U (q0 (q6 (F (H nm)))) nY
lemma yW:a8 ew 5:=b4 (U (q0 (F (H nm))) (a1 oe))
lemma yX:V bd jC 10:=e7 (I (I nE)) (E yV (E vC (E (Y 3967 yW) (E (Y 3967 t4) a5)))) (by decide +kernel)
lemma yY:V aG jz 9:=U (q6 (q6 (H (H nm)))) rG
lemma yZ:V bd jz 10:=e7 (G (I nE)) (E yY a5) (by decide +kernel)
lemma y8:V aG jF 9:=U (q0 (q6 (H (H nm)))) yJ
lemma y9:V bd jF 10:=e7 (G (I nE)) (E y8 a5) (by decide +kernel)
def zC:List J:=[⟨31,0x7ff00000001ff,0x19c6383061838000802048877,0x7ff0000000188,0x19c638306183fff0802048988,0x19c6383061838000802048800,bD,0,bD,262209⟩,⟨126976,0x7ffffff80000001ffe00,0x2008400000000010040091280,0x7ffffff800000016ec00,0x200847ffffff801004016ec80,0x2008400000000010040000080,fs,0,fs,4160⟩,⟨520093696,0x3ff8000000000003fe00000,0xc60001c1861c0ce109ce22100,0x3ff80000000000023000000,0xc63ff9c1861c0ce10a3022100,0xc60001c1861c0ce1080022100,0,0,0,eA⟩,⟨33285996544,hU,0x31860e1860730e721104408,0xffc00000000000018c0000000,0xfff1860e186073018e1104408,0x31860e18607300021104408,0,0,0,eA⟩,⟨1090523137,0x1f800007f83f0001e0060f,0x10020208001002101000408,0x1f800007f83f0000e00207,0x11fa02087f93f2100e00207,0x10020208001002100000000,0,0,0,eA⟩,⟨2181046274,0x7c0000000007c007c00001f0,0x60084040820400300c4291380,0x7c0000000007c00700000070,0x67c8404082047c30704291270,0x6008404082040030004291200,ez,0,ez,4161⟩,⟨4362092548,0x1f800000000007800,0x8a628c952028a544208406811,0x1f800000000001000,0x8a628c953fa8a544208401011,0x8a628c952028a544208400011,fs,0,fs,4160⟩,⟨8724185096,0xf800000fe000000f800038000,0x484112004910881810828022,0xf800000fe000000e000010000,0xfc84112fe491088e010810022,0x484112004910880010800022,4160,0,4160,fs⟩,⟨17448370192,0x3e07f00000000003e1c0000,0x1101200851424208422140044,0x3e07f00000000001c080000,0x113f27f85142420841c080044,0x1101200851424208400000044,bD,0,bD,262209⟩]
lemma zD:zC=i8 bd bn lV X:=by rfl
abbrev zE:=l7 aA ay 9586786 10 [bu,aW,aL,aV,aO,aP,aU,63] bd zC
noncomputable abbrev zH:=u6 bd bn bU aA ay
abbrev zF:=zE.flatMap (fun s=>k5 bd aA ay 9 (true,s))
noncomputable abbrev zG:=v7 bd bn bU aA ay 9
lemma zI:(zF.take 44).all (zG)=true:=by decide +kernel
lemma zJ:((zF.drop 44).take 48).all (zG)=true:=by decide +kernel
lemma zK:((zF.drop 92).take 21).all (zG)=true:=by decide +kernel
lemma zL:(zF.drop 113).all (zG)=true:=by decide +kernel
lemma zM:zF.all (zG)=true:=t5 zI (i4 zJ (i4 zK zL))
lemma zN:zE.all (zH 10)=true:=A6 bd bn bU aA ay 7 zE (by decide +kernel) zM
lemma zB:Z bd X 10 [bu,aW,aL,aV,aO,aP,aU,63]:=F6 zD (F (I nE)) (E pB (E tT (E tS (E rR a5)))) zN
lemma zO:Z bd X 10 [aW,aL,aV,aO,aP,aU,63]:=c8 bu (q0 (H (H nm))) (Y7 [aW,aL,aV,aO,aP,aU,63] y9) zB
lemma zP:Z bd X 10 [aL,aV,aO,aP,aU,63]:=c8 aW (q0 (q6 (G (H ng)))) (Y7 [aL,aV,aO,aP,aU,63] yZ) zO
lemma zQ:Z bd X 10 [aV,aO,aP,aU,63]:=c8 aL (q6 (q6 (G (H ng)))) (Y7 [aV,aO,aP,aU,63] yX) zP
lemma zR:Z bd X 10 [aO,aP,aU,63]:=c8 aV (q0 (H (F ng))) (Y7 [aO,aP,aU,63] yU) zQ
lemma zS:Z bd X 10 [aP,aU,63]:=c8 aO (q0 (q6 (H (F ng)))) (Y7 [aP,aU,63] yT) zR
lemma zT:Z bd X 10 [aU,63]:=c8 aP (q0 (F (G nh))) (Y7 [aU,63] yL) zS
lemma zU:Z bd X 10 [63]:=c8 aU (q0 (F (F ng))) (Y7 [63] yH) zT
lemma zV:Z bd X 10 []:=c8 63 (q0 (q6 (F (G nh)))) (Y7 [] yC) zU
lemma zA:a8 bd 10:=b4 (k6 zV)
lemma zW:V 44034330665 jx 8:=U (q6 (q6 (G (G nn)))) rT
lemma zX:a8 gO 6:=b4 (U (q0 (q6 (G (G nn)))) (a1 pD))
lemma zY:a8 ft 3:=q1 (H (I nE)) a5 (by decide +kernel)
lemma zZ:V 24702186967 jx 9:=e7 (G (F nE)) (E (Y 4087 pD) (E (Y 4087 zX) (E (Y 4087 xY) (E (Y 4087 zY) a5)))) (by decide +kernel)
lemma z3:a8 gP 6:=b4 (U (q0 (G (G nn))) (a1 pD))
lemma z4:V ge jw 9:=U (q6 (q6 (I (G nn)))) vc
lemma z5:V db jy 6:=U (q0 (q6 (I (G nn)))) nY
lemma z6:V gj jy 3:=U (q0 (I (G nn))) nP
lemma z7:V gk jy 3:=U (q6 (q6 (F (G nn)))) nP
lemma z8:V gl jy 9:=e7 (I (F nE)) (E z5 (E st (E z6 (E z7 a5)))) (by decide +kernel)
lemma z9:V gl jw 9:=U (q0 (q6 (F (G nn)))) z8
lemma Aa:V 38168166435 jw 6:=U (q0 (F (G nn))) n8
lemma Ab:V eo jw 6:=U (q6 (q6 (H (G nn)))) nY
lemma Ac:V fu jw 7:=U (q0 (q6 (H (G nn)))) pQ
lemma Ad:V aQ jw 9:=e7 (F (F nE)) (E Aa (E Ab (E Ac (E vk a5)))) (by decide +kernel)
lemma Ae:V gQ jw 9:=U (q0 (H (G nn))) Ad
lemma Af:V e1 jF 7:=U (q6 (q6 (G (I nn)))) sI
lemma Ag:V fq jF 3:=U (q0 (q6 (G (I nn)))) nP
lemma Ah:V bB jF 10:=e7 (H (F nE)) (E Af (E vL (E Ag a5))) (by decide +kernel)
lemma Ai:V gM jw 10:=U (q0 (G (I nn))) Ah
lemma Aj:V fv jw 9:=U (q6 (q6 (I (I nn)))) Ad
lemma Ak:V 63250341946 jw 9:=U (q0 (q6 (I (I nn)))) su
lemma Al:V co jw 10:=e7 (G (H nE)) (E yJ a5) (by decide +kernel)
lemma Am:V gR jA 6:=U (q0 (I (I nn))) n8
lemma An:V fe jF 8:=e7 (I (H nE)) (E Af a5) (by decide +kernel)
lemma Ao:V 15179385 jA 8:=U (q6 (q6 (F (I nn)))) An
lemma Ap:V 44034165353 jA 7:=U (q0 (q6 (F (I nn)))) pQ
lemma Aq:V gS jA 8:=e7 (F (H nE)) (E Ap a5) (by decide +kernel)
lemma Ar:V 61218463353 jA 10:=e7 (H (H nE)) (E n9 (E sQ (E Am (E Ao (E Aq (E wv a5)))))) (by decide +kernel)
lemma As:V e3 jw 10:=U (q0 (F (I nn))) Ar
lemma At:V gg jw 10:=e7 (G (G nF)) (E z9 (E vj (E Ac (E vk a5)))) (by decide +kernel)
lemma Au:V 61069295616 jw 6:=U (q6 (q6 (H (I nn)))) n8
lemma Av:V bJ jw 12:=e7 (I (G nF)) (E z4 (E z9 (E Ae (E Ai (E Aj (E Ak (E Al (E As (E (Y 4079 oS) (E At (E vj (E Au (E tO a5))))))))))))) (by decide +kernel)
lemma Aw:V bJ (B 4015) 12:=a3 (q0 (q6 (H (I nn)))) Av
lemma Ax:V 51254587392 (B 3951) 10:=U (q0 (H (I nn))) w4
lemma Ay:V bq (B 3823) 10:=U (q6 (q6 (G (F nn)))) n1
lemma Az:V bJ (B 3567) 12:=a3 (q0 (q6 (G (F nn)))) Av
lemma AA:V bJ (B 3055) 12:=a3 (q0 (G (F nn))) Av
lemma AB:V bJ (B 2031) 12:=a3 (q6 (q6 (I (F nn)))) Av
lemma AC:V bk (B 3999) 10:=U (q0 (q6 (I (F nn)))) sh
lemma AD:V bI (B 3935) 9:=U (q0 (I (F nn))) nS
lemma AE:V gn (B 3807) 10:=U (q6 (q6 (F (F nn)))) n1
lemma AF:V bY (B 3551) 9:=U (q0 (q6 (F (F nn)))) nS
lemma AG:V eX jL 7:=e7 (F (G nF)) a5 (by decide +kernel)
lemma AH:V ck jH 7:=U (q0 (F (F nn))) AG
lemma AI:V gT jG 6:=U (q6 (q6 (H (F nn)))) nY
lemma AJ:V gT jH 6:=a3 (q0 (q6 (H (F nn)))) AI
lemma AK:V bV jG 6:=U (q0 (H (F nn))) nY
lemma AL:V bV jH 6:=a3 (q0 (q6 (H (F nn)))) AK
lemma AM:V cm jG 6:=U (q6 (q6 (G (H nn)))) nY
lemma AN:V cm jH 6:=a3 (q0 (q6 (H (F nn)))) AM
lemma AO:V eD jH 10:=e7 (H (G nF)) (E AH (E AJ (E AL (E AN a5)))) (by decide +kernel)
lemma AP:V ea jz 6:=U (q0 (q6 (G (H nn)))) n8
lemma AQ:V eL jz 6:=U (q0 (G (H nn))) n8
lemma AR:V 41600 jz 3:=U (q6 (q6 (I (H nn)))) nP
lemma AS:V bI jz 8:=e7 (G (I nF)) (E AP (E AQ (E AR a5))) (by decide +kernel)
lemma AT:V bL jG 8:=U (q0 (q6 (I (H nn)))) AS
lemma AU:V 45801974442 jG 9:=U (q0 (I (H nn))) vc
lemma AV:V aK jE 9:=e7 (I (I nF)) (E ov (E ow a5)) (by decide +kernel)
lemma AW:V aK jG 9:=U (q6 (q6 (F (H nn)))) AV
lemma AX:V 46892497600 jG 9:=U (q0 (q6 (F (H nn)))) yR
lemma AY:V 44711280681 jG 6:=U (q0 (F (H nn))) nY
lemma AZ:V bo jG 11:=e7 (F (I nF)) (E AT (E AU (E AW (E vq (E (Y 4063 oS) (E AX (E AY a5))))))) (by decide +kernel)
lemma A0:V bo (B 2015) 11:=a3 (q6 (q6 (H (H nn)))) AZ
lemma A3:V 11998593035 jB 7:=U (q0 (q6 (H (H nn)))) pl
lemma A4:V co jB 10:=e7 (H (I nF)) (E yF (E A3 a5)) (by decide +kernel)
lemma A5:V eE jB 11:=e7 (G (F nF)) (E A4 a5) (by decide +kernel)
lemma Ba:V gp jD 10:=e7 (I (F nF)) (E pU (E oY a5)) (by decide +kernel)
lemma Bb:V dq jD 11:=e7 (F (F nF)) (E Ba a5) (by decide +kernel)
lemma Bc:V eC jv 10:=U (q0 (H (H nn))) s9
lemma Bd:V dq jv 11:=e7 (H (F nF)) (E Bc a5) (by decide +kernel)
lemma Bf:Z dq X 11 [aY,63]:=c0 (G (H nF)) (E qJ a5) (by decide +kernel)
lemma Bg:Z dq X 11 [63]:=c8 aY (q6 (q6 (F (I nh)))) (Y7 [63] Bd) Bf
lemma Bh:Z dq X 11 []:=c8 63 (q0 (q6 (F (G nh)))) (Y7 [] Bb) Bg
lemma Be:a8 dq 11:=b4 (k6 Bh)
lemma Bi:V bo jA 10:=e7 (I (H nF)) (E ob a5) (by decide +kernel)
lemma Bj:a8 ck 5:=b4 (U (q6 (q6 (G (G no)))) (a1 oe))
lemma Bk:a8 bH 8:=q1 (F (H nF)) (E pB (E vo (E pC (E Bj a5)))) (by decide +kernel)
lemma Bl:V eF jA 11:=e7 (H (H nF)) (E Bi (E Am (E sJ (E (Y 4093 Bk) a5)))) (by decide +kernel)
lemma Bm:V 973319808 jF 7:=U (q0 (q6 (G (G no)))) sI
lemma Bn:V gq jF 8:=U (q0 (G (G no))) tW
lemma Bo:V 74898 jF 4:=U (q6 (q6 (I (G no)))) rx
lemma Bp:V eF jF 11:=e7 (G (G nG)) (E y8 (E Bm (E Bn (E vK (E Bo a5))))) (by decide +kernel)
lemma Br:Z eF X 11 [bu,aX]:=c0 (I (G nG)) (E oS a5) (by decide +kernel)
lemma Bs:Z eF X 11 [aX]:=c8 bu (q0 (H (H nm))) (Y7 [aX] Bp) Br
lemma Bt:Z eF X 11 []:=c8 aX (q0 (q6 (F (F ng)))) (Y7 [] Bl) Bs
lemma Bq:a8 eF 11:=b4 (k6 Bt)
lemma Bu:V 732871403 jB 10:=U (q0 (q6 (I (G no)))) uU
lemma Bx:V 153957 jB 5:=U (q0 (I (G no))) wL
lemma By:V 220533 jB 7:=e7 (F (G nG)) (E Bx a5) (by decide +kernel)
lemma Bz:V 237177 jB 7:=U (q6 (q6 (F (G no)))) By
lemma BA:V 48318569325 jB 8:=U (q0 (q6 (F (G no)))) wt
lemma BB:V 39728601445 jB 6:=U (q0 (F (G no))) sM
lemma BC:V 56908537205 jB 8:=e7 (H (G nG)) (E By (E BB a5)) (by decide +kernel)
lemma BD:V 65498505085 jB 10:=e7 (G (I nG)) (E Bz (E BA (E BC (E pW (E vA a5))))) (by decide +kernel)
lemma BE:V 66521911357 jB 10:=U (q6 (q6 (H (G no)))) BD
lemma BF:V bk jB 9:=U (q0 (q6 (H (G no)))) uR
lemma BG:V ci jB 8:=U (q0 (H (G no))) vg
lemma BH:V 117469632 jB 5:=U (q6 (q6 (G (I no)))) wL
lemma BJ:V bY jC 8:=U (q0 (q6 (G (I no)))) AS
lemma BK:V fA jC 8:=U (q0 (G (I no))) wz
lemma BL:V cc jC 8:=U (q6 (q6 (I (I no)))) AS
lemma BM:V eB jC 8:=U (q0 (q6 (I (I no)))) AS
lemma BN:V bx jC 6:=U (q0 (I (I no))) n8
lemma BO:V cl jC 11:=e7 (I (I nG)) (E BJ (E BK (E BL (E wH (E BM (E ri (E BN a5))))))) (by decide +kernel)
lemma BP:V eB jv 7:=U (q6 (q6 (F (I no)))) pd
lemma BQ:a8 gc 5:=b4 (U (q0 (q6 (F (I no)))) (a1 oe))
lemma BR:a8 23622411648 5:=b4 (U (q0 (F (I no))) (a1 oe))
lemma BS:a8 20719862995 6:=b4 (U (q6 (q6 (H (I no)))) (a1 vt))
lemma BT:a8 hB 9:=q1 (F (I nG)) (E tT (E BQ (E BR (E BS a5)))) (by decide +kernel)
lemma BU:V bM jv 3:=U (q0 (q6 (H (I no)))) nP
lemma BV:V 33806219231 jv 11:=e7 (H (I nG)) (E (Y 3839 zA) (E pA (E BP (E (Y 3839 pI) (E (Y 3839 BT) (E BU a5)))))) (by decide +kernel)
lemma BW:a8 dr 8:=b4 (U (q0 (H (I no))) (a1 oW))
lemma BX:V fF jv 8:=U (q6 (q6 (G (F no)))) pf
lemma BY:a8 eg 6:=b4 (U (q0 (q6 (G (F no)))) (a1 pD))
lemma BZ:a8 hC 6:=b4 (U (q0 (G (F no))) (a1 pD))
lemma B2:V 16361779215 jv 9:=e7 (G (F nG)) (E BX (E (Y 3839 BY) (E (Y 3839 BZ) a5))) (by decide +kernel)
lemma B4:V fw jv 11:=e7 (I (F nG)) (E (Y 3839 pp) (E (Y 3839 s3) (E (Y 3839 ug) (E (Y 3839 BW) (E B2 (E (Y 3839 tY) a5)))))) (by decide +kernel)
lemma B5:V gf jv 11:=e7 (F (F nG)) (E Bc a5) (by decide +kernel)
lemma B6:V 59993193920 jv 11:=e7 (H (F nG)) (E uo a5) (by decide +kernel)
lemma B7:V fh jv 10:=U (q6 (q6 (I (F no)))) xO
lemma B8:V 11451115 jz 9:=e7 (G (H nG)) (E sc a5) (by decide +kernel)
lemma B9:V 704817834 jz 8:=U (q0 (q6 (I (F no)))) rr
lemma Ca:V 721599211 jz 9:=e7 (I (H nG)) (E B9 a5) (by decide +kernel)
lemma Cb:V 732871403 jz 10:=e7 (F (H nG)) (E B8 (E Ca a5)) (by decide +kernel)
lemma Cc:V dc jv 10:=U (q0 (I (F no))) Cb
lemma Cd:V 990101243 jz 10:=e7 (H (H nG)) (E Ca a5) (by decide +kernel)
lemma Ce:V fP jv 10:=U (q6 (q6 (F (F no)))) Cd
lemma Cf:V di jv 10:=U (q0 (q6 (F (F no)))) xV
lemma Cg:V el jv 10:=U (q0 (F (F no))) Cb
lemma Ch:V 49404373934 jv 10:=e7 (G (G nH)) (E rd (E py (E (Y 3839 BW) a5))) (by decide +kernel)
lemma Ci:V 50164067246 jv 10:=U (q6 (q6 (H (F no)))) Ch
lemma Cj:a8 bZ 8:=b4 (U (q0 (q6 (H (F no)))) (a1 oW))
lemma Ck:a8 bK 8:=b4 (U (q0 (H (F no))) (a1 oW))
lemma Cl:V 63366475835 jF 10:=e7 (I (G nH)) (E pd (E (Y 3071 Cj) (E (Y 3071 Ck) (E Ag a5)))) (by decide +kernel)
lemma Cm:V gp jv 10:=U (q6 (q6 (G (H no)))) Cl
lemma CA:V bQ jv 9:=U (q0 (q6 (G (H no)))) q5
lemma CB:V aR jv 10:=e7 (F (G nH)) (E CA a5) (by decide +kernel)
lemma CC:V 38168309795 jG 7:=U (q0 (G (H no))) rI
lemma CD:V 38168312035 jG 8:=e7 (H (G nH)) (E CC a5) (by decide +kernel)
lemma CE:V 228855 jv 8:=U (q6 (q6 (I (H no)))) CD
lemma CF:V 48318569280 jy 7:=U (q0 (q6 (I (H no)))) rI
lemma CG:V 65498505024 jy 8:=e7 (G (I nH)) (E CF a5) (by decide +kernel)
lemma CH:V 14646720 jv 8:=U (q0 (I (H no))) CG
lemma CI:V 715827882 jz 8:=e7 (I (I nH)) (E sc a5) (by decide +kernel)
lemma CJ:V 647653798 jv 8:=U (q6 (q6 (F (H no)))) CI
lemma CK:V fW jD 7:=e7 (F (I nH)) a5 (by decide +kernel)
lemma CL:V f8 jv 7:=U (q0 (q6 (F (H no)))) CK
lemma CM:V 922975680 jv 8:=e7 (H (I nH)) (E CL a5) (by decide +kernel)
lemma CN:V bI jy 7:=U (q0 (F (H no))) pd
lemma CO:V 63351013056 jy 8:=e7 (G (F nH)) (E CN a5) (by decide +kernel)
lemma CP:V 33286125504 jv 8:=U (q6 (q6 (H (H no)))) CO
lemma CQ:a8 bg 8:=b4 (U (q0 (q6 (H (H no)))) (a1 uf))
lemma CR:V 374957440 jx 6:=e7 (I (F nH)) a5 (by decide +kernel)
lemma CS:V 13897077 jv 6:=U (q0 (H (H no))) CR
lemma CT:V 41886157248 jv 6:=U (q6 (q6 (G (G np)))) CR
lemma CU:V ff jv 6:=U (q0 (q6 (G (G np)))) CR
lemma CV:V hH jx 6:=e7 (F (F nH)) a5 (by decide +kernel)
lemma CW:V hH jv 6:=U (q0 (G (G np))) CV
lemma CX:V 59070221815 jv 9:=e7 (H (F nH)) (E CS (E CT (E CU (E CW a5)))) (by decide +kernel)
lemma CY:V gr jv 8:=U (q6 (q6 (I (G np)))) xS
lemma CZ:a8 hJ 8:=b4 (U (q0 (q6 (I (G np)))) (a1 uf))
lemma C0:V 14945913 jz 6:=U (q0 (I (G np))) CR
lemma C1:a8 732692523 6:=b4 (U (q6 (q6 (F (G np)))) (a1 pD))
lemma C2:V fR jz 6:=U (q0 (q6 (F (G np)))) CR
lemma C3:a8 436209306 4:=b4 (U (q0 (F (G np))) (a1 pG))
lemma C4:V 460064475 jx 6:=e7 (G (H nH)) a5 (by decide +kernel)
lemma C5:V 460064475 jz 6:=U (q6 (q6 (H (G np)))) C4
lemma Dq:V 1005326075 jz 9:=e7 (I (H nH)) (E C0 (E (Y 3583 C1) (E C2 (E (Y 3583 C3) (E C5 a5))))) (by decide +kernel)
lemma DA:V 937168375 jv 9:=U (q0 (q6 (H (G np)))) Dq
lemma DB:a8 fx 6:=b4 (U (q0 (H (G np))) (a1 pD))
lemma DC:V 903086133 jv 6:=U (q6 (q6 (G (I np)))) CR
lemma DD:V fK jv 8:=U (q0 (q6 (G (I np)))) rr
lemma DE:V 60144455224 jF 8:=e7 (F (H nH)) (E (Y 3071 rM) a5) (by decide +kernel)
lemma DF:V 28360417306 jz 8:=U (q0 (G (I np))) DE
lemma DG:V co jz 10:=e7 (H (H nH)) (E yY (E DF a5)) (by decide +kernel)
lemma DH:V eE jz 11:=e7 (G (F nF)) (E DG a5) (by decide +kernel)
lemma DI:V es jy 7:=U (q6 (q6 (I (I np)))) rt
lemma DJ:V fx jy 7:=U (q0 (q6 (I (I np)))) pl
lemma DK:V 14114165 jy 9:=e7 (G (G nI)) (E rS (E sl (E DI (E DJ a5)))) (by decide +kernel)
lemma DL:V gq jz 9:=U (q0 (I (I np))) DK
lemma DM:V bV jz 6:=U (q6 (q6 (F (I np)))) nY
lemma DN:V cm jz 6:=U (q0 (q6 (F (I np)))) nY
lemma DO:V fk jz 3:=U (q0 (F (I np))) nP
lemma DP:V fu jz 8:=U (q6 (q6 (H (I np)))) rr
lemma DQ:V 28360417280 jF 7:=U (q0 (q6 (H (I np)))) pl
lemma DR:V co jF 10:=e7 (I (G nI)) (E y8 (E DQ (E (Y 3071 xY) a5))) (by decide +kernel)
lemma DS:V eE jF 11:=e7 (G (F nF)) (E DR a5) (by decide +kernel)
lemma DT:V 28360312448 jF 7:=U (q0 (H (I np))) pl
lemma DU:a8 bV 5:=b4 (U (q6 (q6 (G (F np)))) (a1 oc))
lemma DV:V bs jF 11:=e7 (F (G nI)) (E vM (E (Y 3071 xD) (E DT (E (Y 3071 DU) a5)))) (by decide +kernel)
lemma DW:V bi jD 10:=e7 (H (G nI)) (E rE (E qW (E (Y 4094 Ck) a5))) (by decide +kernel)
lemma DX:V bW jD 11:=e7 (G (I nI)) (E DW (E sB a5)) (by decide +kernel)
lemma DY:V 954433536 jE 6:=U (q0 (q6 (G (F np)))) n8
lemma DZ:V fE jE 6:=U (q0 (G (F np))) n8
lemma D9:V 988520448 jE 7:=U (q6 (q6 (I (F np)))) pl
lemma Ep:V bi jE 10:=e7 (I (I nI)) (E DY (E DZ (E D9 a5))) (by decide +kernel)
lemma Eq:V bW jE 11:=e7 (F (I nI)) (E Ep (E sW (E o2 a5))) (by decide +kernel)
lemma Er:V bW jx 11:=U (q0 (q6 (I (F np)))) DX
lemma Es:a8 gw 8:=b4 (U (q0 (I (F np))) (a1 uf))
lemma Et:V bW jw 11:=e7 (H (I nI)) (E Ae (E Ab (E (Y 4079 oW) (E (Y 4079 uf) (E (Y 4079 Es) (E (Y 4079 oX) a5)))))) (by decide +kernel)
lemma Eu:V bW jG 11:=U (q6 (q6 (F (F np)))) Et
lemma Ev:V bi jx 10:=U (q0 (q6 (F (F np)))) DW
lemma Ew:a8 cp 7:=b4 (U (q0 (F (F np))) (a1 oj))
lemma Ex:V 54539264000 jw 7:=U (q6 (q6 (H (F np)))) pQ
lemma Ey:V gj jw 3:=U (q0 (q6 (H (F np)))) nP
lemma Ez:V bi jw 10:=e7 (G (F nI)) (E nY (E (Y 4079 Ew) (E Ex (E (Y 4079 xU) (E Ey a5))))) (by decide +kernel)
lemma EA:V bi jG 10:=U (q0 (H (F np))) Ez
lemma EB:V bp jC 6:=U (q6 (q6 (G (H np)))) nY
lemma EC:a8 hO 7:=b4 (U (q0 (q6 (G (H np)))) (a1 oj))
lemma ED:V bi jC 10:=e7 (I (F nI)) (E EB (E (Y 3967 oj) (E (Y 3967 EC) (E (Y 3967 Ck) (E rj a5))))) (by decide +kernel)
lemma EE:V gk jz 3:=U (q0 (G (H np))) nP
lemma EF:V bi jz 10:=e7 (F (F nI)) (E (Y 3583 oj) (E (Y 3583 Ew) (E (Y 3583 xU) (E (Y 3583 Ck) (E EE a5))))) (by decide +kernel)
lemma EG:V bi jF 10:=U (q6 (q6 (I (H np)))) EF
lemma EH:V bi jy 10:=U (q0 (q6 (I (H np)))) ED
lemma EI:a8 db 5:=b4 (U (q0 (I (H np))) (a1 oc))
lemma EK:Z bi X 10 [aE,bu,aW,aL,aO,aP,aN,aU,63]:=c0 (H (F nI)) (E oj (E Ew (E xU (E Ck (E oU (E EI a5)))))) (by decide +kernel)
lemma EL:Z bi X 10 [bu,aW,aL,aO,aP,aN,aU,63]:=c8 aE (q0 (G (H ng))) (Y7 [bu,aW,aL,aO,aP,aN,aU,63] EH) EK
lemma EM:Z bi X 10 [aW,aL,aO,aP,aN,aU,63]:=c8 bu (q0 (H (H nm))) (Y7 [aW,aL,aO,aP,aN,aU,63] EG) EL
lemma EN:Z bi X 10 [aL,aO,aP,aN,aU,63]:=c8 aW (q0 (q6 (G (H ng)))) (Y7 [aL,aO,aP,aN,aU,63] EF) EM
lemma EO:Z bi X 10 [aO,aP,aN,aU,63]:=c8 aL (q6 (q6 (G (H ng)))) (Y7 [aO,aP,aN,aU,63] ED) EN
lemma EP:Z bi X 10 [aP,aN,aU,63]:=c8 aO (q0 (q6 (H (F ng)))) (Y7 [aP,aN,aU,63] EA) EO
lemma EQ:Z bi X 10 [aN,aU,63]:=c8 aP (q0 (F (G nh))) (Y7 [aN,aU,63] Ez) EP
lemma ER:Z bi X 10 [aU,63]:=c8 aN (q6 (q6 (H (F ng)))) (Y7 [aU,63] Ev) EQ
lemma ES:Z bi X 10 [63]:=c8 aU (q0 (F (F ng))) (Y7 [63] Ep) ER
lemma ET:Z bi X 10 []:=c8 63 (q0 (q6 (F (G nh)))) (Y7 [] DW) ES
lemma EJ:a8 bi 10:=b4 (k6 ET)
lemma EV:Z bW X 11 [aO,aP,aN,aU,63]:=c0 (G (H nI)) (E EJ (E oW (E BW (E uf (E Es a5))))) (by decide +kernel)
lemma EW:Z bW X 11 [aP,aN,aU,63]:=c8 aO (q0 (q6 (H (F ng)))) (Y7 [aP,aN,aU,63] Eu) EV
lemma EX:Z bW X 11 [aN,aU,63]:=c8 aP (q0 (F (G nh))) (Y7 [aN,aU,63] Et) EW
lemma EY:Z bW X 11 [aU,63]:=c8 aN (q6 (q6 (H (F ng)))) (Y7 [aU,63] Er) EX
lemma EZ:Z bW X 11 [63]:=c8 aU (q0 (F (F ng))) (Y7 [63] Eq) EY
lemma E0:Z bW X 11 []:=c8 63 (q0 (q6 (F (G nh)))) (Y7 [] DX) EZ
lemma EU:a8 bW 11:=b4 (k6 E0)
lemma E1:V 988524218 jF 10:=U (q6 (q6 (F (H np)))) Ah
lemma E2:V 58902408576 jF 10:=U (q0 (q6 (F (H np)))) Ah
lemma E3:V eS jC 7:=U (q0 (F (H np))) pl
lemma E4:V 374957462 jC 8:=e7 (I (H nI)) (E E3 a5) (by decide +kernel)
lemma E5:V 28360312474 jF 8:=U (q6 (q6 (H (H np)))) E4
lemma E8:V gr jF 8:=U (q0 (q6 (H (H np)))) tW
lemma E9:V 62159818809 jF 8:=U (q0 (H (H np))) tW
lemma Fa:a8 gx 8:=b4 (U (q6 (q6 (G (G nq)))) (a1 tT))
lemma Fb:V fr jF 8:=U (q0 (q6 (G (G nq)))) tW
lemma Fc:V cq jx 10:=e7 (F (H nI)) (E rc a5) (by decide +kernel)
lemma Fd:a8 fn 8:=b4 (U (q0 (G (G nq))) (a1 oW))
lemma Fe:a8 664535079 6:=b4 (U (q6 (q6 (I (G nq)))) (a1 pD))
lemma Ff:V 51266715695 jx 9:=e7 (H (H nI)) (E ra (E rb (E (Y 4087 Fe) a5))) (by decide +kernel)
lemma Fg:a8 hQ 6:=b4 (U (q0 (q6 (I (G nq)))) (a1 pD))
lemma Fh:V fw jx 11:=e7 (G (G nJ)) (E Fc (E (Y 4087 s3) (E (Y 4087 ug) (E (Y 4087 BW) (E (Y 4087 Fd) (E Ff (E (Y 4087 Fg) a5))))))) (by decide +kernel)
lemma Fj:Z fw X 11 [aY,aN]:=c0 (I (G nJ)) (E oS a5) (by decide +kernel)
lemma Fk:Z fw X 11 [aN]:=c8 aY (q6 (q6 (F (I nh)))) (Y7 [aN] B4) Fj
lemma Fl:Z fw X 11 []:=c8 aN (q6 (q6 (H (F ng)))) (Y7 [] Fh) Fk
lemma Fi:a8 fw 11:=b4 (k6 Fl)
lemma Fm:a8 eD 8:=b4 (U (q0 (I (G nq))) (a1 tT))
lemma Fn:V bs jA 11:=e7 (F (G nJ)) (E (Y 4093 vR) (E sL (E (Y 4093 Bk) (E (Y 4093 Fm) (E Aq a5))))) (by decide +kernel)
lemma Fo:V bs jw 11:=e7 (H (G nJ)) (E vl (E vm a5)) (by decide +kernel)
lemma Fp:V bs jG 11:=e7 (G (I nJ)) (E vq (E AK (E (Y 4063 tY) (E yO a5)))) (by decide +kernel)
lemma Fr:Z bs X 11 [bu,aO,aP,aN,aX,63]:=c0 (I (I nJ)) (E vR a5) (by decide +kernel)
lemma Fs:Z bs X 11 [aO,aP,aN,aX,63]:=c8 bu (q0 (H (H nm))) (Y7 [aO,aP,aN,aX,63] DV) Fr
lemma Ft:Z bs X 11 [aP,aN,aX,63]:=c8 aO (q0 (q6 (H (F ng)))) (Y7 [aP,aN,aX,63] Fp) Fs
lemma Fu:Z bs X 11 [aN,aX,63]:=c8 aP (q0 (F (G nh))) (Y7 [aN,aX,63] Fo) Ft
lemma Fv:Z bs X 11 [aX,63]:=c8 aN (q6 (q6 (H (F ng)))) (Y7 [aX,63] xG) Fu
lemma Fw:Z bs X 11 [63]:=c8 aX (q0 (q6 (F (F ng)))) (Y7 [63] Fn) Fv
lemma Fx:Z bs X 11 []:=c8 63 (q0 (q6 (F (G nh)))) (Y7 [] qX) Fw
lemma Fq:a8 bs 11:=b4 (k6 Fx)
lemma Fy:V bo jB 10:=e7 (F (I nJ)) (E pX (E (Y 4031 oS) a5)) (by decide +kernel)
lemma Fz:V aK jC 9:=U (q6 (q6 (F (G nq)))) pX
lemma FA:V bo jC 10:=e7 (H (I nJ)) (E Fz (E vE a5)) (by decide +kernel)
lemma FB:a8 aT 8:=b4 (U (q0 (q6 (F (G nq)))) (a1 Bk))
lemma FC:V bo jz 10:=e7 (G (F nJ)) (E (Y 3583 oS) (E (Y 3583 tP) (E (Y 3583 qC) (E (Y 3583 FB) a5)))) (by decide +kernel)
lemma FD:V bo jy 10:=e7 (I (F nJ)) (E vN (E (Y 2047 oS) a5)) (by decide +kernel)
lemma FF:Z bo X 10 [aE,aW,aL,aV,aX]:=c0 (F (F nJ)) (E oS a5) (by decide +kernel)
lemma FG:Z bo X 10 [aW,aL,aV,aX]:=c8 aE (q0 (G (H ng))) (Y7 [aW,aL,aV,aX] FD) FF
lemma FH:Z bo X 10 [aL,aV,aX]:=c8 aW (q0 (q6 (G (H ng)))) (Y7 [aL,aV,aX] FC) FG
lemma FI:Z bo X 10 [aV,aX]:=c8 aL (q6 (q6 (G (H ng)))) (Y7 [aV,aX] FA) FH
lemma FJ:Z bo X 10 [aX]:=c8 aV (q0 (H (F ng))) (Y7 [aX] Fy) FI
lemma FK:Z bo X 10 []:=c8 aX (q0 (q6 (F (F ng)))) (Y7 [] Bi) FJ
lemma FE:a8 bo 10:=b4 (k6 FK)
lemma FL:V cq jB 10:=e7 (H (F nJ)) (E (Y 4031 oS) (E vs a5)) (by decide +kernel)
lemma FM:a8 fv 8:=b4 (U (q0 (F (G nq))) (a1 tZ))
lemma FN:V cq jC 10:=e7 (G (H nJ)) (E (Y 3967 oS) (E (Y 3967 tY) (E (Y 3967 xQ) (E (Y 3967 FM) (E rj a5))))) (by decide +kernel)
lemma FO:V cq jz 10:=U (q6 (q6 (H (G nq)))) FN
lemma FP:V cq jy 10:=e7 (I (H nJ)) (E (Y 2047 oS) (E (Y 2047 tY) (E (Y 2047 tQ) (E (Y 2047 xQ) (E qG a5))))) (by decide +kernel)
lemma FR:Z cq X 10 [aE,aW,aL,aV,aN]:=c0 (F (H nJ)) (E oS a5) (by decide +kernel)
lemma FT:Z cq X 10 [aW,aL,aV,aN]:=c8 aE (q0 (G (H ng))) (Y7 [aW,aL,aV,aN] FP) FR
lemma FU:Z cq X 10 [aL,aV,aN]:=c8 aW (q0 (q6 (G (H ng)))) (Y7 [aL,aV,aN] FO) FT
lemma FV:Z cq X 10 [aV,aN]:=c8 aL (q6 (q6 (G (H ng)))) (Y7 [aV,aN] FN) FU
lemma FW:Z cq X 10 [aN]:=c8 aV (q0 (H (F ng))) (Y7 [aN] FL) FV
lemma FX:Z cq X 10 []:=c8 aN (q6 (q6 (H (F ng)))) (Y7 [] Fc) FW
lemma FQ:a8 cq 10:=b4 (k6 FX)
lemma FY:a8 bQ 8:=b4 (U (q0 (q6 (H (G nq)))) (a1 pb))
lemma FZ:V aR jA 10:=e7 (H (H nJ)) (E ot (E (Y 4093 FY) (E (Y 4093 ol) (E (Y 4093 CQ) (E on a5))))) (by decide +kernel)
lemma F0:V ef jE 6:=U (q0 (H (G nq))) nY
lemma F1:V eh jE 3:=U (q6 (q6 (G (I nq)))) nP
lemma F2:V aR jE 10:=e7 (q6 (q6 (G nK))) (E ox (E F0 (E (Y 4091 CQ) (E F1 a5)))) (by decide +kernel)
lemma F3:a8 cd 8:=b4 (U (q0 (q6 (G (I nq)))) (a1 tZ))
lemma F4:V 9584640 jx 3:=U (q0 (G (I nq))) nP
lemma F5:V aR jx 10:=e7 (q0 (q6 (G nK))) (E oz (E (Y 4087 FY) (E (Y 4087 CQ) (E (Y 4087 F3) (E F4 a5))))) (by decide +kernel)
lemma Ga:V aR jG 10:=e7 (q0 (G nK)) (E oA (E (Y 4063 ol) (E (Y 4063 CQ) (E pn a5)))) (by decide +kernel)
lemma Gc:Z aR X 10 [aY,aO,aN,aU,aX]:=c0 (q6 (q6 (I nK))) (E oI a5) (by decide +kernel)
lemma Gd:Z aR X 10 [aO,aN,aU,aX]:=c8 aY (q6 (q6 (F (I nh)))) (Y7 [aO,aN,aU,aX] CB) Gc
lemma Ge:Z aR X 10 [aN,aU,aX]:=c8 aO (q0 (q6 (H (F ng)))) (Y7 [aN,aU,aX] Ga) Gd
lemma Gf:Z aR X 10 [aU,aX]:=c8 aN (q6 (q6 (H (F ng)))) (Y7 [aU,aX] F5) Ge
lemma Gg:Z aR X 10 [aX]:=c8 aU (q0 (F (F ng))) (Y7 [aX] F2) Gf
lemma Gh:Z aR X 10 []:=c8 aX (q0 (q6 (F (F ng)))) (Y7 [] FZ) Gg
lemma Gb:a8 aR 10:=b4 (k6 Gh)
lemma Gi:a8 fS 8:=b4 (U (q6 (q6 (I (I nq)))) (a1 pb))
lemma Gj:a8 gn 8:=b4 (U (q0 (q6 (I (I nq)))) (a1 oW))
lemma Gk:a8 38168309760 5:=b4 (U (q0 (I (I nq))) (a1 oc))
lemma Gl:a8 fa 5:=b4 (U (q6 (q6 (F (I nq)))) (a1 oc))
lemma Gm:a8 704817792 5:=b4 (U (q0 (q6 (F (I nq)))) (a1 oc))
lemma Gn:a8 gi 5:=b4 (U (q0 (F (I nq))) (a1 oc))
lemma Go:Z b3 (B 4030) 14 (B 4030):=f7 nL nM (q6 (q6 (H (I nq)))) nT
lemma Gp:Z b3 (B 3966) 14 (B 3966):=f7 nL nM (q0 (q6 (H (I nq)))) nU
lemma Gq:Z b3 (B 3838) 14 (B 3838):=f7 nL nM (q0 (H (I nq))) n2
lemma Gr:Z b3 (B 3582) 14 (B 3582):=f7 nL nM (q6 (q6 (G (F nq)))) n3
lemma Gs:Z b3 (B 3070) 14 (B 3070):=f7 nL nM (q0 (q6 (G (F nq)))) n7
lemma Gt:Z b3 jL 14 jL:=f7 nL nM (q0 (G (F nq))) n6
def Gv:List J:=[⟨aX,ds,dt,du,dv,dw,hW,0,hW,4467856773185⟩,⟨aU,cu,cv,cw,cx,cy,hX,0,hX,0x40041001040001041041040041⟩,⟨aN,dx,dy,dz,dA,dB,hY,0,hY,0x40041041000041040001041040⟩,⟨aP,cz,cA,cB,cC,cD,hZ,0,hZ,0x41001040001001041041001001⟩,⟨aO,cE,cF,cG,cH,cI,ia,0,ia,0x1040000001001001000041041⟩,⟨aV,dC,dD,dE,dF,dG,ib,0,ib,0x1040001001001001041001041⟩,⟨aL,cJ,cK,cL,cM,cN,ic,0,ic,0x40040040041040041041041041⟩,⟨aY,dH,dI,dJ,dK,dL,ie,0,ie,0x1000040000000041040001⟩,⟨aW,dM,dN,dO,dP,dQ,ig,0,ig,0x1000001001001041000041041⟩,⟨bu,dR,dS,dT,dU,dV,ii,0,ii,0x41001040001001041040041040⟩,⟨aE,cO,cP,cQ,cR,cS,ij,0,ij,0x40041041000041000041041041⟩]
lemma Gw:Gv=i8 b3 cr mW jD:=by rfl
abbrev Gx:List h8:=[⟨0,a0f 0x9689a79e8aa6aa49638e38a28a2 (e9 Gv),Gv⟩]
noncomputable abbrev GA:=u6 b3 cr cs ct 0x820820820820820820820820820
abbrev Gy:=Gx.flatMap (fun s=>k5 b3 ct 0x820820820820820820820820820 13 (true,s))
noncomputable abbrev Gz:=v7 b3 cr cs ct 0x820820820820820820820820820 13
lemma GB:(Gy.take 3).all (Gz)=true:=by decide +kernel
lemma GC:((Gy.drop 3).take 2).all (Gz)=true:=by decide +kernel
lemma GE:((Gy.drop 5).take 1).all (Gz)=true:=by decide +kernel
lemma GF:((Gy.drop 6).take 11).all (Gz)=true:=by decide +kernel
lemma GG:((Gy.drop 17).take 3).all (Gz)=true:=by decide +kernel
lemma GH:(Gy.drop 20).all (Gz)=true:=by decide +kernel
lemma GI:Gy.all (Gz)=true:=t5 GB (i4 GC (i4 GE (i4 GF (i4 GG GH))))
lemma GJ:Gx.all (GA 14)=true:=A6 b3 cr cs ct 0x820820820820820820820820820 11 Gx (by decide +kernel) GI
lemma Gu:Z b3 jD 14 jD:=Sa Gw (q0 (q6 (I nK))) (E (Y 4094 pM) (E (Y 4094 qR) (E qX (E (Y 4094 rf) (E rn (E rD (E rH (E rL (E (Y 4094 rP) (E qU (E (Y 4094 pB) (E oY (E (Y 4094 qH) (E qW (E (Y 4094 rQ) (E pR (E (Y 4094 rR) (E rU a5)))))))))))))))))) GJ
lemma GK:Z b3 (B 4029) 14 (B 4029):=f7 nL nM (q6 (q6 (I (F nq)))) rV
lemma GM:Z b3 (B 3965) 14 (B 3965):=f7 nL nM (q0 (q6 (I (F nq)))) rW
lemma GN:Z b3 (B 3837) 14 (B 3837):=f7 nL nM (q0 (I (F nq))) si
lemma GO:Z b3 jJ 14 jJ:=f7 nL nM (q6 (q6 (F (F nq)))) sh
lemma GP:Z b3 jK 14 jK:=f7 nL nM (q0 (q6 (F (F nq)))) nS
lemma GQ:Z b3 (B 2045) 14 (B 2045):=f7 nL nM (q0 (F (F nq))) sy
def GS:List J:=[⟨63,dW,dX,dY,dZ,d0,ik,0,ik,0x41041041001040041⟩,⟨aU,cu,cv,cw,cx,cy,il,0,il,0x1040041040040041041041041⟩,⟨aN,dx,dy,dz,dA,dB,im,0,im,0x41001001040041041⟩,⟨aP,cz,cA,cB,cC,cD,io,0,io,0x1001000041001001⟩,⟨aO,cE,cF,cG,cH,cI,ip,0,ip,0x1001040001041041041001040⟩,⟨aV,dC,dD,dE,dF,dG,iq,0,iq,0x1000001040041041041040001⟩,⟨aL,cJ,cK,cL,cM,cN,ir,0,ir,0x1000001001041040041041041⟩,⟨aY,dH,dI,dJ,dK,dL,it,0,it,0x40041000000040041041040⟩,⟨aW,dM,dN,dO,dP,dQ,iu,0,iu,0x1001040001041001000001041⟩,⟨bu,dR,dS,dT,dU,dV,iv,0,iv,0x1000041040040000041041⟩,⟨aE,cO,cP,cQ,cR,cS,iw,0,iw,0x1040040041001001041041041⟩]
lemma GT:GS=i8 b3 cr mX jA:=by rfl
abbrev GU:List h8:=[⟨0,a0f 0x25aaa9e99a39639648e38e28a2 (e9 GS),GS⟩]
noncomputable abbrev GX:=u6 b3 cr cs ct 0x20820820820820820820820820
abbrev GV:=GU.flatMap (fun s=>k5 b3 ct 0x20820820820820820820820820 13 (true,s))
noncomputable abbrev GW:=v7 b3 cr cs ct 0x20820820820820820820820820 13
lemma GY:(GV.take 6).all (GW)=true:=by decide +kernel
lemma GZ:(GV.drop 6).all (GW)=true:=by decide +kernel
lemma G8:GV.all (GW)=true:=t5 GY GZ
lemma Ha:GU.all (GX 14)=true:=A6 b3 cr cs ct 0x20820820820820820820820820 11 GU (by decide +kernel) G8
lemma GR:Z b3 jA 14 jA:=Sa GT (q0 (I nK)) (E (Y 4093 tN) (E (Y 4093 rf) (E (Y 4093 uQ) (E uV (E u5 (E u8 (E vd (E vg (E (Y 4093 vR) (E (Y 4093 wq) (E wx (E sQ (E sT (E wy (E wv (E oo (E wA a5))))))))))))))))) Ha
lemma Hb:Z b3 (B 4027) 14 (B 4027):=f7 nL nM (q6 (q6 (H (F nq)))) wB
lemma Hc:Z b3 (B 3963) 14 (B 3963):=f7 nL nM (q0 (q6 (H (F nq)))) wC
lemma Hd:Z b3 (B 3835) 14 (B 3835):=f7 nL nM (q0 (H (F nq))) wR
lemma He:Z b3 (B 3579) 14 (B 3579):=f7 nL nM (q6 (q6 (G (H nq)))) wS
lemma Hf:Z b3 (B 3067) 14 (B 3067):=f7 nL nM (q0 (q6 (G (H nq)))) wT
lemma Hg:Z b3 (B 2043) 14 (B 2043):=f7 nL nM (q0 (G (H nq))) wU
lemma Hh:Z b3 jE 14 jE:=f7 nL nM (q6 (q6 (I (H nq)))) wQ
lemma Hi:Z b3 (B 4023) 14 (B 4023):=f7 nL nM (q0 (q6 (I (H nq)))) wV
lemma Hj:Z b3 (B 3959) 14 (B 3959):=f7 nL nM (q0 (I (H nq))) w5
lemma Hk:Z b3 (B 3831) 14 (B 3831):=f7 nL nM (q6 (q6 (F (H nq)))) w6
lemma Hl:Z b3 jM 14 jM:=f7 nL nM (q0 (q6 (F (H nq)))) w4
lemma Hm:Z b3 jI 14 jI:=f7 nL nM (q0 (F (H nq))) n1
lemma Hn:Z b3 (B 2039) 14 (B 2039):=f7 nL nM (q6 (q6 (H (H nq)))) w7
def Hp:List J:=[⟨63,dW,dX,dY,dZ,d0,281474976972800,0,281474976972800,0x41041040041041001041⟩,⟨aX,ds,dt,du,dv,dw,ix,0,ix,0x40001040041041041⟩,⟨aU,cu,cv,cw,cx,cy,bD,0,bD,0x41041041041041040041⟩,⟨aP,cz,cA,cB,cC,cD,iy,0,iy,0x41001041041001⟩,⟨aO,cE,cF,cG,cH,cI,69809995777,0,69809995777,0x41041041040000041040⟩,⟨aV,dC,dD,dE,dF,dG,iz,0,iz,0x40041041041001041041⟩,⟨aL,cJ,cK,cL,cM,cN,iA,0,iA,0x41040041041041041041⟩,⟨aY,dH,dI,dJ,dK,dL,iB,0,iB,0x40041001041000040⟩,⟨aW,dM,dN,dO,dP,dQ,iC,0,iC,0x1001040040000041001⟩,⟨bu,dR,dS,dT,dU,dV,iD,0,iD,0x41040040041040041041⟩,⟨aE,cO,cP,cQ,cR,cS,iE,0,iE,0x1001001041041041⟩]
lemma Hq:Hp=i8 b3 cr mY jx:=by rfl
abbrev Hr:List h8:=[⟨0,a0f 0x9e79258e39238e38a28a2 (e9 Hp),Hp⟩]
noncomputable abbrev Hu:=u6 b3 cr cs ct 0x820820820820820820820
abbrev Hs:=Hr.flatMap (fun s=>k5 b3 ct 0x820820820820820820820 13 (true,s))
noncomputable abbrev Ht:=v7 b3 cr cs ct 0x820820820820820820820 13
lemma Hv:(Hs.take 7).all (Ht)=true:=by decide +kernel
lemma Hw:(Hs.drop 7).all (Ht)=true:=by decide +kernel
lemma Hx:Hs.all (Ht)=true:=t5 Hv Hw
lemma Hy:Hr.all (Hu 14)=true:=A6 b3 cr cs ct 0x820820820820820820820 11 Hr (by decide +kernel) Hx
lemma Ho:Z b3 jx 14 jx:=Sa Hq (q6 (q6 (F nK))) (E (Y 4087 tN) (E xC (E xG (E xM (E xP (E xW (E ta (E (Y 4087 yA) (E yB (E (Y 4087 zA) (E zW (E zZ (E (Y 4087 z3) (E (Y 4087 xY) a5)))))))))))))) Hy
lemma Hz:Z b3 (B 4015) 14 (B 4015):=f7 nL nM (q0 (q6 (H (H nq)))) Aw
lemma HA:Z b3 (B 3951) 14 (B 3951):=f7 nL nM (q0 (H (H nq))) Ax
lemma HB:Z b3 (B 3823) 14 (B 3823):=f7 nL nM (G (G nr)) Ay
lemma HC:Z b3 (B 3567) 14 (B 3567):=f7 nL nM (I (G nr)) Az
lemma HD:Z b3 (B 3055) 14 (B 3055):=f7 nL nM (F (G nr)) AA
lemma HE:Z b3 (B 2031) 14 (B 2031):=f7 nL nM (H (G nr)) AB
lemma HF:Z b3 jw 14 jw:=f7 nL nM (G (I nr)) Av
lemma HG:Z b3 (B 3999) 14 (B 3999):=f7 nL nM (I (I nr)) AC
lemma HH:Z b3 (B 3935) 14 (B 3935):=f7 nL nM (F (I nr)) AD
lemma HI:Z b3 (B 3807) 14 (B 3807):=f7 nL nM (H (I nr)) AE
lemma HJ:Z b3 (B 3551) 14 (B 3551):=f7 nL nM (q6 (q6 (F nr))) AF
lemma HK:Z b3 jH 14 jH:=f7 nL nM (q0 (q6 (F nr))) AO
lemma HL:Z b3 (B 2015) 14 (B 2015):=f7 nL nM (q0 (F nr)) A0
lemma HM:Z b3 jG 14 jG:=f7 nL nM (q6 (q6 (H nr))) AZ
def HO:List J:=[⟨63,dW,dX,dY,dZ,d0,iF,0,iF,0x1041041041040041⟩,⟨aX,ds,dt,du,dv,dw,iG,0,iG,0x1000040000001041040⟩,⟨aU,cu,cv,cw,cx,cy,iH,0,iH,0x1040040041041041041⟩,⟨aN,dx,dy,dz,dA,dB,iI,0,iI,0x41001000001001041⟩,⟨aP,cz,cA,cB,cC,cD,0x40000000000040,0,0x40000000000040,0x1041001041041041001⟩,⟨aO,cE,cF,cG,cH,cI,iJ,0,iJ,0x41041001040041041⟩,⟨aL,cJ,cK,cL,cM,cN,iK,0,iK,0x1001041041001041041⟩,⟨aY,dH,dI,dJ,dK,dL,iL,0,iL,0x1000040001040001041⟩,⟨aW,dM,dN,dO,dP,dQ,iM,0,iM,0x41000040041041041⟩,⟨bu,dR,dS,dT,dU,dV,iN,0,iN,0x40040040040001⟩,⟨aE,cO,cP,cQ,cR,cS,iO,0,iO,0x41001001041041040⟩]
lemma HP:HO=i8 b3 cr mZ jB:=by rfl
lemma HN:Z b3 jB 14 jB:=Sa HP (q0 (q6 (F nK))) (E A5 (E (Y 4031 Be) (E (Y 4031 uL) (E (Y 4031 Bq) (E Bu (E BE (E BF (E yE (E (Y 4031 tY) (E BG (E vs (E (Y 4031 tQ) (E BH a5))))))))))))) (by decide +kernel)
lemma HQ:Z b3 jC 14 jC:=f7 nL nM (q0 (q6 (H nr))) BO
def HS:List J:=[⟨63,dW,dX,dY,dZ,d0,iP,0,iP,0x1041040000041000041040000040040040041001041041040040040041041⟩,⟨aX,ds,dt,du,dv,dw,iQ,0,iQ,0x1001041041041041040041041041041001001041040041041041041001041⟩,⟨aU,cu,cv,cw,cx,cy,iR,0,iR,0x1001000041000041001001041041041041041041041041041041041041041⟩,⟨aN,dx,dy,dz,dA,dB,iS,0,iS,0x1041040000041001001041000041001001040040041001041041041040040⟩,⟨aP,cz,cA,cB,cC,cD,iT,0,iT,0x40001000040000041000001040000040001041001041001001001041001⟩,⟨aO,cE,cF,cG,cH,cI,iU,0,iU,0x1040000001040041040000001041041041040000001041041041041⟩,⟨aV,dC,dD,dE,dF,dG,iV,0,iV,0x40000040041000041041041001040041040041041041040001041041041⟩,⟨aL,cJ,cK,cL,cM,cN,iW,0,iW,0x1000041041040000040040041041041041041041041041041041041041041⟩,⟨aW,dM,dN,dO,dP,dQ,iX,0,iX,0x1040000001040001040000001041041000000000001040001041041⟩,⟨bu,dR,dS,dT,dU,dV,iY,0,iY,0x41041000041001001040041001041000000000001040041041040000001⟩,⟨aE,cO,cP,cQ,cR,cS,iZ,0,iZ,0x1041040000040041041041001041041041041041041041041041041041040⟩]
lemma HT:HS=i8 b3 cr m2 jv:=by rfl
abbrev HU:List h8:=[⟨0,a0f 0x259e79e79aa92aaa59259259659659649238e38e38e38e38e28a28a28a28a2 (e9 HS),HS⟩]
noncomputable abbrev HX:=u6 b3 cr cs ct 0x20820820820820820820820820820820820820820820820820820820820820
abbrev HV:=HU.flatMap (fun s=>k5 b3 ct 0x20820820820820820820820820820820820820820820820820820820820820 13 (true,s))
noncomputable abbrev HW:=v7 b3 cr cs ct 0x20820820820820820820820820820820820820820820820820820820820820 13
noncomputable abbrev HY:=v7 b3 cr cs ct 0x20820820820820820820820820820820820820820820820820820820820820 12
lemma HZ:(HV.take 1).all (HW)=true:=by decide +kernel
lemma H3:((HV.drop 1).take 4).all (HW)=true:=by decide +kernel
abbrev H4:=((HV.drop 5).take 1).flatMap (k5 b3 ct 0x20820820820820820820820820820820820820820820820820820820820820 12)
lemma H5:(H4.take 10).all (HY)=true:=by decide +kernel
lemma H6:((H4.drop 10).take 13).all (HY)=true:=by decide +kernel
lemma H7:(H4.drop 23).all (HY)=true:=by decide +kernel
lemma H8:H4.all (HY)=true:=t5 H5 (i4 H6 H7)
lemma H9:((HV.drop 5).take 1).all (HW)=true:=C6 b3 cr cs ct 0x20820820820820820820820820820820820820820820820820820820820820 10 ((HV.drop 5).take 1) (by decide +kernel) H8
lemma Ia:((HV.drop 6).take 1).all (HW)=true:=by decide +kernel
lemma Ib:((HV.drop 7).take 1).all (HW)=true:=by decide +kernel
lemma Ic:((HV.drop 8).take 1).all (HW)=true:=by decide +kernel
lemma Id:((HV.drop 9).take 1).all (HW)=true:=by decide +kernel
lemma Ie:((HV.drop 10).take 1).all (HW)=true:=by decide +kernel
abbrev If:=((HV.drop 11).take 1).flatMap (k5 b3 ct 0x20820820820820820820820820820820820820820820820820820820820820 12)
lemma Ig:(If.take 7).all (HY)=true:=by decide +kernel
lemma Ih:((If.drop 7).take 7).all (HY)=true:=by decide +kernel
lemma Ii:(If.drop 14).all (HY)=true:=by decide +kernel
lemma Ij:If.all (HY)=true:=t5 Ig (i4 Ih Ii)
lemma Ik:((HV.drop 11).take 1).all (HW)=true:=C6 b3 cr cs ct 0x20820820820820820820820820820820820820820820820820820820820820 10 ((HV.drop 11).take 1) (by decide +kernel) Ij
lemma Il:((HV.drop 12).take 1).all (HW)=true:=by decide +kernel
lemma Im:((HV.drop 13).take 1).all (HW)=true:=by decide +kernel
lemma In:((HV.drop 14).take 3).all (HW)=true:=by decide +kernel
lemma Io:((HV.drop 17).take 3).all (HW)=true:=by decide +kernel
lemma Ip:((HV.drop 20).take 1).all (HW)=true:=by decide +kernel
lemma Iq:((HV.drop 21).take 1).all (HW)=true:=by decide +kernel
lemma Ir:((HV.drop 22).take 2).all (HW)=true:=by decide +kernel
lemma Is:((HV.drop 24).take 1).all (HW)=true:=by decide +kernel
lemma It:((HV.drop 25).take 5).all (HW)=true:=by decide +kernel
lemma Iu:((HV.drop 30).take 1).all (HW)=true:=by decide +kernel
lemma Iv:((HV.drop 31).take 1).all (HW)=true:=by decide +kernel
lemma Iw:(HV.drop 32).all (HW)=true:=by decide +kernel
lemma Ix:HV.all (HW)=true:=t5 HZ (i4 H3 (i4 H9 (i4 Ia (i4 Ib (i4 Ic (i4 Id (i4 Ie (i4 Ik (i4 Il (i4 Im (i4 In (i4 Io (i4 Ip (i4 Iq (i4 Ir (i4 Is (i4 It (i4 Iu (i4 Iv Iw)))))))))))))))))))
lemma Iy:HU.all (HX 14)=true:=A6 b3 cr cs ct 0x20820820820820820820820820820820820820820820820820820820820820 11 HU (by decide +kernel) Ix
lemma HR:Z b3 jv 14 jv:=Sa HT (q0 (F nK)) (E BV (E Bd (E pL (E B4 (E up (E B5 (E B6 (E re (E (Y 3839 uQ) (E B7 (E Cc (E Ce (E Cf (E Bc (E Cg (E uo (E Ci (E Cm (E CB (E (Y 3839 oS) (E (Y 3839 xH) (E CE (E CH (E CJ (E CM (E CP (E (Y 3839 CQ) (E CX (E CY (E (Y 3839 pJ) (E (Y 3839 CZ) (E pK (E (Y 3839 zY) (E DA (E BU (E pA (E (Y 3839 pE) (E CU (E (Y 3839 DB) (E DC (E DD a5))))))))))))))))))))))))))))))))))))))))) Iy
def IA:List J:=[⟨63,dW,dX,dY,dZ,d0,281544769933312,0,281544769933312,4398063550529⟩,⟨aX,ds,dt,du,dv,dw,4399137030145,0,4399137030145,281543696453696⟩,⟨aU,cu,cv,cw,cx,cy,4467839733760,0,4467839733760,281474993750081⟩,⟨aN,dx,dy,dz,dA,dB,281543696449600,0,281543696449600,4399137034241⟩,⟨aP,cz,cA,cB,cC,cD,281543696191552,0,281543696191552,4399137292289⟩,⟨aO,cE,cF,cG,cH,cI,17039360,0,17039360,285942816444481⟩,⟨aV,dC,dD,dE,dF,dG,1074008064,0,1074008064,285941759475777⟩,⟨aL,cJ,cK,cL,cM,cN,4467856511040,0,4467856511040,281474976972801⟩,⟨aY,dH,dI,dJ,dK,dL,285942833483840,0,285942833483840,1⟩,⟨bu,dR,dS,dT,dU,dV,285941742960640,0,285941742960640,1090523201⟩,⟨aE,cO,cP,cQ,cR,cS,68719476737,0,68719476737,285874114007104⟩]
lemma IB:IA=i8 b3 cr m6 jz:=by rfl
lemma Iz:Z b3 jz 14 jz:=Sa IB (q6 (q6 (H nK))) (E DH (E DL (E DM (E B9 (E xT (E DN (E DO (E DP (E AS a5))))))))) (by decide +kernel)
def ID:List J:=[⟨63,dW,dX,dY,dZ,d0,i6,0,i6,0x1040040041001001041041⟩,⟨aX,ds,dt,du,dv,dw,ja,0,ja,0x40001000000041041001040⟩,⟨aU,cu,cv,cw,cx,cy,68719476800,0,68719476800,0x41041041041040041041001⟩,⟨aN,dx,dy,dz,dA,dB,jb,0,jb,0x40001001041041041041⟩,⟨aP,cz,cA,cB,cC,cD,jc,0,jc,0x40041041041001041040041⟩,⟨aO,cE,cF,cG,cH,cI,jd,0,jd,0x41000041040041040041041⟩,⟨aV,dC,dD,dE,dF,dG,je,0,je,0x1040040041000000000041⟩,⟨aL,cJ,cK,cL,cM,cN,jf,0,jf,0x41001040000001041041041⟩,⟨aY,dH,dI,dJ,dK,dL,jg,0,jg,0x1000001000040041001⟩,⟨aW,dM,dN,dO,dP,dQ,jh,0,jh,0x41040001040041001041041⟩,⟨aE,cO,cP,cQ,cR,cS,ji,0,ji,0x41041041040041041040⟩]
lemma IE:ID=i8 b3 cr m9 jF:=by rfl
abbrev IF:List h8:=[⟨0,a0f 0x9669669669659a58e38a28a2 (e9 ID),ID⟩]
noncomputable abbrev II:=u6 b3 cr cs ct 0x820820820820820820820820
abbrev IG:=IF.flatMap (fun s=>k5 b3 ct 0x820820820820820820820820 13 (true,s))
noncomputable abbrev IH:=v7 b3 cr cs ct 0x820820820820820820820820 13
lemma IJ:(IG.take 5).all (IH)=true:=by decide +kernel
lemma IK:((IG.drop 5).take 3).all (IH)=true:=by decide +kernel
lemma IL:((IG.drop 8).take 1).all (IH)=true:=by decide +kernel
lemma IM:((IG.drop 9).take 3).all (IH)=true:=by decide +kernel
lemma IN:((IG.drop 12).take 4).all (IH)=true:=by decide +kernel
lemma IP:((IG.drop 16).take 8).all (IH)=true:=by decide +kernel
lemma IQ:(IG.drop 24).all (IH)=true:=by decide +kernel
lemma IR:IG.all (IH)=true:=t5 IJ (i4 IK (i4 IL (i4 IM (i4 IN (i4 IP IQ)))))
lemma IS:IF.all (II 14)=true:=A6 b3 cr cs ct 0x820820820820820820820820 11 IF (by decide +kernel) IR
lemma IC:Z b3 jF 14 jF:=Sa IE (q0 (q6 (H nK))) (E DS (E DV (E (Y 3071 rf) (E (Y 3071 EU) (E E1 (E E2 (E E5 (E (Y 3071 rM) (E E8 (E E9 (E (Y 3071 Ew) (E (Y 3071 Fa) (E Af (E Fb (E pd (E wz a5)))))))))))))))) IS
lemma IT:Z b3 jy 14 jy:=f7 nL nM (q0 (H nr)) sx
def IV:List J:=[⟨63,dW,dX,dY,dZ,d0,jj,0,jj,0x41000001041001000041040041041040001041041001041041001041041⟩,⟨aX,ds,dt,du,dv,dw,jk,0,jk,0x1001000040000000040001041000001041040041040040041041040041041⟩,⟨aU,cu,cv,cw,cx,cy,jl,0,jl,0x40041041041001041041041001041041041041001041041040041041041041⟩,⟨aN,dx,dy,dz,dA,dB,jm,0,jm,0x41000040001001001001000001041041041041040040041041001041001041⟩,⟨aP,cz,cA,cB,cC,cD,jn,0,jn,0x41040041040041040041000000041040000041041001041001040041040041⟩,⟨aO,cE,cF,cG,cH,cI,jo,0,jo,0x1041041000040041041040041000000041041041041041041041041041000⟩,⟨aV,dC,dD,dE,dF,dG,jp,0,jp,0x41040001041041001040040001040001041041041000001041041041041⟩,⟨aL,cJ,cK,cL,cM,cN,jq,0,jq,0x1041001040041041041041000041041041041041041041041041041041041⟩,⟨aY,dH,dI,dJ,dK,dL,jr,0,jr,0x40000001001001000001001000000040001000000001041040000041041001⟩,⟨aW,dM,dN,dO,dP,dQ,js,0,js,0x1001040040040000040000041041001041041041041041041041041041040⟩,⟨bu,dR,dS,dT,dU,dV,jt,0,jt,0x41041001000041001000041041040001040000000001041041041000000041⟩,⟨aE,cO,cP,cQ,cR,cS,ju,0,ju,0x41040040041000041041000001041041041041041040041041041041041041⟩]
lemma IW:IV=i8 b3 cr nd (B 4095):=by rfl
abbrev IX:List h8:=[⟨0,a0f 0xa259659a8a289a6a259a5a28a269659658e38e38e38e38a28a28a28a28a28a2 (e9 IV),IV⟩]
noncomputable abbrev I0:=u6 b3 cr cs ct 0x820820820820820820820820820820820820820820820820820820820820820
abbrev IY:=IX.flatMap (fun s=>k5 b3 ct 0x820820820820820820820820820820820820820820820820820820820820820 13 (true,s))
noncomputable abbrev IZ:=v7 b3 cr cs ct 0x820820820820820820820820820820820820820820820820820820820820820 13
lemma I1:(IY.take 3).all (IZ)=true:=by decide +kernel
lemma I2:((IY.drop 3).take 4).all (IZ)=true:=by decide +kernel
lemma I3:((IY.drop 7).take 2).all (IZ)=true:=by decide +kernel
lemma I4:((IY.drop 9).take 5).all (IZ)=true:=by decide +kernel
lemma I5:((IY.drop 14).take 1).all (IZ)=true:=by decide +kernel
lemma I6:((IY.drop 15).take 1).all (IZ)=true:=by decide +kernel
lemma I7:((IY.drop 16).take 2).all (IZ)=true:=by decide +kernel
lemma I8:((IY.drop 18).take 4).all (IZ)=true:=by decide +kernel
lemma I9:((IY.drop 22).take 1).all (IZ)=true:=by decide +kernel
lemma Ja:((IY.drop 23).take 1).all (IZ)=true:=by decide +kernel
lemma Jb:((IY.drop 24).take 4).all (IZ)=true:=by decide +kernel
lemma Jc:((IY.drop 28).take 2).all (IZ)=true:=by decide +kernel
lemma Jd:((IY.drop 30).take 4).all (IZ)=true:=by decide +kernel
lemma Je:((IY.drop 34).take 10).all (IZ)=true:=by decide +kernel
lemma Jf:(IY.drop 44).all (IZ)=true:=by decide +kernel
lemma Jg:IY.all (IZ)=true:=t5 I1 (i4 I2 (i4 I3 (i4 I4 (i4 I5 (i4 I6 (i4 I7 (i4 I8 (i4 I9 (i4 Ja (i4 Jb (i4 Jc (i4 Jd (i4 Je Jf)))))))))))))
lemma Jh:IX.all (I0 14)=true:=A6 b3 cr cs ct 0x820820820820820820820820820820820820820820820820820820820820820 11 IX (by decide +kernel) Jg
lemma IU:Z b3 (B 4095) 14 (B 4095):=Sa IW (q0 (H nK)) (E (Y 4095 tg) (E (Y 4095 tN) (E (Y 4095 Be) (E (Y 4095 pM) (E (Y 4095 Fi) (E (Y 4095 uL) (E (Y 4095 qR) (E (Y 4095 Bq) (E (Y 4095 Fq) (E (Y 4095 rf) (E (Y 4095 EU) (E (Y 4095 uQ) (E (Y 4095 zA) (E (Y 4095 qJ) (E (Y 4095 FE) (E (Y 4095 vR) (E (Y 4095 FQ) (E (Y 4095 uE) (E (Y 4095 Gb) (E (Y 4095 qQ) (E (Y 4095 Gi) (E (Y 4095 s3) (E (Y 4095 xQ) (E (Y 4095 xU) (E (Y 4095 rM) (E (Y 4095 pC) (E (Y 4095 oe) (E (Y 4095 wp) (E (Y 4095 Gj) (E (Y 4095 tP) (E (Y 4095 Cj) (E (Y 4095 Gk) (E (Y 4095 x1) (E (Y 4095 pB) (E (Y 4095 Gl) (E (Y 4095 Gm) (E (Y 4095 Gn) (E (Y 4095 tQ) (E (Y 4095 wq) (E (Y 4095 Fa) (E (Y 4095 Fm) (E (Y 4095 oV) a5)))))))))))))))))))))))))))))))))))))))))) Jh
abbrev Ji:List ℕ:=[4030,3966,3838,3582,3070,2046,4094,4029,3965,3837,3581,3069,2045,4093,4027,3963,3835,3579,3067,2043,4091,4023,3959,3831,3575,3063,2039,4087,4015,3951,3823,3567,3055,2031,4079,3999,3935,3807,3551,3039,2015,4063,4031,3967,3839,3583,3071,2047,4095]
lemma Jj:a4 b3 h9 cs ct 0 0 14 []=true:=by decide +kernel
lemma Jk:(l7 ct 0 0 14 [] b3 (i8 b3 h9 [] X)).all (fun s=>Ji.any (fun m=>s.ws.map J.tt==B m))=true:=by decide +kernel
lemma Jl:a8 b3 14:=Up Jj nL Jk (E Go (E Gp (E Gq (E Gr (E Gs (E Gt (E Gu (E GK (E GM (E GN (E GO (E GP (E GQ (E GR (E Hb (E Hc (E Hd (E He (E Hf (E Hg (E Hh (E Hi (E Hj (E Hk (E Hl (E Hm (E Hn (E Ho (E Hz (E HA (E HB (E HC (E HD (E HE (E HF (E HG (E HH (E HI (E HJ (E HK (E HL (E HM (E HN (E HQ (E HR (E Iz (E IC (E IT (E IU a5)))))))))))))))))))))))))))))))))))))))))))))))))
abbrev Jm:List (Nat×Nat):=[]
abbrev Jn:Nat:=11568012483
lemma Jo:Jn≠0/\Jn≠b3:=by decide +kernel
lemma Jp:u4 (Ek.map (fun p=>(Jn:ℕ).testBit (6*p.1.val+p.2.val)))=Jn:=by decide +kernel
lemma Jq:k4 Jm b3=b3:=by decide +kernel
lemma Jr:k4 Jm Jn=h9&&&b3:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Js:(E6 b3).image (k4 Jm)=E6 b3:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,X3 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(11568012483:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,i9 b3 (E6 b3) (f6 v9 i):=by
  intro i;by_cases h:i < 12
  . have hm:=a08.mp Wi i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,a0e,a1c] at hm
    rcases hm with (h0 | h1) | hmem
    . exact a0d h0
    . exact a0c (a0d h1)
    . by_cases hx0:f6 v9 i=0
      . exact a0d hx0
      . by_cases hx1:f6 v9 i=b3
        . exact a0c (a0d hx1)
        . obtain ⟨u,hu,heq⟩:=a0i.mp hmem
          exact a0c (a0c (a0k.mpr ⟨a0j.mpr (a0i.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact a0d (Uv Em (a1i h))
 have hfin:f6 (G7 C.gates v9) C.output=Jn:=by
  rw [← Jp,f6,Vm,List.map_map]
  congr 1;unfold v9;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=M4 (nu2:=1) (Vn Jn C.gates hF Jo.1 Jo.2 12 v9 (E6 b3) Em Xk hinv C.output hfin) hs (by rw [Rz];exact hN)
 have moved:=Ct Jm b3 Jn 14 1 (E6 b3) hb
 rw [Jq,Jr,Js] at moved
 exact Jl moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem Jt (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (11568012483:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124897__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Ju:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[3,7]⟩,⟨.or,[4,9]⟩,⟨.or,[5,11]⟩,⟨.or,[1,14]⟩,⟨.or,[1,13]⟩,⟨.or,[0,15]⟩,⟨.or,[12,14]⟩,⟨.or,[10,14]⟩,⟨.not,[18]⟩,⟨.or,[2,6]⟩,⟨.and,[20,21]⟩,⟨.and,[12,17]⟩,⟨.and,[16,19]⟩,⟨.or,[22,23]⟩,⟨.or,[24,25]⟩],26⟩
theorem Jv:PEqualNP.MetaComplexity.FanInTwo Ju:=by
 intro g hg
 simp only [Ju,a0l,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124897__k15_aux
open PEqualNP.Outside.V_meta_124897__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124897__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11568012483 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11568012483 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Ju, Jv, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => Jt C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
