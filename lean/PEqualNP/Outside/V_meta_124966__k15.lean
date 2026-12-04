import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
namespace PEqualNP.Outside.V_meta_124966__k15_aux
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP/Outside/V_meta_125166__k14.lean (PR #141645),Apache-2.0,
PEqualNP/Outside/V_meta_125361__k14.lean (PR #142044,Junko Tambo),Apache-2.0,
and PEqualNP/Outside/V_meta_124847__k14.lean (PR #142075,Uwe Schwarz),Apache-2.0,
extended to exact notBudget<=1 (ONE-NOT-POR-SWAR-COVER OPT5-Lawine).
-/
noncomputable section
open Nat (beq_eq ble_eq)
open Or (inl inr)
abbrev W:=List
abbrev ac:=Bool
abbrev ad:=Finset
lemma ae:(false=true)=False:=Bool.false_eq_true
lemma af(a b:Bool):((a||b)=true)=(a=true\/b=true):=Bool.or_eq_true a b
lemma ag{a b:Bool}:((a&&b)=true)↔(a=true/\b=true):=Bool.and_eq_true_iff
lemma ah(a b:Bool):((a&&b)=true)=(a=true/\b=true):=Bool.and_eq_true a b
lemma ai:(!true)=false:=rfl
lemma aj:(!false)=true:=rfl
lemma ak(b:Bool):(true&&b)=b:=Bool.true_and b
lemma al(b:Bool):(false&&b)=false:=Bool.false_and b
lemma an(b:Bool):(true||b)=true:=Bool.true_or b
lemma ao(b:Bool):(false||b)=b:=Bool.false_or b
lemma ap(b:Bool):(b&&true)=b:=Bool.and_true b
lemma aq{α:Type*}{l1 l2:List α}{p:α->Bool}:(l1++l2).any p=(l1.any p||l2.any p):=List.any_append
lemma ar(x y i:ℕ):(x&&&y).testBit i=(x.testBit i&&y.testBit i):=Nat.testBit_and x y i
lemma au(x y i:ℕ):(x|||y).testBit i=(x.testBit i||y.testBit i):=Nat.testBit_or x y i
lemma aw{x y:ℕ}(h:∀i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma ax(n i:ℕ):(2^n-1).testBit i=decide (i<n):=Nat.testBit_two_pow_sub_one n i
lemma ay(x y i:ℕ):(x^^^y).testBit i=xor (x.testBit i) (y.testBit i):=Nat.testBit_xor x y i
lemma az{α β:Type*}{f:α->β}{l:List α}{b:β}:b∈l.map f↔∃a∈l,f a=b:=List.mem_map
lemma aF{α:Type*}[DecidableEq α]{s:List α}{a:α}:a∈s.toFinset↔a∈s:=List.mem_toFinset
lemma aN{α:Type*}{a b:α}{l:List α}:a∈b::l↔a=b\/a∈l:=List.mem_cons
lemma bc{α:Type*}{p:α->Bool}:[].any p=false:=rfl
lemma bd{α:Type*}(s t u:List α):s++t++u=s++(t++u):=List.append_assoc s t u
lemma be{α:Type*}{a:α}{as:List α}:(a::as).reverse=as.reverse++[a]:=List.reverse_cons
lemma bf{α:Type*}{a:α}{l:List α}:(a::l).Nodup↔a∉l/\l.Nodup:=List.nodup_cons
lemma bg{α:Type*}{a:α}{as:List α}:(a::as).length=as.length+1:=rfl
lemma bh{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}:a∈insert b s↔a=b\/a∈s:=Finset.mem_insert
lemma bi{α:Type*}{s:Finset α}{p:α->Prop}[DecidablePred p]{a:α}:a∈s.filter p↔a∈s/\p a:=Finset.mem_filter
lemma bj{α:Type*}{a b:α}:a∈({b}:Finset α)↔a=b:=Finset.mem_singleton
lemma bk(a b c:ℕ):a|||b|||c=a|||(b|||c):=Nat.or_assoc a b c
lemma bl(a b:ℕ):a|||b=b|||a:=Nat.or_comm a b
lemma bn(a b c:ℕ):a&&&b&&&c=a&&&(b&&&c):=Nat.and_assoc a b c
lemma bo(a b:ℕ):a&&&b=b&&&a:=Nat.and_comm a b
lemma bp{α:Type*}{a:α}{s t:List α}:a∈s++t↔a∈s\/a∈t:=List.mem_append
lemma bq(b:Bool):(b||false)=b:=Bool.or_false b
lemma br(b:Bool):(b&&false)=false:=Bool.and_false b
lemma bs{α β γ:Type*}{f:β->γ}{g:α->β}:(f∘g)=(fun x=>f (g x)):=rfl
lemma bt{α:Type*}{l:List α}{p:α->Bool}:(l.all p=true)↔∀x∈l,p x=true:=List.all_eq_true
lemma bu{α:Type*}[BEq α][LawfulBEq α]{a:α}{l:List α}:l.contains a=true↔a∈l:=List.contains_iff_mem
lemma bv{α:Type*}[DecidableEq α]{a:α}{s:Finset α}(h:a∉s):(insert a s).card=s.card+1:=Finset.card_insert_of_notMem h
lemma bw{α:Type*}[DecidableEq α](s:Finset α){t:Finset α}{a:α}(h:a∈t):a∈s∪t:=Finset.mem_union_right s h
lemma bx{α:Type*}[DecidableEq α]{s:Finset α}(t:Finset α){a:α}(h:a∈s):a∈s∪t:=Finset.mem_union_left t h
lemma bz{α:Type*}{l:List α}{p:α->Bool}:l.any p=true↔∃x∈l,p x=true:=List.any_eq_true
lemma bL{α β:Type*}{f:α->β}{a:α}{l:List α}:(a::l).map f=f a::l.map f:=rfl
lemma bR{α:Type*}[DecidableEq α]{l:List α}(h:l.Nodup):l.toFinset.card=l.length:=List.toFinset_card_of_nodup h
lemma ca{α:Type*}{p:α->Bool}{l:List α}{a:α}:a∈l.filter p↔a∈l/\p a=true:=List.mem_filter
lemma cb{α β:Type*}(f:α->β){l:List α}:(l.map f).length=l.length:=List.length_map f
lemma cc{α:Type*}{l:List α}{n:ℕ}(h:n<l.length):l[n]∈l:=List.getElem_mem h
lemma cd{α:Type*}(a:α):({a}:Finset α).card=1:=Finset.card_singleton a
lemma ce{α:Type*}[DecidableEq α](a:α){s t:Finset α}(h:s⊆t):insert a s⊆insert a t:=Finset.insert_subset_insert a h
lemma cf{α:Type*}[DecidableEq α](s t:Finset α):(s∪t).card<=s.card+t.card:=Finset.card_union_le s t
lemma cg{α:Type*}[DecidableEq α](a:α)(s:Finset α):a∈insert a s:=Finset.mem_insert_self a s
lemma ch{α:Type*}{a:α}(y:α){l:List α}(h:a∈l):a∈y::l:=List.mem_cons_of_mem y h
lemma ci{α:Type*}{a:α}{as bs:List α}:(a::as)++bs=a::(as++bs):=rfl
lemma cj(b:Bool):((!b)=true)=(b=false):=Bool.not_eq_true' b
lemma cl{m n k:ℕ}(h:m<k*n):m/k<n:=Nat.div_lt_of_lt_mul h
lemma cm(x:ℕ):x&&&x=x:=Nat.and_self x
lemma cn(n m:ℕ):n^(m+1)=n^m*n:=Nat.pow_succ n m
lemma co(n m:ℕ):n*m=m*n:=Nat.mul_comm n m
lemma cp(i:ℕ):(0:ℕ).testBit i=false:=Nat.zero_testBit i
lemma cq{α:Type*}(l:List α):[]++l=l:=rfl
lemma cr{α:Type*}[DecidableEq α]{s1 s2:Finset α}:s2⊆s1∪s2:=Finset.subset_union_right
lemma cs(x:ℕ):x|||0=x:=Nat.or_zero x
lemma ct{α:Type*}[DecidableEq α](a:α)(s:Finset α):(insert a s).card<=s.card+1:=Finset.card_insert_le a s
lemma cu{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}:a∈s.erase b↔a≠b/\a∈s:=Finset.mem_erase
lemma cv{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}(h:a∈s):a∈insert b s:=Finset.mem_insert_of_mem h
lemma cw{α:Type*}{l:List α}{n:ℕ}{d:α}:l.getD n d=(l[n]?).getD d:=List.getD_eq_getElem?_getD
lemma cx{α:Type*}{l:List α}{i:ℕ}(h:i<l.length):l[i]?=some l[i]:=List.getElem?_eq_getElem h
lemma cy{a b:ℕ}(h:¬a<b):b<=a:=Nat.le_of_not_lt h
lemma cz{α:Type*}[DecidableEq α]{s t:Finset α}:Disjoint s t↔∀{a},a∈s->a∉t:=Finset.disjoint_left
lemma da{a:ℕ}{l:List ℕ}:(a::l).sum=a+l.sum:=List.sum_cons
lemma db{n:ℕ}:n<=1↔n=0\/n=1:=Nat.le_one_iff_eq_zero_or_eq_one
lemma dc{n m:ℕ}(h:n+1<m+1):n<m:=Nat.lt_of_succ_lt_succ h
lemma dd{α:Type*}(a:α):a∈({a}:Finset α):=Finset.mem_singleton_self a
lemma de{α:Type*}(s:Finset α):s⊆s:=Finset.Subset.refl s
lemma df{b:Bool}:b=false↔b≠true:=Bool.eq_false_iff
open Nat (lor land xor beq ble sub add succ shiftRight)
open Bool (false_eq_true or_eq_true and_eq_true and_eq_true_iff)
open List (mem_map mem_cons mem_append mem_reverse any_append any_nil all_cons all_append all_reverse length_append length_cons length_nil)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->ad α) (uop:α->ad α) (goal:α)
def k7:ℕ->ℕ->ad α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>k7 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,k7 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,k7 k (nu - 1) (insert z av))
def m8:ℕ->ℕ->ad α->ad α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>m8 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,m8 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,m8 u (un - 1) (insert z d) av)
def Fy (isU:ac) (A:ad α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def q5 (isU:ac) (s:ad α) (z:α) (s':ad α):Prop:=∃ A d:ad α,Fy bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def i9:ℕ->W α->ad α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (q5 bop uop false s z s'/\i9 nu zs s') \/
   (0 < nu/\q5 bop uop true s z s'/\i9 (nu - 1) zs s')
variable {bop uop goal}
lemma B9 {k d nu2:ℕ} {av:ad α} (h:k7 bop uop goal k d av) (f:d<=nu2) :
  k7 bop uop goal k nu2 av:=by
 induction k generalizing d nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e f)
  . exact inr (inl ⟨a,ha,b,hb,g,z,hz,ih tail f⟩)
  . exact inr (inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
lemma K1 {k n d nu2:ℕ} {av:ad α} (h:k7 bop uop goal k d av)
  (f:k<=n) (e:d<=nu2):k7 bop uop goal n nu2 av:=by
 have h1:k7 bop uop goal k nu2 av:=B9 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact inl ih
lemma F2 {k nu:ℕ} {av1 av2:ad α} (h:k7 bop uop goal k nu av1) (d:av1 ⊆ av2) :
  k7 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact d h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact inl (ih e d)
  . exact inr (inl ⟨a,d ha,b,d hb,g,z,hz,ih tail (ce z d)⟩)
  . exact inr (inr ⟨f,a,d ha,z,hz,ih tail (ce z d)⟩)
lemma X3 {u un:ℕ} {d av1 av2:ad α}
  (h:m8 bop uop u un d av1) (f:av2 ⊆ av1):m8 bop uop u un d av2:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with e | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨g,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact inr (inr ⟨g,a,ha,z,hz,ih tail⟩)
lemma Ez {u un m mn:ℕ} {d av:ad α}
  (hr:m8 bop uop u un d av) (hb:k7 bop uop goal m mn av) :
  k7 bop uop goal (u+m) (un+mn) d:=by
 induction u generalizing un d with
 | zero=>simpa using B9 (F2 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw[Nat.succ_add];rcases hr with e | ⟨a,ha,b,hb',g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb',g,z,hz,ih tail⟩)
  . have f:un - 1+mn=un+mn - 1:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,f ▸ ih tail⟩)
lemma Ek {u un:ℕ} {d av:ad α} (h:m8 bop uop u un d av) :
 m8 bop uop (u+1) un d av:=inl h
lemma En {u un:ℕ} {d av:ad α} (h:m8 bop uop u un d av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (i:a≠b) (hz:z ∈ bop a b) :
  m8 bop uop (u+1) un d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inl ⟨a,h ha,b,h hb,i,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,g,w,hw,tail⟩ | ⟨f,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,g,w,hw,ih tail⟩)
  . exact inr (inr ⟨f,x,hx,w,hw,ih tail⟩)
lemma Eo {u un:ℕ} {d av:ad α} (h:m8 bop uop u un d av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  m8 bop uop (u+1) (un+1) d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inr ⟨Nat.zero_lt_succ un,a,h ha,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . have g:(un - 1)+1=un:=by omega
    exact inr (inr ⟨Nat.zero_lt_succ un,x,hx,w,hw,by simpa[g] using ih tail⟩)
lemma Ei {u un:ℕ} {h s s':ad α} {z:α} {isU:ac}
  (hr:m8 bop uop u un h s) (hs:q5 bop uop isU s z s') :
  m8 bop uop (u+1) (un+isU.toNat) h s':=by
 rcases hs with ⟨A,f,g,_,d,rfl⟩;have e:f ⊆ s:=d ▸ cr
 cases isU with
 | false =>
  rcases g with ⟨a,b,i,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);have hb:b ∈ s:=d ▸ bx _ (by simp);simpa using X3 (En hr ha hb i hz) (ce z e)
 | true =>
  rcases g with ⟨a,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);simpa using X3 (Eo hr ha hz) (ce z e)
lemma Ej {d nu2:ℕ} {zs:W α} {s:ad α}
  (h:i9 bop uop goal d zs s) (g:d<=nu2) :
  i9 bop uop goal nu2 zs s:=by
 induction zs generalizing d nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',inl ⟨f,ih e g⟩⟩
  . exact ⟨s',inr ⟨by omega,f,ih e (by omega)⟩⟩
lemma Ex {k nu:ℕ} {av:ad α} (h:k7 bop uop goal k nu av) :
  ∃ zs:W α,zs.length<=k/\∃ s ⊆ av,i9 bop uop goal nu zs s:=by
 induction k generalizing nu av with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with l | ⟨a,ha,b,hb,n,z,hz,tail⟩ | ⟨m,a,ha,z,hz,tail⟩
  . obtain ⟨zs,e,s,hs,i⟩:=ih l;exact ⟨zs,Nat.le_succ_of_le e,s,hs,i⟩
  . obtain ⟨zs,e,t,ht,i⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le e,t,sub,i⟩
    . have g:z ∈ t:=by
       by_contra hn;apply sub;intro u hu;rcases bh.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have f:z ∉ av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht);let d:=t.erase z
      have j:d ⊆ av:=by
       intro u hu;have hu':=cu.mp hu;exact (bh.mp (ht hu'.2)).resolve_left hu'.1
      let s:ad α:=({a,b}:ad α) ∪ d;have hs:s ⊆ av:=Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) j
      refine ⟨z::zs,Nat.succ_le_succ e,s,hs,insert z d,
       inl ⟨⟨{a,b},d,⟨a,b,n,rfl,hz⟩,fun hm=>f (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa[d,Finset.insert_erase g] using i
  . obtain ⟨zs,e,t,ht,i⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le e,t,sub,Ej i (by omega)⟩
    . have g:z ∈ t:=by
       by_contra hn;apply sub;intro u hu;rcases bh.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have f:z ∉ av:=fun hh=>sub ((Finset.insert_eq_of_mem hh) ▸ ht);let d:=t.erase z
      have j:d ⊆ av:=by
       intro u hu;have hu':=cu.mp hu;exact (bh.mp (ht hu'.2)).resolve_left hu'.1
      let s:ad α:={a} ∪ d;have hs:s ⊆ av:=Finset.union_subset (Finset.singleton_subset_iff.mpr ha) j
      refine ⟨z::zs,Nat.succ_le_succ e,s,hs,insert z d,
       inr ⟨m,⟨{a},d,⟨a,rfl,hz⟩,fun hm=>f (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa[d,Finset.insert_erase g] using i
lemma Ed {nu:ℕ} {zs:W α} {s:ad α} (h:i9 bop uop goal nu zs s) :
  k7 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact dd goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,d,rfl⟩,g⟩ | ⟨j,⟨A,e,i,_,d,rfl⟩,g⟩⟩
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,b,k,rfl,hz⟩
    exact inr (inl ⟨a,d ▸ bx _ (by simp),
     b,d ▸ bx _ (by simp),k,z,hz,F2 hb f⟩)
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,rfl,hz⟩;exact inr (inr ⟨j,a,d ▸ bx _ (by simp),z,hz,F2 hb f⟩)
lemma o3 {nu:ℕ} {zs:W α} {s:ad α} (h:i9 bop uop goal nu zs s) :
  s.card<=zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,_⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1;simp only[bg];omega
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu ⊢;omega
lemma Wy (D:α->Prop) (hd:D goal)
  (g:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (f:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:W α} {s:ad α} (h:i9 bop uop goal nu zs s):∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,d⟩ |
            ⟨_,⟨A,e,⟨a,rfl,hz⟩,_,rfl,rfl⟩,d⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih d;rcases bh.mp hw with rfl | hw
    . rcases g a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . obtain ⟨w,hw,hD⟩:=ih d;rcases bh.mp hw with rfl | hw
    . exact ⟨a,bx _ (by simp),f a w hz hD⟩
    . exact ⟨w,bw _ hw,hD⟩
lemma Wz (D:α->Prop) (hd:D goal)
  (e:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:W α} {s:ad α} (h:i9 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,f⟩ | ⟨d,_,_⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih f;rcases bh.mp hw with rfl | hw
    . rcases e a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . exact absurd d (Nat.not_lt_zero 0)
lemma Y0 (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:W α} {s:ad α} (h:i9 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,hz⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=o3 g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];simp only[bg] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih g hcard';rcases bh.mp hw with rfl | hw
    . rcases i a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=o3 g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ) (goal:ℕ)
def J7 (isU:ac) (ls:ℕ) (s:ad ℕ) (z:ℕ) (s':ad ℕ):Prop:=∃ A d:ad ℕ,Fy bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def n3:ℕ->ℕ->W ℕ->ad ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (J7 bop uop false ls s z s'/\n3 nu z zs s') \/
   (0 < nu/\J7 bop uop true ls s z s'/\n3 (nu - 1) z zs s')
variable {bop uop goal}
lemma n8 {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ} (h:n3 bop uop goal nu ls zs s) :
  i9 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,f,_,hz,hs,hs'⟩,e⟩ | ⟨g,⟨A,d,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',inl ⟨⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',inr ⟨g,⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
lemma Xf {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ}
  (h:n3 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  n3 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,i,j,e,hs,rfl⟩,g⟩ | ⟨_,⟨A,d,i,_,e,hs,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o3 (n8 g);rw[bv f] at ht;rcases i with ⟨a,b,k,rfl,hz⟩;have hu:=cf ({a,b}:ad ℕ) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];rw[hs] at hc;simp only[bg] at hc;omega
    exact ⟨insert z d,inl ⟨⟨{a,b},d,⟨a,b,k,rfl,hz⟩,j,e,hs,rfl⟩,ih g hcard'⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o3 (n8 g);rw[bv f] at ht;rcases i with ⟨a,rfl,_⟩;have hu:=cf ({a}:ad ℕ) d;rw[hs] at hc;simp only[cd,bg] at hu hc;omega
lemma Yf {k j:ac} {s0 s1 i2:ad ℕ} {z1 z2:ℕ}
  (h1:q5 bop uop k s0 z1 s1) (h2:q5 bop uop j s1 z2 i2)
  (v:¬ J7 bop uop j z1 s1 z2 i2) :
  (∃ s' ⊆ s0,q5 bop uop k s' z1 i2) \/
  (z2 < z1/\∃ sm,q5 bop uop j s0 z2 sm/\q5 bop uop k sm z1 i2):=by
 rcases h1 with ⟨A1,r1,t,i,hs0,hs1⟩;rcases h2 with ⟨A2,r2,s,g,hs1',u⟩;have y:z1≠z2:=fun he=>g (hs1 ▸ he ▸ cg _ _)
 have o:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  v ⟨A2,r2,s,hc,g,hs1',u⟩
 have f:z1 ∉ A2:=fun hm=>o (inr (inl hm))
 have z:z2 < z1:=by
  have hle:z2<=z1:=cy (fun h=>o (inr (inr h)));omega
 have q:z1 ∈ r2:=by
  have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ cg _ _;exact (Finset.mem_union.mp hm).resolve_left f
 let Q:=r2.erase z1;have r:z1 ∉ Q:=Finset.notMem_erase z1 r2;have e:r2=insert z1 Q:=(Finset.insert_erase q).symm;have n:z1 ∉ r1:=fun hm=>i (hs0 ▸ bw _ hm)
 have d:r1=A2 ∪ Q:=by
  ext x
  have w:x ∈ insert z1 r1<->x ∈ insert z1 (A2 ∪ Q):=by
   have:insert z1 r1=A2 ∪ insert z1 Q:=by rw[<- hs1,hs1',<- e]
   rw[this,Finset.union_insert]
  by_cases hx:x=z1
  . subst hx;simp[n,f,r]
  . simpa[bh,hx] using w
 by_cases m:z2 ∈ s0
 . left;have l:z2 ∉ r1:=fun hm=>g (hs1 ▸ cv hm);have p:z2 ∈ A1:=(Finset.mem_union.mp (hs0 ▸ m)).resolve_right l;refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,t,?_,?_,?_⟩
   . rw[hs0,d];exact Finset.union_subset_union_right cr
   . intro hm;exact i (hs0 ▸ (Finset.union_subset_union_right (d ▸ cr)) hm)
   . ext x;simp only[Finset.mem_union,bh];constructor
     . rintro (h | h)
       . exact inl h
       . exact inr (inr h)
     . rintro (h | rfl | h)
       . exact inl h
       . exact inl p
       . exact inr h
   . rw[u,e,Finset.insert_comm]
 . right
   refine ⟨z,insert z2 (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,s,m,?_,rfl⟩,
    ⟨A1,insert z2 Q,t,?_,?_,?_⟩⟩
   . rw[hs0,d];ext x;simp only[Finset.mem_union];tauto
   . intro hm;rcases bh.mp hm with he | hm'
     . exact y he
     . exact i (hs0 ▸ (Finset.union_subset_union_right (d ▸ cr)) hm')
   . rw[Finset.union_insert]
   . rw[u,e,Finset.insert_comm]
def G0:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\G0 xs ys)
 | _,_=>False
lemma Xe (d:W ℕ) {xs ys:W ℕ} (h:G0 xs ys) :
  G0 (d++xs) (d++ys):=by
 induction d with
 | nil=>exact h
 | cons a d ih=>exact inr ⟨rfl,ih⟩
lemma Yr:∀ (t:ℕ) (P:W ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ G0 ys xs:=by
 intro t;induction t with
 | zero =>
  intro P ⟨xs,e,hP⟩;have hx:xs=[]:=List.eq_nil_of_length_eq_zero e;subst hx;exact ⟨[],rfl,hP,fun ys h _=>by rw[List.eq_nil_of_length_eq_zero h];exact id⟩
 | succ t ih =>
  intro P l
  classical
  have d:∃ a:ℕ,∃ tl:W ℕ,tl.length=t/\P (a::tl):=by
   rcases l with ⟨xs,e,hP⟩
   cases xs with
   | nil=>simp at e
   | cons a tl=>exact ⟨a,tl,succ.inj e,hP⟩
  let a0:=Nat.find d;have ha0:∃ tl:W ℕ,tl.length=t/\P (a0::tl):=Nat.find_spec d;obtain ⟨tl0,g,i,f⟩:=ih (fun tl=>P (a0::tl)) ha0;refine ⟨a0::tl0,by simp[g],i,fun ys h k j=>?_⟩
  cases ys with
  | nil=>simp at h
  | cons b yt =>
   rcases j with hlt | ⟨rfl,hlex'⟩
   . exact Nat.find_min d hlt ⟨yt,succ.inj h,k⟩
   . exact f yt (succ.inj h) k hlex'
def r4 (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ):ℕ->W ℕ->ad ℕ->ad ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (q5 bop uop false s0 z sm/\r4 bop uop un zs sm s) \/
   (0 < un/\q5 bop uop true s0 z sm/\r4 bop uop (un - 1) zs sm s)
lemma Xp {u1 u2:ℕ} {p q:W ℕ} {s0 s1 i2:ad ℕ}
  (h1:r4 bop uop u1 p s0 s1) (h2:r4 bop uop u2 q s1 i2) :
  r4 bop uop (u1+u2) (p++q) s0 i2:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Yg {un:ℕ} {isU:ac} {p:W ℕ} {s0 s1 i2:ad ℕ} {z:ℕ}
  (h1:r4 bop uop un p s0 s1) (h2:q5 bop uop isU s1 z i2) :
  r4 bop uop (un+isU.toNat) (p++[z]) s0 i2:=by
 apply Xp h1
 cases isU with
 | false=>exact ⟨i2,inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨i2,inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Wq {u1 u2:ℕ} {p q:W ℕ} {s0 s1:ad ℕ}
  (h1:r4 bop uop u1 p s0 s1) (h2:i9 bop uop goal u2 q s1) :
  i9 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Xb {un:ℕ} {p:W ℕ} {e s0 s:ad ℕ}
  (j:s0 ⊆ e) (h:r4 bop uop un p s0 s) :
  m8 bop uop p.length un e s:=by
 have go:∀ (p:W ℕ) (u un0 un1:ℕ) (s1 i2:ad ℕ),
   m8 bop uop u un0 e s1->r4 bop uop un1 p s1 i2 ->
   m8 bop uop (u+p.length) (un0+un1) e i2:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 i2 hr f;rcases f with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 i2 hr f;rcases f with ⟨sm,⟨i,g⟩ | ⟨hpos,i,g⟩⟩
   . have hr':=Ei hr i;have d:=ih (u+1) un0 un1 sm i2 (by simpa using hr') g;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
   . have hr':=Ei hr i;have d:=ih (u+1) (un0+1) (un1 - 1) sm i2 (by simpa using hr') g;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw[k] at d;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
 simpa using go p 0 0 un s0 s j h
lemma Wt:∀ (L:W ℕ) (un:ℕ) (z1:ℕ) (f s:ad ℕ),
  r4 bop uop un (L++[z1]) f s ->
  ∃ (g:ac) (d:ℕ) (e:ad ℕ),
   d+g.toNat=un/\r4 bop uop d L f e/\q5 bop uop g e z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 f s hr;simp only[cq] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨m,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,f,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,f,by simp only[Bool.toNat_true];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 f s hr;rcases hr with ⟨sm,⟨l,h⟩ | ⟨m,l,h⟩⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp un z1 sm s h;exact ⟨g,d,e,j,⟨sm,inl ⟨l,i⟩⟩,k⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp (un - 1) z1 sm s h;exact ⟨g,d+1,e,by omega,⟨sm,inr ⟨Nat.zero_lt_succ _,l,by simpa using i⟩⟩,k⟩
lemma Xn {m t:ℕ} {ze s0:ad ℕ} {g:W ℕ} (hs0:s0 ⊆ ze)
  (z0:∀ zs,zs.length < t->∀ s ⊆ ze,¬ i9 bop uop goal m zs s)
  (z:∀ ys,ys.length=t->(∃ s' ⊆ ze,i9 bop uop goal m ys s')->¬ G0 ys g) :
  ∀ (k:W ℕ) (l:W ℕ) (h f:ℕ) (s:ad ℕ),
   h+f<=m ->
   l++k=g ->
   g.length=t ->
   r4 bop uop h l s0 s ->
   i9 bop uop goal f k s ->
   n3 bop uop goal f (l.getLastD 0) k s:=by
 intro k;induction k with
 | nil=>intro l h f s _ _ _ _ zl;exact zl
 | cons z2 k ih =>
  intro l h f s hsum j v x zl
  have mk_step:∀ (n:ac) (i:ℕ) (d:ad ℕ),
    n.toNat+i<=f ->
    q5 bop uop n s z2 d ->
    i9 bop uop goal i k d ->
    J7 bop uop n (l.getLastD 0) s z2 d /\
    n3 bop uop goal i z2 k d:=by
   intro n i d hnu2 p e
   have zn:J7 bop uop n (l.getLastD 0) s z2 d:=by
    cases zj:l.reverse with
    | nil =>
     have hp:l=[]:=List.reverse_eq_nil_iff.mp zj;subst hp;rcases p with ⟨A,zt,zz,hz,hs,hs'⟩;exact ⟨A,zt,zz,inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:l=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse zj;simpa using this
     have zq:l.getLastD 0=z1:=by rw[hp];simp
     rw[zq];by_contra zx
     obtain ⟨q,zf,zg,hu_eq,u,zu⟩ :=
      Wt prev_rev.reverse h z1 s0 s (hp ▸ x)
     rcases Yf zu p zx with ⟨s',hs'sub,o⟩ | ⟨x1,sm,zc,zb⟩
     . have zm:m8 bop uop prev_rev.reverse.length zf ze s' :=
        X3 (Xb hs0 u) hs'sub
       have w:i9 bop uop goal (q.toNat+i) (z1::k) s':=by
        cases q with
        | false=>exact ⟨d,inl ⟨o,by simpa using e⟩⟩
        | true=>exact ⟨d,inr ⟨by simp only[Bool.toNat_true];omega,o,by simpa using e⟩⟩
       have zr:k7 bop uop goal (1+k.length) (q.toNat+i) s':=by
        simpa[Nat.add_comm] using Ed w
       have zi:k7 bop uop goal (prev_rev.reverse.length+(1+k.length)) m ze :=
        B9 (Ez zm zr) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zv,zk⟩:=Ex zi
       have zp:zs'.length < t:=by
        rw[<- j,hp] at v;simp only[length_append,bg,length_nil] at v;omega
       exact z0 zs' zp s_w zv zk
     . let ys:=prev_rev.reverse++(z2::z1::k)
       have y:i9 bop uop goal (n.toNat+(q.toNat+i)) (z2::z1::k) zg:=by
        have h1:i9 bop uop goal (q.toNat+i) (z1::k) sm:=by
         cases q with
         | false=>exact ⟨d,inl ⟨zb,by simpa using e⟩⟩
         | true=>exact ⟨d,inr ⟨by simp only[Bool.toNat_true];omega,zb,by simpa using e⟩⟩
        cases n with
        | false=>exact ⟨sm,inl ⟨zc,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[Bool.toNat_true];omega,zc,by simpa using h1⟩⟩
       have zh:i9 bop uop goal m ys s0 :=
        Ej (Wq u y) (by omega)
       have zd:ys.length=t:=by
        rw[<- j,hp] at v;simp only[ys,length_append,bg,length_nil] at v ⊢;omega
       have zy:G0 ys g:=by
        have x2:g=prev_rev.reverse++(z1::z2::k):=by rw[<- j,hp];simp
        rw[x2];exact Xe prev_rev.reverse (inl x1)
       exact z ys zd ⟨s0,hs0,zh⟩ zy
   have hreach':r4 bop uop (h+n.toNat) (l++[z2]) s0 d:=Yg x p;have heq':(l++[z2])++k=g:=by simpa[bd] using j
   have hlast':(l++[z2]).getLastD 0=z2:=by simp
   have r:=ih (l++[z2]) (h+n.toNat) i d (by omega) heq' v hreach' e;rw[hlast'] at r;exact ⟨zn,r⟩
  rcases zl with ⟨d,⟨p,e⟩ | ⟨zw,p,e⟩⟩
  . obtain ⟨zo,za⟩:=mk_step false f d (by simp) p e;exact ⟨d,inl ⟨zo,za⟩⟩
  . obtain ⟨zo,za⟩:=mk_step true (f - 1) d (by simp;omega) p e;exact ⟨d,inr ⟨zw,zo,za⟩⟩
lemma Yj {k nu:ℕ} {g:ad ℕ} (h:k7 bop uop goal k nu g) :
  ∃ zs:W ℕ,zs.length<=k/\∃ s ⊆ g,n3 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨m,q,s0,hs0,l⟩:=Ex h
 have j:∃ t:ℕ,∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i9 bop uop goal nu zs s :=
  ⟨m.length,m,rfl,s0,hs0,l⟩
 let t:=Nat.find j;have o:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,hs0,l⟩) q;have i:∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i9 bop uop goal nu zs s:=Nat.find_spec j
 have e:∀ zs,zs.length < t->∀ s ⊆ g,¬ i9 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min j r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,d,⟨s,hs,n⟩,f⟩ :=
  Yr t (fun xs=>∃ s ⊆ g,i9 bop uop goal nu xs s) i
 refine ⟨zs,d ▸ o,s,hs,?_⟩;have p:=Xn hs e f zs [] 0 nu s (by omega) rfl d ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
lemma aE {β:Type} (L:W β) (f:β->ac) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw[<- List.take_append_drop c L,all_append,h1,h2];rfl
lemma aS {β:Type} (L:W β) (f:β->ac) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,h1,h2'];rfl
lemma I9 {β:Type} {L:W β} {f:β->ac} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 aE L f c h1 h2
lemma n7 {β:Type} {L:W β} {f:β->ac} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 aS L f s c h1 h2
lemma a3 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma aH {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(aN.mp h).elim (fun e=>e ▸ ha) (hl _)
lemma Q0 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:W α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=bR hn;rw[hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Ft {α:Type} {a b:α} {ws:W α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
  ∃ l0 l1 d,ws=l0++(a::(l1++(b::d)))\/ws=l0++(b::(l1++(a::d))):=by
 induction ws with
 | nil=>simp at ha
 | cons x xs ih =>
  simp only[aN] at ha hb;rcases ha with rfl | ha'
  . rcases hb with rfl | hb'
    . exact absurd rfl e
    . obtain ⟨l1,d,rfl⟩:=List.append_of_mem hb';exact ⟨[],l1,d,inl rfl⟩
  . rcases hb with rfl | hb'
    . obtain ⟨l1,d,rfl⟩:=List.append_of_mem ha';exact ⟨[],l1,d,inr rfl⟩
    . obtain ⟨l0,l1,d,h | h⟩:=ih ha' hb'
      . exact ⟨x::l0,l1,d,inl (by simp[h])⟩
      . exact ⟨x::l0,l1,d,inr (by simp[h])⟩
end Lists
section BitPacked
lemma h9 (a b:ℕ):land a b=a&&&b:=rfl
lemma i7 (a b:ℕ):lor a b=a|||b:=rfl
lemma r6 (a b:ℕ):xor a b=a^^^b:=rfl
lemma g3 {α:Type} (f t:α) (c:ac) :
  (Bool.rec (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c<;>rfl
def c7 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma S0 (x l:ℕ):c7 x l=(x/64^l) % 64:=by
 unfold c7;have e:(63:ℕ)=2^6 - 1:=by decide
 have d:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[Nat.shiftRight_eq_div_pow,e,Nat.and_two_pow_sub_one_eq_mod,d]
lemma o8 (x:ℕ):c7 x 0=x % 64:=by rw[S0];simp
lemma o7 (x l:ℕ):c7 x (l+1)=c7 (x/64) l:=by
 rw[S0,S0,Nat.div_div_eq_div_mul,cn,co]
lemma u8 (x y l:ℕ):c7 (x&&&y) l=c7 x l&&&c7 y l:=by
 unfold c7;apply aw;intro r;simp only[ar,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma o9 (x y l:ℕ):c7 (x|||y) l=c7 x l|||c7 y l:=by
 unfold c7;apply aw;intro r;simp only[ar,au,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma X7:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c7 x l+c7 y l < 64) ->
  x+y < 64^L/\∀ l < L,c7 (x+y) l=c7 x l+c7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have j:x=0:=by simp at hx;omega
  have i:y=0:=by simp at hy;omega
  subst j i;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64+y % 64 < 64:=by simpa[o8] using d 0 (Nat.zero_lt_succ L)
  have e:∀ l < L,c7 (x/64) l+c7 (y/64) l < 64:=fun l hl=>by
   simpa[o7] using d (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e;have h:(x+y)/64=x/64+y/64:=by omega
  have g:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[cn,co]
    omega
  . cases l with
    | zero=>rw[o8,o8,o8,g]
    | succ l=>rw[o7,o7,o7,h];exact f l (dc hl)
lemma l8:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c7 y l<=c7 x l) ->
  x - y < 64^L/\∀ l < L,c7 (x - y) l=c7 x l - c7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have j:y=0:=by simp at hy;omega
  subst m j;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy g;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:y % 64<=x % 64:=by simpa[o8] using g 0 (Nat.zero_lt_succ L)
  have d:∀ l < L,c7 (y/64) l<=c7 (x/64) l:=fun l hl=>by
   simpa[o7] using g (l+1) (Nat.succ_lt_succ hl)
  obtain ⟨hlt',e⟩:=ih (x/64) (y/64) hx' hy' d
  have hge_div:y/64<=x/64:=by
   by_contra n;have o:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,c7 b l<=c7 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=cl (by simpa[cn,co] using ha);have hb':b/64 < 64^k:=cl (by simpa[cn,co] using hb);have hhd:b % 64<=a % 64:=by simpa[o8] using h 0 (Nat.zero_lt_succ k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa[o7] using h (l+1) (Nat.succ_lt_succ hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' d) (Nat.not_le_of_gt o)
  have i:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw[o8,o8,o8,f]
  | succ l=>rw[o7,o7,o7,i];exact e l (dc hl)
def f8:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f8 L
def l4 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*l4 K rest
lemma u6:∀ (L x:ℕ),x < 64^L ->
  (x&&&f8 L=f8 L<->∀ l < L,32<=c7 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have g:x=0:=by simp at hx;omega
  subst g;simp[f8]
 | succ L ih =>
  intro x hx;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx)
  have e:∀ a b:ℕ,(a&&&b=b)<->(a % 64&&&b % 64=b % 64/\(a/64)&&&(b/64)=b/64):=by
   intro a b;constructor
   . intro h;constructor
     . apply aw;intro r;have d:(64:ℕ)=2^6:=by decide
       rw[ar,d,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
       by_cases hr:r < 6
       . simp only[hr,decide_true,ak];rw[<- ar,h]
       . simp[hr]
     . apply aw;intro r;have d:(64:ℕ)=2^6:=by decide
       rw[ar,d,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,<- ar,h]
   . rintro ⟨hlo,hhi⟩;apply aw;intro r
     by_cases hr:r < 6
     . have d:(64:ℕ)=2^6:=by decide
       have h1:=congrArg (fun n=>n.testBit r) hlo;rw[ar,d,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow] at h1;simp only[hr,decide_true,ak] at h1;rw[ar];exact h1
     . have d:(64:ℕ)=2^6:=by decide
       have hr':r=(r - 6)+6:=by omega
       have h1:=congrArg (fun n=>n.testBit (r - 6)) hhi;rw[ar,d,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow] at h1;rw[hr',ar];exact h1
  rw[e];unfold f8;have hm:(32+64*f8 L) % 64=32:=by omega
  have hd:(32+64*f8 L)/64=f8 L:=by omega
  rw[hm,hd,ih (x/64) hx'];have f:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw[f (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,i⟩ l hl
    cases l with
    | zero=>rw[o8];exact h0
    | succ l=>rw[o7];exact i l (dc hl)
  . intro h;exact ⟨by simpa[o8] using h 0 (Nat.zero_lt_succ L),
     fun l hl=>by simpa[o7] using h (l+1) (Nat.succ_lt_succ hl)⟩
lemma Q2 (K:ℕ) (d:W (ℕ×ℕ))
  (hK:K<=30) (h:∀ p ∈ d,1<=p.2/\p.2<=19+K) :
  l4 K d < 64^d.length /\
  ∀ l < d.length,c7 (l4 K d) l=32+K - (d.getD l (0,0)).2:=by
 induction d with
 | nil=>exact ⟨by simp[l4],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=h p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>h q (ch _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold l4;refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];omega
  . cases l with
    | zero=>rw[o8];simp only[List.getD_cons_zero];omega
    | succ l =>
     rw[o7];have g:((32+K - p.2)+64*l4 K e)/64=l4 K e:=by omega
     rw[g];simpa[List.getD_cons_succ] using f l (dc hl)
lemma u5 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Ah {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma S4 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma Yx {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Xw {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Yi {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Yy {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Zd {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma t0 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have d:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[d] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def n4:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*n4 n
lemma Y7 (L:ℕ):n4 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold n4;rw[cn,co];omega
lemma J0 (L l:ℕ) (hl:l < L):c7 (n4 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold n4
  cases l with
  | zero=>rw[o8];omega
  | succ l =>
   rw[o7];have d:(1+64*n4 L)/64=n4 L:=by omega
   rw[d];exact ih l (dc hl)
lemma Ws (L:ℕ):f8 L=32*n4 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f8 n4;rw[ih];omega
lemma Ya (L:ℕ):shiftRight (f8 L) 5=n4 L:=by
 change (f8 L)>>>5=n4 L;rw[Nat.shiftRight_eq_div_pow,Ws];have d:(2:ℕ)^5=32:=by decide
 rw[d,Nat.mul_div_cancel_left _ (by decide)]
lemma K4 (x y l:ℕ):c7 (x^^^y) l=c7 x l^^^c7 y l:=by
 unfold c7;apply aw;intro r;simp only[ar,ay,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Fg {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have d:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[d] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Et:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c7 x l=c7 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64=y % 64:=by simpa[o8] using d 0 (Nat.zero_lt_succ L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa[o7] using d (l+1) (Nat.succ_lt_succ hl))
  omega
lemma Ze {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Zl {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Z0 (a b:ℕ):a<=a|||b:=by
 have go:∀ k x y:ℕ,x < 2^k->y < 2^k->(x|||y)=x+(y&&&(x^^^(x|||y))):=by
  intro k;induction k with
  | zero=>intro x y hx hy;simp at hx hy;subst hx hy;rfl
  | succ k ih =>
   intro x y hx hy;have hx':x/2 < 2^k:=cl (by simpa[cn,co] using hx);have hy':y/2 < 2^k:=cl (by simpa[cn,co] using hy);have hih:=ih (x/2) (y/2) hx' hy'
   have hd1:(x|||y)/2=(x/2)|||(y/2):=by
    apply aw;intro r;simp only[Nat.testBit_div_two,au]
   have hd2:(y&&&(x^^^(x|||y)))/2=(y/2)&&&((x/2)^^^((x/2)|||(y/2))):=by
    apply aw;intro r;simp only[Nat.testBit_div_two,ar,ay,au]
   have h1:∀ n:ℕ,n % 2=(n.testBit 0).toNat:=by
    intro n;rw[Nat.testBit_zero];rcases Nat.mod_two_eq_zero_or_one n with h | h<;>simp[h]
   have hm:(x|||y) % 2=x % 2+(y&&&(x^^^(x|||y))) % 2:=by
    rw[h1,h1,h1,au,ar,ay,au]
    cases x.testBit 0<;>cases y.testBit 0<;>decide
   omega
 have d:max a b < 2^(max a b+1) :=
  Nat.lt_trans (Nat.lt_succ_self (max a b)) (Nat.lt_two_pow_self)
 have h:=go (max a b+1) a b
  (lt_of_le_of_lt (le_max_left a b) d)
  (lt_of_le_of_lt (le_max_right a b) d)
 omega
lemma Y6 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply aw;intro r;simp only[au,ar]
  cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact Z0 (a&&&b) a
lemma Eu (a b:ℕ):a&&&b<=b:=by
 rw[bo];exact Y6 b a
end BitPacked
section MaskOps
def e7 (M a b:ℕ):ad ℕ:=({a&&&b,a|||b}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def g2 (M a:ℕ):ad ℕ:=({M^^^a}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def j9 (M:ℕ) (av:ad ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Fq (M a b:ℕ):e7 M a b=e7 M b a:=by
 simp[e7,bo,bl,Finset.pair_comm]
lemma r3 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply aw;intro r;simp only[ar]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma t5 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply aw;intro r;simp only[ar,au]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma J8 {M M':ℕ} (d:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) d;simp only[ar,ay] at hm ⊢;revert hm;cases M'.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma z4 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only[ar,au] at hm ⊢;revert hm;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Ep {M M':ℕ} (av:ad ℕ) {a b z:ℕ}
  (ha:j9 M' av (a&&&M')) (hb:j9 M' av (b&&&M'))
  (hz:z ∈ e7 M a b) :
  j9 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e7 M' a' b'):=by
 simp only[e7,bi,bh,bj] at hz
 by_cases h0:z&&&M'=0
 . exact inl (inl h0)
 . by_cases h1:z&&&M'=M'
   . exact inl (inr (inl h1))
   . rcases hz.1 with rfl | rfl
     . rw[r3] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . simp[ha0] at h0
       . left;rw[ha1,bo,r3];simpa[cm] using hb
       . rcases hb with hb0 | hb1 | d
         . simp[hb0] at h0
         . left;rw[hb1,bn,cm];exact inr (inr e)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,cm];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
     . rw[t5] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . left;rw[ha0,Nat.zero_or];exact hb
       . rw[ha1,bl,z4 (by rw[bn,cm])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | d
         . left;rw[hb0,cs];exact inr (inr e)
         . rw[hb1,z4 (by rw[bn,cm])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
lemma Eq {M M':ℕ} (d:M'&&&M=M') (av:ad ℕ) {a z:ℕ}
  (ha:j9 M' av (a&&&M')) (hz:z ∈ g2 M a) :
  j9 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ g2 M' a'):=by
 simp only[g2,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;rw[J8 d];rcases ha with ha0 | ha1 | e
 . left;right;left;simp[ha0]
 . left;left;simp[ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact inl (inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact inl (inr (inl h1))
     . exact inr ⟨a&&&M',e,bi.mpr ⟨dd _,h0,h1⟩⟩
def g1 (M' w:ℕ):ac:=decide (w&&&M'=0\/w&&&M'=M')
lemma u7 (M' w:ℕ):g1 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold g1;simp
lemma Eb {M M' f:ℕ} (z2:M'&&&M=M')
  (zd:f&&&M'≠0) (zc:f&&&M'≠M') :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ) (av:ad ℕ),
   i9 (e7 M) (g2 M) f nu zs s ->
   (∀ w ∈ s,j9 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>g1 M' w=true)).card<=zs.length /\
    k7 (e7 M') (g2 M') (f&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z0 n;change s={f} at z0;subst z0
  have zf:g1 M' f=false:=by
   cases h:g1 M' f
   . rfl
   . rcases (u7 M' f).mp h with h0 | h1
     . exact absurd h0 zd
     . exact absurd h1 zc
  have zg:({f}:ad ℕ).filter (fun w=>g1 M' w=true)=∅:=by
   ext x;simp only[bi,bj,Finset.notMem_empty,iff_false,not_and];rintro rfl;simp[zf]
  refine ⟨0,by simp[zg],?_⟩;rcases n f (dd _) with h0 | h1 | hm
  . exact absurd h0 zd
  . exact absurd h1 zc
  . exact hm
 | cons z zs ih =>
  intro nu s av z0 n
  rcases z0 with ⟨s',⟨⟨A,d,⟨a,b,hab,rfl,hz⟩,v,hs,rfl⟩,u⟩ |
            ⟨ze,⟨A,d,⟨a,rfl,hz⟩,v,hs,rfl⟩,u⟩⟩
  . have za:z ∉ d:=fun hm=>v (hs ▸ bw _ hm)
    have e:∀ w ∈ d,j9 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have z1:b ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have p:=n b z1
    have g:(s.filter (fun w=>g1 M' w=true)).card <=
      (d.filter (fun w=>g1 M' w=true)).card +
      (if g1 M' a=true then 1 else 0)+(if g1 M' b=true then 1 else 0):=by
     rw[hs,Finset.filter_union]
     have hu:=cf (({a,b}:ad ℕ).filter (fun w=>g1 M' w=true))
      (d.filter (fun w=>g1 M' w=true))
     have hpair:(({a,b}:ad ℕ).filter (fun w=>g1 M' w=true)).card <=
       (if g1 M' a=true then 1 else 0)+(if g1 M' b=true then 1 else 0):=by
      rw[Finset.filter_insert,Finset.filter_singleton];split_ifs
      . exact le_trans (ct _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z d).filter (fun w=>g1 M' w=true)).card =
      (d.filter (fun w=>g1 M' w=true)).card+(if g1 M' z=true then 1 else 0):=by
     rw[Finset.filter_insert];split_ifs with hf
     . rw[bv (fun hm=>za (bi.mp hm).1)]
     . simp
    have r:g1 M' a=true->g1 M' b=true->g1 M' z=true:=by
     intro j l;rw[u7] at j l ⊢;simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
     . rw[r3];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[t5];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases t:g1 M' a=true\/g1 M' b=true\/g1 M' z=true
    . have i:j9 M' av (z&&&M'):=by
       rcases t with j | l | y
       . rcases (u7 M' a).mp j with h0 | h1
         . simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r3,h0];left;simp
           . rw[t5,h0,Nat.zero_or];exact p
         . simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r3,h1,bo,bn,cm];exact p
           . rw[t5,h1,bl,z4 (by rw[bn,cm])];right;left;rfl
       . rcases (u7 M' b).mp l with h0 | h1
         . simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r3,h0];left;simp
           . rw[t5,h0,cs];exact k
         . simp only[e7,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r3,h1,bn,cm];exact k
           . rw[t5,h1,z4 (by rw[bn,cm])];right;left;rfl
       . rcases (u7 M' z).mp y with h0 | h1
         . exact inl h0
         . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,j9 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z d) av u hinv';refine ⟨m',?_,hb'⟩;simp only[bg]
      cases j:g1 M' a<;>cases l:g1 M' b
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . have y:=r j l;simp only[j,l,y,↓reduceIte] at g hcard_s';omega
    . push Not at t
      obtain ⟨j,l,y⟩:=t;have hfa':g1 M' a=false:=df.mpr j;have hfb':g1 M' b=false:=df.mpr l;have hfz':g1 M' z=false:=df.mpr y;simp only[hfa',hfb',hfz',ae,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Ep av k p hz with i | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z d,j9 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z d,j9 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases bh.mp hw with rfl | hw'
         . exact inr (inr (cg _ _))
         . rcases e w hw' with h0 | h1 | hm
           . exact inl h0
           . exact inr (inl h1)
           . exact inr (inr (cv hm))
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z d) (insert (z&&&M') av) u hinv'
        exact ⟨m'+1,by simp only[bg];omega,
         inr (inl ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have za:z ∉ d:=fun hm=>v (hs ▸ bw _ hm)
    have e:∀ w ∈ d,j9 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have zb:z=M^^^a:=(bj.mp (bi.mp hz).1)
    have o:g1 M' z=g1 M' a:=by
     rw[zb,Bool.eq_iff_iff,u7,u7,J8 z2];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa[<- Nat.xor_assoc] using this
       . left;have:=congrArg (M'^^^·) h1;simpa[<- Nat.xor_assoc] using this
     . rintro (h0 | h1)
       . right;simp[h0]
       . left;simp[h1]
    have g:(s.filter (fun w=>g1 M' w=true)).card <=
      (d.filter (fun w=>g1 M' w=true)).card+(if g1 M' a=true then 1 else 0):=by
     rw[hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=cf (if g1 M' a=true then {a} else ∅)
      (d.filter (fun w=>g1 M' w=true))
     split_ifs at hu ⊢<;>simp only[cd,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z d).filter (fun w=>g1 M' w=true)).card =
      (d.filter (fun w=>g1 M' w=true)).card+(if g1 M' a=true then 1 else 0):=by
     rw[Finset.filter_insert,o];split_ifs with hf
     . rw[bv (fun hm=>za (bi.mp hm).1)]
     . simp
    by_cases j:g1 M' a=true
    . have i:j9 M' av (z&&&M'):=by
       rcases (u7 M' z).mp (o ▸ j) with h0 | h1
       . exact inl h0
       . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,j9 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,B9 hb' (by omega)⟩
    . rcases Eq z2 av k hz with i | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z d,j9 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,B9 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z d,j9 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases bh.mp hw with rfl | hw'
         . exact inr (inr (cg _ _))
         . rcases e w hw' with h0 | h1 | hm
           . exact inl h0
           . exact inr (inl h1)
           . exact inr (inr (cv hm))
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) (insert (z&&&M') av) u hinv'
        exact ⟨m'+1,by simp only[bg];omega,
         inr (inr ⟨ze,a',ha',z&&&M',hz',hb'⟩)⟩
end MaskOps
section Encoding
def w6:W ac->ℕ
 | []=>0
 | b::l=>b.toNat+2*w6 l
lemma Aa (l:W ac) (i:ℕ):(w6 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp[w6]
 | cons b l ih =>
  cases i with
  | zero=>simp only[w6,Nat.testBit_zero,List.getD_cons_zero];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,List.getD_cons_succ,<- ih i];congr 1;simp only[w6];cases b
   . simp
   . simp;omega
lemma T1 (w p:ℕ):beq (land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only[aj,beq_iff_eq];apply aw;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp[hb]
   . simp[hk]
 . simp only[ai,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[hb] at this
def r0 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.1)) 0)) d
def q9 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun pq _ ih=>Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 ih)) (Nat.mul 2 ih) (beq (land w (Nat.pow 2 pq.2)) 0)) d
lemma dJ (d:W (ℕ×ℕ)) (w:ℕ):r0 d w=w6 (d.map fun pq=>w.testBit pq.1):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (r0 tl w))) (Nat.mul 2 (r0 tl w)) (beq (land w (Nat.pow 2 pq.1)) 0)=_;rw[T1,ih,bL,w6];cases w.testBit pq.1<;>simp
lemma dI (d:W (ℕ×ℕ)) (w:ℕ):q9 d w=w6 (d.map fun pq=>w.testBit pq.2):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change Bool.rec (motive:=fun _=>ℕ) (add 1 (Nat.mul 2 (q9 tl w))) (Nat.mul 2 (q9 tl w)) (beq (land w (Nat.pow 2 pq.2)) 0)=_;rw[T1,ih,bL,w6];cases w.testBit pq.2<;>simp
lemma Fe {α:Type} (l:W α) (f:α->ac) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only[cw,List.getElem?_map];by_cases h:r < l.length<;>simp[h]
lemma t4 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (r0 d w).testBit r=if h:r < d.length then w.testBit d[r].1 else false:=by
 rw[dJ,Aa,Fe]
lemma t1 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (q9 d w).testBit r=if h:r < d.length then w.testBit d[r].2 else false:=by
 rw[dI,Aa,Fe]
lemma bA (d:W (ℕ×ℕ)) (a b:ℕ):r0 d (a&&&b)=r0 d a&&&r0 d b:=by
 apply aw;intro r;rw[ar,t4,t4,t4];split_ifs<;>simp
lemma bK (d:W (ℕ×ℕ)) (a b:ℕ):r0 d (a|||b)=r0 d a|||r0 d b:=by
 apply aw;intro r;rw[au,t4,t4,t4];split_ifs<;>simp
lemma aY (d:W (ℕ×ℕ)) (a b:ℕ):q9 d (a&&&b)=q9 d a&&&q9 d b:=by
 apply aw;intro r;rw[ar,t1,t1,t1];split_ifs<;>simp
lemma bG (d:W (ℕ×ℕ)) (a b:ℕ):q9 d (a|||b)=q9 d a|||q9 d b:=by
 apply aw;intro r;rw[au,t1,t1,t1];split_ifs<;>simp
lemma bB {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.1=true) (a:ℕ) :
  r0 d (M^^^a)=(2^d.length - 1)^^^r0 d a:=by
 apply aw;intro r;rw[ay,ax,t4,t4]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
lemma aZ {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.2=true) (a:ℕ) :
  q9 d (M^^^a)=(2^d.length - 1)^^^q9 d a:=by
 apply aw;intro r;rw[ay,ax,t1,t1]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
def K6 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Ad (pq:ℕ×ℕ):ac:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def t8 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Ad (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Ad (p,q)).map fun q=>(p,q))
lemma Y5 (M d:ℕ) (cells:W ℕ) (pq:ℕ×ℕ) :
  pq ∈ t8 M d cells<->pq ∈ K6 M d cells:=by
 simp only[t8,K6,bp,List.mem_flatMap,az,ca];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:Ad (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp[ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma Z5 (M d:ℕ) (cells:W ℕ) :
  ∀ pq ∈ t8 M d cells,
   M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=by
 intro pq e;rw[Y5] at e;simp only[K6,List.mem_flatMap,az,ca,ah,cj] at e;rcases e with ⟨p,⟨_,i,g⟩,q,⟨_,h,f⟩,rfl⟩;exact ⟨i,g,h,f⟩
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
structure h7 where
 ls:ℕ
 pz:ℕ
 ws:W J
 deriving DecidableEq
inductive n6 where
 | nil:n6
 | cons:J->ℕ->n6->n6
inductive e5 where
 | nil:e5
 | cons:J->ℕ->ℕ->e5->e5
inductive d4 where
 | nil:d4
 | cons:J->ac->ℕ->d4->d4
section FastEval
def g9 (n:ℕ) (f:ℕ->ac):ac:=f n
def P0 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma f3 (n:ℕ) (f:ℕ->ac):g9 n f=f n:=rfl
lemma Av {α:Type} (n:ℕ) (f:ℕ->α):P0 n f=f n:=rfl
lemma e8 (x y:ac):Bool.rec y true x=(x||y):=by cases x<;>rfl
lemma A4 (x y:ac):(if x=true then true else y)=(x||y):=by cases x<;>rfl
lemma f9 {c t:ac} (h:Bool.rec false t c=true) :
 c=true/\t=true:=by cases c<;>simp_all
lemma g0 {c t:ac} (hc:c=true) (ht:t=true) :
 Bool.rec false t c=true:=by rw[hc];exact ht
def i1 (ls a b s:ℕ):ac:=Bool.rec (Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq b ls)) true (beq a ls)) true (beq ls 0)
def A6 (ls a s:ℕ):ac:=Bool.rec (Bool.rec (Bool.rec true false (ble s ls)) true (beq a ls)) true (beq ls 0)
lemma bC (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i1 ls a b s=true:=by
 unfold i1;simp only[g3];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma aM (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):A6 ls a s=true:=by
 unfold A6;simp only[g3];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma o4 (ls a b s:ℕ):i1 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold i1;simp only[g3]
 by_cases h0:beq ls 0=true
 . simp[beq_eq.mp h0]
 . simp only[h0,ae,↓reduceIte];have h0':ls≠0:=fun he=>h0 (beq_eq.mpr he)
   by_cases ha:beq a ls=true
   . simp[beq_eq.mp ha]
   . simp only[ha,ae,↓reduceIte];have ha':a≠ls:=fun he=>ha (beq_eq.mpr he)
     by_cases hb:beq b ls=true
     . simp[beq_eq.mp hb]
     . simp only[hb,ae,↓reduceIte];have hb':b≠ls:=fun he=>hb (beq_eq.mpr he)
       cases d:ble s ls
       . have e:ls < s:=by
          by_contra hge;have:ble s ls=true:=ble_eq.mpr (by omega);rw[this] at d;cases d
         simp[h0',ha',hb',e]
       . have hle:s<=ls:=ble_eq.mp d;simp[h0',ha',hb',show ¬ ls < s by omega]
def e6 (d:ac) (w:J):ℕ:=Bool.rec (motive:=fun _=>ℕ) w.s0 w.s1 d
def c8 (d:ac) (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e6 d w) ih) ws
lemma z9 (d:ac):c8 d []=0:=rfl
lemma n9 (d:ac) (w:J) (ws:W J):c8 d (w::ws)=(e6 d w)|||c8 d ws:=rfl
lemma z5 (d:ac) (l1 l2:W J):c8 d (l1++l2)=c8 d l1|||c8 d l2:=by
 induction l1 with
 | nil=>simp[z9]
 | cons x xs ih=>simp[n9,ih,bk]
lemma Z2 (d:ac) (l:W J):c8 d l.reverse=c8 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw[be,z5,ih,n9,n9,z9,cs,bl]
lemma l9 (d:ac) (ws:W J) (r:ℕ) :
  (c8 d ws).testBit r=ws.any (fun w=>(e6 d w).testBit r):=by
 induction ws with
 | nil=>simp[z9]
 | cons w ws ih=>simp[n9,ih]
def b4 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def c0 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def G3 (d:ac):W J->W ℕ
 | []=>[]
 | _::tl =>
  let e:=G3 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,i2::_=>lor (e6 d w2) i2::e
  | _,[]=>[0]
lemma Zp (d:ac):∀ ws:W J,
  G3 d ws=match ws with | []=>[] | _::tl=>c8 d tl::G3 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold G3
   simp only[ih];rfl
lemma m3 (ws:W J):b4 ws=c8 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (b4 ws)=lor w.s0 (c8 false ws);rw[ih]
lemma j7 (ws:W J):c0 ws=c8 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (c0 ws)=lor w.s1 (c8 true ws);rw[ih]
def q8:W J->n6
 | []=>.nil
 | w::tl=>.cons w (b4 tl) (q8 tl)
def f4:W J->e5
 | []=>.nil
 | w::tl=>.cons w (c0 tl) (b4 tl) (f4 tl)
def F9 (l:n6):W J:=n6.rec (motive:=fun _=>W J) [] (fun w _ _ ih=>w::ih) l
def l7 (l:e5):W J:=e5.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
lemma Y4 (ws:W J):F9 (q8 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::F9 (q8 tl)=w::tl;rw[ih]
lemma j3 (ws:W J):l7 (f4 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::l7 (f4 tl)=w::tl;rw[ih]
def Au (ws:W J) (k:ℕ->e5->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->e5->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>let g:=lor w.s0 d;let f:=lor w.s1 e;k g f (.cons w e d tl)) ws (fun d _ l2=>k d l2)
lemma S6 (ws:W J) (k:ℕ->e5->ac) :
  Au ws k=k (b4 ws) (f4 ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->e5->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->e5->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun d e tl =>
      let g:=lor w.s0 d;
      let f:=lor w.s1 e;
       k g f (.cons w e d tl))
    l k2=k2 (b4 l) (c0 l) (f4 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];rfl
 exact go ws (fun d _ l2=>k d l2)
def f5 (ck:J->ac):W J->d4
 | []=>.nil
 | w::tl=>.cons w (ck w) (c0 tl) (f5 ck tl)
def k8 (l:d4):W J:=d4.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
lemma m4 (ck:J->ac) (ws:W J):k8 (f5 ck ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::k8 (f5 ck tl)=w::tl;rw[ih]
def Ar (pz h:ℕ) (ws:W J) (k:ℕ->d4->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->d4->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun e d tl=>let g:=lor w.s0 e;let f:=lor w.s1 d;Bool.rec (k g f (.cons w false d tl)) (k g f (.cons w true d tl)) (beq (land (sub pz w.c) h) h)) ws (fun e _ i=>k e i)
lemma S1 (pz d:ℕ) (ws:W J) (k:ℕ->d4->ac) :
  Ar pz d ws k=k (b4 ws) (f5 (fun w=>beq (land (sub pz w.c) d) d) ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->d4->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->d4->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun f e tl =>
      let h:=lor w.s0 f;
      let g:=lor w.s1 e;
       Bool.rec
        (k h g (.cons w false e tl))
        (k h g (.cons w true e tl))
        (beq (land (sub pz w.c) d) d))
    l k2=k2 (b4 l) (c0 l) (f5 (fun w=>beq (land (sub pz w.c) d) d) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];simp only[f5]
   cases beq (land (sub pz w.c) d) d<;>rfl
 exact go ws (fun f _ i=>k f i)
def Ac (ws:W J) (k:ℕ->d4->ac):ac:=List.rec (motive:=fun _=>(ℕ->ℕ->d4->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl)) ws (fun d _ f=>k d f)
lemma Fh (ws:W J) (k:ℕ->d4->ac) :
  Ac ws k=k (b4 ws) (f5 (fun _=>false) ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->d4->ac),
   List.rec (motive:=fun _=>(ℕ->ℕ->d4->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl))
    l k2=k2 (b4 l) (c0 l) (f5 (fun _=>false) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih=>intro k2;rw[ih];rfl
 exact go ws (fun d _ f=>k d f)
def S9 (ws:W J) (k:ℕ->n6->ac):ac :=
 List.rec (motive:=fun _=>(ℕ->n6->ac)->ac)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun d tl=>let ns:=lor w.s0 d;k ns (.cons w d tl))
  ws k
lemma S5 (ws:W J):∀ k,S9 ws k=k (b4 ws) (q8 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change S9 tl _=_;rw[ih];rfl
def f6:W J->ℕ
 | []=>0
 | w::tl=>w.s1|||f6 tl
def d9:W J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f6 tl)|||d9 tl
lemma K3 (l1 l2:W J):f6 (l1++l2)=f6 l1|||f6 l2:=by
 induction l1 with
 | nil=>simp[f6]
 | cons w tl ih=>simp[f6,ih,bk]
lemma R7 (l1 l2:W J):d9 (l1++l2)=(f6 l1&&&f6 l2)|||d9 l1|||d9 l2:=by
 induction l1 with
 | nil=>simp[f6,d9]
 | cons w tl ih =>
  simp only[ci,d9,f6,K3,ih];apply aw;intro r;simp only[au,ar]
  cases w.s1.testBit r<;>cases (f6 tl).testBit r<;>cases (f6 l2).testBit r<;>cases (d9 tl).testBit r<;>cases (d9 l2).testBit r<;>rfl
lemma R3 (l:W J):f6 l.reverse=f6 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,K3,ih];simp[f6,bl]
lemma Z7 (l:W J):d9 l.reverse=d9 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw[be,R7,R3,ih];simp only[f6,d9,cs,Nat.and_zero];rw[bo,bl]
lemma Z8 (ws:W J) (r:ℕ) :
  (f6 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp[f6]
 | cons w tl ih=>simp[f6,ih]
lemma J1 (ws:W J) (r:ℕ) :
  (d9 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 e w2 d h1 h2;simp only[d9,au,ar,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases aN.mp e with rfl | hw1'<;>rcases aN.mp d with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f6 tl).testBit r=true:=by
     rw[Z8,bz];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw[h1] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exfalso
    have hs:(f6 tl).testBit r=true:=by
     rw[Z8,bz];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw[h2] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def t6 (ws:W J) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=List.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma u9 (ws:W J):∀ s d k,
  t6 ws s d k=k (s|||f6 ws) (d|||(s&&&f6 ws)|||d9 ws):=by
 induction ws with
 | nil=>intro s d k;simp[t6,f6,d9]
 | cons w tl ih =>
  intro s d k;change t6 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw[ih];congr 1
  . simp only[f6,i7,bk]
  . simp only[f6,d9,i7,h9];apply aw;intro r;simp only[au,ar]
    cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (f6 tl).testBit r<;>cases (d9 tl).testBit r<;>rfl
def Fr (ws:e5) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=e5.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Zg (ws:e5):∀ s d k,Fr ws s d k=t6 (l7 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def m5 (d:ℕ) (w:J):ac:=beq (land d w.s0) 0||beq (land d w.a0) 0
def w8 (d:ℕ) (w:J):ℕ:=if beq (land d w.s0) 0 then (if beq (land d w.a0) 0 then w.s1 else w.a0) else w.s0
def n5 (d:ℕ):W J->ℕ
 | []=>0
 | w::tl=>w8 d w|||n5 d tl
lemma Q9 (d:ℕ) (l1 l2:W J) :
  n5 d (l1++l2)=n5 d l1|||n5 d l2:=by
 induction l1 with
 | nil=>simp[n5]
 | cons w tl ih=>simp[n5,ih,bk]
lemma Y3 (d:ℕ) (l:W J):n5 d l.reverse=n5 d l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,Q9,ih];simp[n5,bl]
lemma Ym (d:ℕ) (ws:W J) (r:ℕ) :
  (n5 d ws).testBit r=ws.any (fun w=>(w8 d w).testBit r):=by
 induction ws with
 | nil=>simp[n5]
 | cons w tl ih=>simp[n5,ih]
def o2 (d:ℕ) (ws:W J) (e:ℕ) (k:ℕ->ac):ac:=List.rec (motive:=fun _=>ℕ->ac) k (fun w _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma R6 (d:ℕ) (ws:W J):∀ e k,
  o2 d ws e k=(ws.all (m5 d)&&k (e|||n5 d ws)):=by
 induction ws with
 | nil=>intro e k;simp[o2,n5]
 | cons w tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (o2 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (o2 d tl (lor e w.a0) k) (o2 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[g3,ih,all_cons,m5,w8,n5,i7,bk]
  cases beq (land d w.s0) 0<;>cases beq (land d w.a0) 0<;>simp
def K9 (d:ℕ) (ws:e5) (e:ℕ) (k:ℕ->ac):ac:=e5.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Zf (d:ℕ) (ws:e5):∀ e k,K9 d ws e k=o2 d (l7 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (K9 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (K9 d tl (lor e w.a0) k) (K9 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def l5 (f:ℕ) (ws:W J):ac:=t6 ws 0 0 fun _ d=>let e:=xor f d;o2 e ws 0 fun g=>beq g f
lemma K2 (d:ℕ) (ws:W J) :
  l5 d ws=(ws.all (m5 (d^^^d9 ws))&&beq (n5 (d^^^d9 ws) ws) d):=by
 unfold l5;rw[u9,R6];simp
def Y8 (k h g f:ℕ) (i j:W J) (e:e5):ac :=
 t6 i g 0 fun s1 d1 =>
 t6 j s1 d1 fun i2 d2 =>
 Fr e i2 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):ac :=
    o2 d i l fun c1 =>
    o2 d j c1 fun c2 =>
    K9 d e c2 fun c3=>beq c3 k
   Bool.rec
    (Bool.rec false (go h) (beq (land d f) 0))
    (Bool.rec (go f) (go g) (beq (land d f) 0))
    (beq (land d h) 0)
def A7 (e d f g ks0 ka0:ℕ):ac:=let o0:=lor d f;Bool.rec (Bool.rec (let o1:=lor d g;Bool.rec (beq (lor o1 ka0) e) true (beq (lor o1 ks0) e)) true (beq (lor o0 ka0) e)) true (beq (lor o0 ks0) e)
def e4 (e f d:W J):W J:=e.reverse++(f.reverse++d)
lemma Q1 (g:ℕ) (nw:J) (e f:W J) (d:e5) :
  Y8 g nw.s0 nw.s1 nw.a0 e f d =
   l5 g (nw::e4 e f (l7 d)):=by
 unfold Y8;rw[u9,u9,Zg,u9,K2]
 have i :
   ((((0|||(nw.s1&&&f6 e)|||d9 e) |||
    ((nw.s1|||f6 e)&&&f6 f)|||d9 f) |||
    (((nw.s1|||f6 e)|||f6 f)&&&f6 (l7 d))|||d9 (l7 d))) =
   d9 (nw::e4 e f (l7 d)):=by
  simp only[e4,d9,R7,K3,Z7,R3];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f6 e).testBit r<;>cases (d9 e).testBit r <;>
  cases (f6 f).testBit r<;>cases (d9 f).testBit r <;>
  cases (f6 (l7 d)).testBit r<;>cases (d9 (l7 d)).testBit r<;>rfl
 rw[show xor g _=g^^^d9 (nw::e4 e f (l7 d)) from congrArg (g^^^·) i]
 set h:=g^^^d9 (nw::e4 e f (l7 d))
 simp only[g3,Zf,R6,e4,all_cons,all_append,all_reverse,
  m5,w8,n5,Q9,Y3,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 simp
def Ab (ws:d4) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=d4.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Fd (ws:d4):∀ s d k,Ab ws s d k=t6 (k8 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def z8 (d:ℕ) (ws:d4) (e:ℕ) (k:ℕ->ac):ac:=d4.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>Bool.rec (Bool.rec false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (Bool.rec (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Fc (d:ℕ) (ws:d4):∀ e k,z8 d ws e k=o2 d (k8 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change Bool.rec (motive:=fun _=>ac)
   (Bool.rec false (z8 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (Bool.rec (z8 d tl (lor e w.a0) k) (z8 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def P6 (j m k l:ℕ) (e:J) (h i:W J) (f:d4):ac :=
 t6 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 t6 i s1 d1 fun i2 d2 =>
 Ab f i2 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):ac :=
   Bool.rec
    (Bool.rec false
     (o2 d h (lor g e.s0) fun c1 =>
      o2 d i c1 fun c2 =>
      z8 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (Bool.rec
     (o2 d h (lor g e.a0) fun c1 =>
      o2 d i c1 fun c2 =>
      z8 d f c2 fun c3=>beq c3 j)
     (o2 d h (lor g e.s1) fun c1 =>
      o2 d i c1 fun c2 =>
      z8 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (beq (land d e.s0) 0)
  Bool.rec
   (Bool.rec false (go m) (beq (land d l) 0))
   (Bool.rec (go l) (go k) (beq (land d l) 0))
   (beq (land d m) 0)
lemma y9 (i:ℕ) (nw d:J) (f g:W J) (e:d4) :
  P6 i nw.s0 nw.s1 nw.a0 d f g e =
   l5 i (nw::d::e4 f g (k8 e)):=by
 unfold P6;rw[u9,u9,Fd,u9,K2]
 have j :
   ((((land nw.s1 d.s1|||(lor nw.s1 d.s1&&&f6 f)|||d9 f) |||
    ((lor nw.s1 d.s1|||f6 f)&&&f6 g)|||d9 g) |||
    (((lor nw.s1 d.s1|||f6 f)|||f6 g)&&&f6 (k8 e))|||d9 (k8 e))) =
   d9 (nw::d::e4 f g (k8 e)):=by
  simp only[e4,d9,f6,R7,K3,Z7,R3,h9,i7];apply aw;intro r;simp only[au,ar]
  cases nw.s1.testBit r<;>cases d.s1.testBit r<;>cases (f6 f).testBit r <;>
  cases (d9 f).testBit r<;>cases (f6 g).testBit r<;>cases (d9 g).testBit r <;>
  cases (f6 (k8 e)).testBit r<;>cases (d9 (k8 e)).testBit r<;>rfl
 rw[show xor i _=i^^^d9 (nw::d::e4 f g (k8 e)) from congrArg (i^^^·) j]
 set h:=i^^^d9 (nw::d::e4 f g (k8 e))
 simp only[g3,Fc,R6,e4,all_cons,all_append,all_reverse,
  m5,w8,n5,Q9,Y3,i7,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 cases beq (land h d.s0) 0<;>cases beq (land h d.a0) 0 <;>
 simp
def P5 (k h g f:ℕ) (i j:W J) (e:d4):ac :=
 t6 i g 0 fun s1 d1 =>
 t6 j s1 d1 fun i2 d2 =>
 Ab e i2 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):ac :=
   o2 d i l fun c1 =>
   o2 d j c1 fun c2 =>
   z8 d e c2 fun c3=>beq c3 k
  Bool.rec
   (Bool.rec false (go h) (beq (land d f) 0))
   (Bool.rec (go f) (go g) (beq (land d f) 0))
   (beq (land d h) 0)
lemma P2 (g:ℕ) (nw:J) (e f:W J) (d:d4) :
  P5 g nw.s0 nw.s1 nw.a0 e f d =
   l5 g (nw::e4 e f (k8 d)):=by
 unfold P5;rw[u9,u9,Fd,u9,K2]
 have i :
   ((((0|||(nw.s1&&&f6 e)|||d9 e) |||
    ((nw.s1|||f6 e)&&&f6 f)|||d9 f) |||
    (((nw.s1|||f6 e)|||f6 f)&&&f6 (k8 d))|||d9 (k8 d))) =
   d9 (nw::e4 e f (k8 d)):=by
  simp only[e4,d9,R7,K3,Z7,R3];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f6 e).testBit r<;>cases (d9 e).testBit r <;>
  cases (f6 f).testBit r<;>cases (d9 f).testBit r <;>
  cases (f6 (k8 d)).testBit r<;>cases (d9 (k8 d)).testBit r<;>rfl
 rw[show xor g _=g^^^d9 (nw::e4 e f (k8 d)) from congrArg (g^^^·) i]
 set h:=g^^^d9 (nw::e4 e f (k8 d))
 simp only[g3,Fc,R6,e4,all_cons,all_append,all_reverse,
  m5,w8,n5,Q9,Y3,bk,Bool.and_assoc]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0<;>simp
def Ak (d:ℕ) (ws:W J)
  (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac):ac :=
 List.rec (motive:=fun _=>ℕ->ℕ->ac)
  (fun v1 v2 =>
   Bool.rec (Bool.rec (k2 (Nat.pred v1) (Nat.pred v2)) (k1 (Nat.pred v1)) (beq v2 0)) k0 (beq v1 0))
  (fun w _ ih v1 v2 =>
   Bool.rec
    (Bool.rec
     (Bool.rec
      (Bool.rec k3 (ih v1 (succ w.tt)) (beq v2 0))
      (ih (succ w.tt) 0) (beq v1 0))
     (ih v1 v2) (beq (land d w.a0) 0))
    (ih v1 v2) (beq (land d w.s0) 0))
  ws 0 0
lemma Fi (d:ℕ) (ws:W J) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) :
  Ak d ws k0 k1 k2 k3 =
   match ws.filter (fun w=>!m5 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
 have go:∀ (l:W J) (f:W J) (v1 v2:ℕ),
   (f=[]/\v1=0/\v2=0 \/
    (∃ u1,f=[u1]/\v1=succ u1.tt/\v2=0) \/
    (∃ u1 u2,f=[u1,u2]/\v1=succ u1.tt/\v2=succ u2.tt)) ->
   List.rec (motive:=fun _=>ℕ->ℕ->ac)
    (fun v1 v2=>Bool.rec (Bool.rec (k2 (Nat.pred v1) (Nat.pred v2)) (k1 (Nat.pred v1)) (beq v2 0)) k0 (beq v1 0))
    (fun w _ ih v1 v2=>Bool.rec (Bool.rec (Bool.rec (Bool.rec k3 (ih v1 (succ w.tt)) (beq v2 0)) (ih (succ w.tt) 0) (beq v1 0)) (ih v1 v2) (beq (land d w.a0) 0)) (ih v1 v2) (beq (land d w.s0) 0))
    l v1 v2 =
   match f++l.filter (fun w=>!m5 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
  intro l;induction l with
  | nil =>
   intro f v1 v2 e;rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩<;>rfl
  | cons w tl ih =>
   intro f v1 v2 e;dsimp only;rw[List.filter_cons];have g:(!m5 d w)=!((beq (land d w.s0) 0)||(beq (land d w.a0) 0)):=rfl;rw[g]
   cases hs:beq (land d w.s0) 0
   . cases ha:beq (land d w.a0) 0
     . simp only[ao,aj,↓reduceIte];rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩
       . exact ih [w] (succ w.tt) 0 (inr (inl ⟨w,rfl,rfl,rfl⟩))
       . have:=ih [u1,w] (succ u1.tt) (succ w.tt) (inr (inr ⟨u1,w,rfl,rfl,rfl⟩));simpa only[ci,cq,Nat.beq,g3,↓reduceIte] using this
       . simp only[ci,Nat.beq,g3];rfl
     . simp only[ao,ai,ae,↓reduceIte];exact ih f v1 v2 e
   . simp only[an,ai,ae,↓reduceIte];exact ih f v1 v2 e
 unfold Ak;exact go ws [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def C5 (z:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun x _ ih=>Bool.rec ih true (beq z x.tt)) ws
lemma bM (z:ℕ) (ws:W J):C5 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change Bool.rec (motive:=fun _=>ac) (C5 z xs) true (beq z x.tt)=_;rw[g3,ih,bL,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw[hq];cases z==x.tt<;>simp
def t7 (d z:ℕ) (ws:W J):ac:=Bool.rec (Bool.rec (Bool.rec true false (C5 z ws)) false (beq z d)) false (beq z 0)
def n1 (z:ℕ) (ws:W J):ac:=Bool.rec (Bool.rec true false (C5 z ws)) false (beq z 0)
def n2 (d z:ℕ) (ws:W J):ac:=Bool.rec (Bool.rec true false (C5 z ws)) false (beq z d)
lemma Ff {d z:ℕ} {ws:W J} (h0:z≠0) (h1:z≠d) (hm:z ∉ ws.map J.tt) :
  t7 d z ws=true:=by
 unfold t7;simp only[g3,bM]
 have b0:beq z 0=false:=by
  cases h:beq z 0
  . rfl
  . exact absurd (beq_eq.mp h) h0
 have b1:beq z d=false:=by
  cases h:beq z d
  . rfl
  . exact absurd (beq_eq.mp h) h1
 have bm:(ws.map J.tt).contains z=false:=by
  cases h:(ws.map J.tt).contains z
  . rfl
  . exact absurd (bu.mp h) hm
 simp only[b0,b1,bm,ae,↓reduceIte]
lemma Xc {d z:ℕ} {ws:W J} (h:t7 d z ws=true) :
  n1 z ws=true:=by
 unfold t7 at h;unfold n1;simp only[g3] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:C5 z ws<;>simp_all
lemma Xj {d z:ℕ} {ws:W J} (h:t7 d z ws=true) :
  n2 d z ws=true:=by
 unfold t7 at h;unfold n2;simp only[g3] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:C5 z ws<;>simp_all
def i6 (xs d:W J) (k:W J->ac):ac:=List.rec (motive:=fun _=>W J->ac) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma k6 (xs:W J):∀ d k,i6 xs d k=k (xs.reverse++d):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro d k;change i6 xs (x::d) k=_;rw[ih];simp
def v3 (d:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (beq a.tt d) (fun _ _ _=>false) t) ws
lemma Fo (d:ℕ) (ws:W J):v3 d ws=(ws.map J.tt==[d]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[v3];rfl
  | cons _ _=>simp[v3]
def v4 (nb:ac) (d e:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>List.rec (motive:=fun _=>ac) (Bool.rec (beq (lor a.tt b.tt) d) true (beq (land a.tt b.tt) d)) (fun _ _ _=>false) t2) t) ws
def x8 (nb:ac) (f d e:ℕ) (ws:W J):ac:=List.rec (motive:=fun _=>ac) false (fun a t _=>List.rec (motive:=fun _=>ac) (Bool.rec (Bool.rec false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>List.rec (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Bool.rec (Bool.rec (let na:=xor f a.tt;let nbw:=xor f b.tt;Bool.rec (Bool.rec (Bool.rec (beq (lor a.tt nbw) d) true (beq (land a.tt nbw) d)) true (beq (lor na b.tt) d)) true (beq (land na b.tt) d)) true (beq aob e)) true (beq ab e)) nb) true (beq aob d)) true (beq ab d)) true (beq b.tt d)) true (beq a.tt d)) (fun c t3 _=>List.rec (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (beq (land (lor b.tt c.tt) a.tt) d) true (beq (lor (land b.tt c.tt) a.tt) d)) true (beq (land (lor a.tt c.tt) b.tt) d)) true (beq (lor (land a.tt c.tt) b.tt) d)) true (beq (land aob c.tt) d)) true (beq (lor ab c.tt) d)) true (beq (lor aob c.tt) d)) true (beq (land ab c.tt) d)) true (beq c.tt d)) true (beq b.tt d)) true (beq a.tt d)) (fun _ _ _=>false) t3) t2) t) ws
def g7 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma w4 (ws:W J):g7 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change g7 _+1=_+1;rw[ih]
def j0 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=Nat.rec (motive:=fun _=>ac) false (fun tt _=>Nat.rec (motive:=fun _=>ac) false (fun g _=>Nat.rec (motive:=fun _=>ac) false (fun h _=>Nat.rec (motive:=fun _=>ac) false (fun f _=>Nat.rec (motive:=fun _=>ac) false (fun e _=>Nat.rec (motive:=fun _=>ac) false (fun i _=>Nat.rec (motive:=fun _=>ac) false (fun x _=>Nat.rec (motive:=fun _=>ac) false (fun y _=>Nat.rec (motive:=fun _=>ac) false (fun zc _=>Nat.rec (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def j1 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=Nat.rec (motive:=fun _=>ac) false (fun tt _=>Nat.rec (motive:=fun _=>ac) false (fun g _=>Nat.rec (motive:=fun _=>ac) false (fun h _=>Nat.rec (motive:=fun _=>ac) false (fun f _=>Nat.rec (motive:=fun _=>ac) false (fun e _=>Nat.rec (motive:=fun _=>ac) false (fun i _=>Nat.rec (motive:=fun _=>ac) false (fun x _=>Nat.rec (motive:=fun _=>ac) false (fun y _=>Nat.rec (motive:=fun _=>ac) false (fun zc _=>Nat.rec (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def Al (k i d ls pz:ℕ) (e:ac) (g:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (l j:W J):ac :=
 let tt:=xor k a.tt;
 Bool.rec false
  (let f:=sub pz a.c;
   Bool.rec false
    (Bool.rec false
     (let baseZ0:=lor (lor (b4 l) (b4 j)) a.a0;
      Nat.rec (motive:=fun _=>ac) false (fun tt _ =>
      Nat.rec (motive:=fun _=>ac) false (fun m _ =>
      Nat.rec (motive:=fun _=>ac) false (fun n _ =>
       i6 l j fun r =>
        let nw:J:=⟨tt,m,n,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
        Bool.rec (Bool.rec false
          (let h:=sub f a.c;
           Bool.rec false
            (Bool.rec false
             (Nat.rec (motive:=fun _=>ac) false (fun h _=>g tt h (nw::a::r)) (add h 1))
             (beq (lor baseZ0 a.s0) i))
            (beq (land h d) d))
          e) true
         (Bool.rec false
          (Nat.rec (motive:=fun _=>ac) false (fun f _=>g tt f (nw::r)) (add f 1))
          (beq baseZ0 i)))
       (add (xor i a.hi) 1)) (add (xor i a.lo) 1)) (add tt 1))
     (t7 k tt ws))
    (beq (land f d) d))
  (A6 ls a.tt tt)
def C2 (k j h e ls pz:ℕ) (d:ac) (g:ℕ->ℕ->W J->ac) (ws:W J):W J->W J->ac:=fun l f=>List.rec (motive:=fun _=>W J->ac) (fun _=>false) (fun a i ih f=>Bool.rec (ih (a::f)) true (Bool.rec false (Al k j h ls pz d g ws a f i) (beq (lor e a.s1) j))) l f
def J6 (t e d pz:ℕ) (n:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (q k:ℕ) (p s:W J) (l:n6) (tt:ℕ):ac:=let i:=land a.lo b.lo;let j:=land a.hi b.hi;let g:=xor i j;let h:=land i g;Bool.rec false (let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (Bool.rec false (let o:=xor g h;j0 d tt i j h g o a b fun nw=>i6 s (F9 l) fun m=>i6 p m fun r=>Nat.rec (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n1 tt ws)) (beq (land f e) e)) (beq (lor (lor q k) h) t)
def J9 (o u e d pz:ℕ) (n:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (s k:ℕ) (q t:W J) (l:n6) (tt:ℕ):ac:=let i:=lor a.lo b.lo;let j:=lor a.hi b.hi;let g:=xor i j;let h:=land i g;Bool.rec false (let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (Bool.rec false (let p:=xor g h;j1 d tt i j h g p a b fun nw=>i6 t (F9 l) fun m=>i6 q m fun r=>Nat.rec (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n2 o tt ws)) (beq (land f e) e)) (beq (lor (lor s k) h) u)
def K0 (o n g d ls pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J)
  (p:n6) (f:W J) (e:ℕ):ac :=
 n6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun a _ m ih f e =>
   Bool.rec (ih (a::f) (lor e a.s0)) true (n6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
     (fun b h i ih2 l k =>
      Bool.rec (Bool.rec (ih2 (b::l) (lor k b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (J9 o n g d pz j ws a b k h f l i tt) (i1 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (J6 n g d pz j ws a b k h f l i tt) (i1 ls a.tt b.tt tt)))
     m [] e))
  p f e
def F7 (z1 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (u:ac) (a b:J) (z2 y:ℕ) (z z0:W J) (t:n6) (tt i o v:ℕ):ac :=
 let l:=xor o v;
 let n:=land o l;
 let f:=lor (lor z2 y) n;
  let s (k:J->W J->ac):ac :=
   Bool.rec false
    (let x:=xor l n;
     Bool.rec
      (j0 e tt o v n l x a b fun nw =>
       i6 z0 (F9 t) fun m=>i6 z m fun r=>k nw r)
      (j1 e tt o v n l x a b fun nw =>
       i6 z0 (F9 t) fun m=>i6 z m fun r=>k nw r)
      u)
    (Bool.rec (n1 tt ws) (n2 z1 tt ws) u)
  Bool.rec (Bool.rec (Bool.rec (Bool.rec false
    (let g:=sub (sub i a.c) b.c;
     Bool.rec false (s fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun g _=>h nw.tt g (nw::a::b::r)) (add g 1)) (beq (land g d) d))
    (ble (succ sz) j)) true (Bool.rec false
    (let p:=sub i b.c;
     Bool.rec false (s fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun p _=>h nw.tt p (nw::b::r)) (add p 1)) (beq (land p d) d))
    (beq (lor f b.s0) w))) true (Bool.rec false
    (let q:=sub i a.c;
     Bool.rec false (s fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun q _=>h nw.tt q (nw::a::r)) (add q 1)) (beq (land q d) d))
    (beq (lor f a.s0) w))) true (Bool.rec false (s fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun i _=>h nw.tt i (nw::r)) (add i 1)) (beq f w))
def R8 (m s d e f sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (t:n6) (i:W J) (g:ℕ):ac:=n6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a _ r ih i g=>Bool.rec (ih (a::i) (lor g a.s0)) true (n6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun b j k ih2 q p=>Bool.rec (Bool.rec (ih2 (b::q) (lor p b.s0)) true (let tt:=lor a.tt b.tt;Bool.rec false (let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let n:=lor a.lo b.lo;let o:=lor a.hi b.hi;F7 m s d e f sz pz l ws true a b p j i q k tt h n o) (beq (land h d) d)) (i1 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;Bool.rec false (let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;F7 m s d e f sz pz l ws false a b p j i q k tt h n o) (beq (land h d) d)) (i1 ls a.tt b.tt tt))) r [] g)) t i g
def A0 (ls:ℕ)
  (n o:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac)
  (l2:e5):ac :=
 let q (a:J) (f:W J) (p:e5) (d e:ℕ):ac :=
  e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (n a b j g k h f l i (land a.tt b.tt)))
   p [] d e
 let u (a:J) (f:W J) (p:e5) (d e:ℕ):ac :=
  e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (o a b j g k h f l i tt) false (ble tt ls))
      (Bool.rec (o a b j g k h f l i (lor a.tt b.tt)) true (n a b j g k h f l i (land a.tt b.tt)))
      (beq b.tt ls)))
   p [] d e
 let v (a:J) (f:W J) (p:e5) (d e:ℕ):ac :=
  e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (n a b j g k h f l i tt) false (ble tt ls))
       false (ble b.tt ls))
      (n a b j g k h f l i (land a.tt b.tt))
      (beq b.tt ls)))
   p [] d e
 let s (a:J) (f:W J) (p:e5) (d e:ℕ):ac :=
  e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (let tt:=lor a.tt b.tt;
      Bool.rec (o a b j g k h f l i tt) false (ble tt ls)))
   p [] d e
 let t (a:J) (f:W J) (p:e5) (d e:ℕ):ac :=
  e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    Bool.rec (Bool.rec (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (n a b j g k h f l i tt) false (ble tt ls))
      false (ble b.tt ls)))
   p [] d e
 Bool.rec
  (e5.rec (motive:=fun _=>ac) false
   (fun a _ _ m _ =>
    Bool.rec
     (e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
      (fun a _ _ m ih f d e =>
       Bool.rec (ih (a::f) (lor d a.s1) (lor e a.s0)) true (Bool.rec
         (Bool.rec
          (v a f m d e) (u a f m d e) (ble a.tt ls))
         (q a f m d e)
         (beq a.tt ls)))
      l2 [] 0 0)
     (Bool.rec (e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
       (fun a2 _ _ r ih f d e =>
        Bool.rec (ih (a2::f) (lor d a2.s1) (lor e a2.s0)) true (Bool.rec
          (t a2 f r d e) (s a2 f r d e) (ble a2.tt ls)))
       m [a] a.s1 a.s0) true (q a [] m 0 0))
     (beq a.tt ls))
   l2)
  (e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun a _ _ m ih f d e =>
    Bool.rec (ih (a::f) (lor d a.s1) (lor e a.s0)) true (q a f m d e))
   l2 [] 0 0)
  (beq ls 0)
def v9 (ls:ℕ)
  (k l:J->ac->J->ac->ℕ->ℕ->W J->W J->d4->ℕ->ac)
  (l1:d4):ac :=
 let n (a:J) (ka:ac) (e:W J) (m:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (k a ka b kb h f e i g (land a.tt b.tt)))
   m [] d
 let r (a:J) (ka:ac) (e:W J) (m:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (l a ka b kb h f e i g tt) false (ble tt ls))
      (Bool.rec (l a ka b kb h f e i g (lor a.tt b.tt)) true (k a ka b kb h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   m [] d
 let s (a:J) (ka:ac) (e:W J) (m:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (k a ka b kb h f e i g tt) false (ble tt ls))
       false (ble b.tt ls))
      (k a ka b kb h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   m [] d
 let p (a:J) (ka:ac) (e:W J) (m:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (l a ka b kb h f e i g tt) false (ble tt ls)))
   m [] d
 let q (a:J) (ka:ac) (e:W J) (m:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (k a ka b kb h f e i g tt) false (ble tt ls))
      false (ble b.tt ls)))
   m [] d
 Bool.rec
  (d4.rec (motive:=fun _=>ac) false
   (fun a ka _ j _ =>
    Bool.rec
     (d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
      (fun a ka _ j ih e d =>
       Bool.rec (ih (a::e) (lor d a.s1)) true (Bool.rec
         (Bool.rec
          (s a ka e j d) (r a ka e j d) (ble a.tt ls))
         (n a ka e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
       (fun a2 ka2 _ o ih e d =>
        Bool.rec (ih (a2::e) (lor d a2.s1)) true (Bool.rec
          (q a2 ka2 e o d) (p a2 ka2 e o d) (ble a2.tt ls)))
       j [a] a.s1) true (n a ka [] j 0))
     (beq a.tt ls))
   l1)
  (d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun a ka _ j ih e d =>
    Bool.rec (ih (a::e) (lor d a.s1)) true (n a ka e j d))
   l1 [] 0)
  (beq ls 0)
def K5 (d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (n o:W J) (j:d4) (tt g:ℕ):ac:=Bool.rec false (let f:=land a.lo b.lo;let i:=land a.hi b.hi;let e:=xor f i;let h:=land f e;let l:=xor e h;j0 d tt f i h e l a b fun nw=>i6 o (k8 j) fun m=>i6 n m fun r=>Nat.rec (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n1 tt ws)
def K8 (l d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (o p:W J) (j:d4) (tt g:ℕ):ac:=Bool.rec false (let f:=lor a.lo b.lo;let i:=lor a.hi b.hi;let e:=xor f i;let h:=land f e;let n:=xor e h;j1 d tt f i h e n a b fun nw=>i6 p (k8 j) fun m=>i6 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n2 l tt ws)
def C0 (s f e:ℕ) (p:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (o q:W J) (k:d4) (tt u n t g:ℕ):ac:=let i:=sub u d.c;Bool.rec false (let h:=land n g;let l:=xor g h;Bool.rec false (Bool.rec false (Bool.rec false (j0 e tt n t h g l a b fun nw=>i6 q (k8 k) fun m=>i6 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n1 tt ws)) (P6 s h g l d o q k)) (A7 s j h l d.s0 d.a0)) (beq (land i f) f)
def C1 (t s f e:ℕ) (p:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (o q:W J) (k:d4) (tt v n u g:ℕ):ac:=let i:=sub v d.c;Bool.rec false (let h:=land n g;let l:=xor g h;Bool.rec false (Bool.rec false (Bool.rec false (j1 e tt n u h g l a b fun nw=>i6 q (k8 k) fun m=>i6 o m fun r=>Nat.rec (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n2 t tt ws)) (P6 s h g l d o q k)) (A7 s j h l d.s0 d.a0)) (beq (land i f) f)
def Z6 (l f e:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (q s:W J) (j:d4) (tt p i n g:ℕ):ac:=let d:=sub (sub p a.c) b.c;Bool.rec false (let h:=land i g;Bool.rec false (Bool.rec false (let o:=xor g h;j0 e tt i n h g o a b fun nw=>i6 s (k8 j) fun m=>i6 q m fun r=>Nat.rec (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n1 tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def Z9 (n l f e:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (s t:W J) (j:d4) (tt q i o g:ℕ):ac:=let d:=sub (sub q a.c) b.c;Bool.rec false (let h:=land i g;Bool.rec false (Bool.rec false (let p:=xor g h;j1 e tt i o h g p a b fun nw=>i6 t (k8 j) fun m=>i6 s m fun r=>Nat.rec (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n2 n tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def E8 (m e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (k f:ℕ) (j l:W J) (h:d4) (tt:ℕ):ac:=Bool.rec false (let g:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (K5 d i ws a b j l h tt g) (beq (land g e) e)) (beq (lor (lor k f) (xor (land a.lo b.lo) (land a.hi b.hi))) m)
def F1 (j n e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (l f:ℕ) (k m:W J) (h:d4) (tt:ℕ):ac:=Bool.rec false (let g:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (K8 j d i ws a b k m h tt g) (beq (land g e) e)) (beq (lor (lor l f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) n)
def Q6 (l e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (s p:ℕ) (q r:W J) (i:d4) (tt:ℕ):ac:=let k:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s p;let h:=lor f m;Bool.rec (Bool.rec false (C0 l e d j ws a b g f q r i tt k n o m) (beq (lor h g.s1) l)) true (Bool.rec false (K5 d j ws a b q r i tt k) (beq h l))) (beq (land k e) e)
def Q7 (k m e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (t q:ℕ) (r s:W J) (i:d4) (tt:ℕ):ac:=let l:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t q;let h:=lor f n;Bool.rec (Bool.rec false (C1 k m e d j ws a b g f r s i tt l o p n) (beq (lor h g.s1) m)) true (Bool.rec false (K8 k d j ws a b r s i tt l) (beq h m))) (beq (land l e) e)
def o5 (j e d pz:ℕ) (k:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (s r:ℕ) (p q:W J) (h:d4) (tt:ℕ):ac:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));Bool.rec false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s r;let g:=lor f m;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Z6 j e d i ws a b p q h tt l n o m) k) true (Bool.rec false (Bool.rec false (C0 j e d i ws a b b f p q h tt l n o m) (beq (lor g b.s1) j)) kb)) true (Bool.rec false (Bool.rec false (C0 j e d i ws a b a f p q h tt l n o m) (beq (lor g a.s1) j)) ka)) true (Bool.rec false (K5 d i ws a b p q h tt l) (beq g j))) (beq (land l e) e)
def o6 (j k e d pz:ℕ) (l:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (t s:ℕ) (q r:W J) (h:d4) (tt:ℕ):ac:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));Bool.rec false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t s;let g:=lor f n;Bool.rec (Bool.rec (Bool.rec (Bool.rec false (Z9 j k e d i ws a b q r h tt m o p n) l) true (Bool.rec false (Bool.rec false (C1 j k e d i ws a b b f q r h tt m o p n) (beq (lor g b.s1) k)) kb)) true (Bool.rec false (Bool.rec false (C1 j k e d i ws a b a f q r h tt m o p n) (beq (lor g a.s1) k)) ka)) true (Bool.rec false (K8 j d i ws a b q r h tt m) (beq g k))) (beq (land m e) e)
def An (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:d4) (tt:ℕ):ac :=
 Bool.rec
  (Bool.rec (E8 l e d pz h ws a b j f i k g tt)
       (Q6 l e d pz h ws a b b j f i k g tt) kb)
  (Bool.rec (Q6 l e d pz h ws a b a j f i k g tt)
       (o5 l e d pz false h ws a true b true j f i k g tt) kb) ka
def At (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:d4) (tt:ℕ):ac :=
 Bool.rec
  (Bool.rec (F1 i m e d pz h ws a b k f j l g tt)
       (Q7 i m e d pz h ws a b b k f j l g tt) kb)
  (Bool.rec (Q7 i m e d pz h ws a b a k f j l g tt)
       (o6 i m e d pz false h ws a true b true k f j l g tt) kb) ka
def Z1 (v s o k ls pz:ℕ) (r:ℕ->ℕ->W J->ac) (ws:W J) (l1:d4):ac :=
 let dA:=E8 s o k pz r ws
 let dO:=F1 v s o k pz r ws
 let m (a:J) (e:W J) (l:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (dA a b h f e i g (land a.tt b.tt)))
   l [] d
 let t (a:J) (e:W J) (l:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (Bool.rec
      (let tt:=lor a.tt b.tt;
       Bool.rec (dO a b h f e i g tt) false (ble tt ls))
      (Bool.rec (dO a b h f e i g (lor a.tt b.tt)) true (dA a b h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   l [] d
 let u (a:J) (e:W J) (l:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (Bool.rec
      (Bool.rec
       (let tt:=land a.tt b.tt;
        Bool.rec (dA a b h f e i g tt) false (ble tt ls))
       false (ble b.tt ls))
      (dA a b h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   l [] d
 let p (a:J) (e:W J) (l:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (ih (b::i) (lor h b.s1)) true (let tt:=lor a.tt b.tt;
      Bool.rec (dO a b h f e i g tt) false (ble tt ls)))
   l [] d
 let q (a:J) (e:W J) (l:d4) (d:ℕ):ac :=
  d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    Bool.rec (Bool.rec (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (Bool.rec
      (let tt:=land a.tt b.tt;
       Bool.rec (dA a b h f e i g tt) false (ble tt ls))
      false (ble b.tt ls)))
   l [] d
 Bool.rec
  (d4.rec (motive:=fun _=>ac) false
   (fun a _ _ j _ =>
    Bool.rec
     (d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
      (fun a _ _ j ih e d =>
       Bool.rec (ih (a::e) (lor d a.s1)) true (Bool.rec
         (Bool.rec
          (u a e j d) (t a e j d) (ble a.tt ls))
         (m a e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (Bool.rec (d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
       (fun a2 _ _ n ih e d =>
        Bool.rec (ih (a2::e) (lor d a2.s1)) true (Bool.rec
          (q a2 e n d) (p a2 e n d) (ble a2.tt ls)))
       j [a] a.s1) true (m a [] j 0))
     (beq a.tt ls))
   l1)
  (d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun a _ _ j ih e d =>
    Bool.rec (ih (a::e) (lor d a.s1)) true (m a e j d))
   l1 [] 0)
  (beq ls 0)
def G5 (n m h e o ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (l1d:d4):ac :=
 Bool.rec
  (let ck (w:J):=beq (land (sub pz w.c) h) h
   let drA:=E8 m h e pz l ws
   let drO:=F1 n m h e pz l ws
   let doA:=An m h e pz l ws
   let doO:=At n m h e pz l ws
   t6 ws 0 0 fun _ d =>
   Ak (xor m d) ws
    (Ar pz h ws fun _ p=>v9 ls doA doO p)
    (fun v1 =>
     v9 ls
      (fun a _ b _ j f i k g tt =>
       Bool.rec (Bool.rec (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doA a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       Bool.rec (Bool.rec (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doO a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      l1d)
    (fun v1 v2 =>
     v9 ls
      (fun a _ b _ j f i k g tt =>
       Bool.rec (drA a b j f i k g tt)
        (Bool.rec (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       Bool.rec (drO a b j f i k g tt)
        (Bool.rec (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      l1d)
    (Z1 n m h e ls pz l ws l1d))
  (Ar pz h ws fun _ p =>
   v9 ls (o5 m h e pz true l ws) (o6 n m h e pz true l ws) p)
  (beq o m)
def J3 (j g e pz:ℕ) (s:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (u p:ℕ) (q t:W J) (k:d4) (tt:ℕ):ac :=
 let l:=land a.lo b.lo
 let o:=land a.hi b.hi
 let f:=xor l o
 let d:=lor u p
 Bool.rec false
  (let i:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
   Bool.rec false
    (let h:=land l f
    let n:=xor f h
    Bool.rec false
     (Bool.rec false
      (Bool.rec false
       (j0 e tt l o h f n a b fun nw =>
        i6 t (k8 k) fun m=>i6 q m fun r =>
         Nat.rec (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n1 tt ws))
      (P5 j h f n q t k))
     (Bool.rec (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def J5 (u j g e pz:ℕ) (s:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (v p:ℕ) (q t:W J) (k:d4) (tt:ℕ):ac :=
 let l:=lor a.lo b.lo
 let o:=lor a.hi b.hi
 let f:=xor l o
 let d:=lor v p
 Bool.rec false
  (let i:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
   Bool.rec false
    (let h:=land l f
    let n:=xor f h
    Bool.rec false
     (Bool.rec false
      (Bool.rec false
       (j1 e tt l o h f n a b fun nw =>
        i6 t (k8 k) fun m=>i6 q m fun r =>
         Nat.rec (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n2 u tt ws))
      (P5 j h f n q t k))
     (Bool.rec (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Ag (zc s d g ls pz:ℕ) (v:ℕ->ℕ->W J->ac) (ws:W J) (l2:e5):ac :=
 let bOneG (z0:ac) (a b:J) (t l u n:ℕ) (o p:W J) (f:e5) (tt e x z1:ℕ):ac :=
  let i:=xor x z1
  let j:=land x i
  let w:=lor (lor u n) j
  let z2 (q:ℕ) (k:J->W J->ac):ac :=
   Bool.rec false
    (Bool.rec
     (j0 g tt x z1 j i q a b fun nw=>i6 p (l7 f) fun m=>i6 o m fun r=>k nw r)
     (j1 g tt x z1 j i q a b fun nw=>i6 p (l7 f) fun m=>i6 o m fun r=>k nw r)
     z0)
    (Bool.rec (n1 tt ws) (n2 zc tt ws) z0)
  Bool.rec
   (Bool.rec
    (Bool.rec false
     (let y:=sub e b.c
      Bool.rec false (z2 (xor i j) fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun y _=>v nw.tt y (nw::b::r)) (add y 1)) (beq (land y d) d))
     (beq (lor w b.s0) s))
    true
    (Bool.rec false
     (let z:=sub e a.c
      Bool.rec false (z2 (xor i j) fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun z _=>v nw.tt z (nw::a::r)) (add z 1)) (beq (land z d) d))
     (beq (lor w a.s0) s)))
   true
   (let h:=lor t l
    Bool.rec false
     (let q:=xor i j
     Bool.rec false
      (Bool.rec false
       (z2 q fun nw r=>Nat.rec (motive:=fun _=>ac) false (fun e _=>v nw.tt e (nw::r)) (add e 1))
       (Y8 s j i q o p f))
      (Bool.rec (beq (lor h q) s) true (beq (lor h j) s)))
     (beq (lor h i) s))
 let za (a b:J) (t l u n:ℕ) (o p:W J) (f:e5) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  Bool.rec false (bOneG false a b t l u n o p f tt e (land a.lo b.lo) (land a.hi b.hi)) (beq (land e d) d)
 let zb (a b:J) (t l u n:ℕ) (o p:W J) (f:e5) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  Bool.rec false (bOneG true a b t l u n o p f tt e (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land e d) d)
 A0 ls za zb l2
def L6 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (j:d4):ac :=
 Bool.rec
  (v9 ls (fun a _ b _=>J3 h e d pz f ws a b)
          (fun a _ b _=>J5 i h e d pz f ws a b) j)
  (Au ws fun _ l2=>Ag i h e d ls pz f ws l2)
  (beq g h)
def L8 (zb v d g ls pz:ℕ) (z:ac) (j:ℕ->ℕ->W J->ac) (ws:W J) (l2:e5):ac :=
 let bOneG (w:ac) (a b:J) (t i:ℕ) (o p:W J) (f:e5) (tt e h l:ℕ):ac :=
  let q:=xor h l;
  let n:=lor (lor t i) q;
   let u (k:J->W J->ac):ac :=
    Bool.rec false
     (let x:=land h q;
      let z0:=xor q x;
       Bool.rec
        (j0 g tt h l x q z0 a b fun nw =>
         i6 p (l7 f) fun m=>i6 o m fun r=>k nw r)
        (j1 g tt h l x q z0 a b fun nw =>
         i6 p (l7 f) fun m=>i6 o m fun r=>k nw r)
        w)
     (Bool.rec (n1 tt ws) (n2 zb tt ws) w)
   Bool.rec (Bool.rec (Bool.rec (let s:=sub (sub e a.c) b.c;
     Bool.rec false
      (u fun nw r =>
       Bool.rec
        (j tt s (nw::a::b::r))
        (Bool.rec false (j tt s (nw::a::b::r)) (l5 v (nw::a::b::r)))
        z)
      (beq (land s d) d)) true (Bool.rec false
     (let z1:=sub e b.c;
      Bool.rec false (u fun nw r=>j tt z1 (nw::b::r)) (beq (land z1 d) d))
     (beq (lor n b.s1) v))) true (Bool.rec false
     (let z2:=sub e a.c;
      Bool.rec false (u fun nw r=>j tt z2 (nw::a::r)) (beq (land z2 d) d))
     (beq (lor n a.s1) v))) true (Bool.rec false (u fun nw r=>j tt e (nw::r)) (beq n v))
 let y (a b:J) (t i _ _:ℕ) (o p:W J) (f:e5) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   Bool.rec false
    (let h:=land a.lo b.lo;let l:=land a.hi b.hi;
     bOneG false a b t i o p f tt e h l)
    (beq (land e d) d)
 let za (a b:J) (t i _ _:ℕ) (o p:W J) (f:e5) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   Bool.rec false
    (let h:=lor a.lo b.lo;let l:=lor a.hi b.hi;
     bOneG true a b t i o p f tt e h l)
    (beq (land e d) d)
 A0 ls y za l2
def S2 (j i k g e nk:ℕ) (f:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac:=let sz:=g7 ws;let d:=succ nk;Bool.rec (Bool.rec false (S9 ws fun h l0=>Bool.rec false (Bool.rec (R8 j k g e d sz ls pz f ws l0 [] 0) (K0 j k g e ls pz f ws l0 [] 0) (beq sz (succ d))) (beq h k)) (ble sz (succ d))) true (v3 i ws)
def S7 (h l j g f nk:ℕ) (i k:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac:=let sz:=g7 ws;let e:=succ nk;Bool.rec (Bool.rec false (Bool.rec (Bool.rec (Bool.rec (Au ws fun d l2=>Bool.rec (C2 h j g d ls pz true i ws ws []) true (L8 h j g f ls pz (beq (succ (succ sz)) e) k ws l2)) (Ac ws fun d l1d=>Bool.rec (C2 h j g d ls pz true i ws ws []) true (G5 h j g f d ls pz k ws l1d)) (beq (succ sz) e)) (Ac ws fun d m=>Bool.rec (C2 h j g d ls pz false i ws ws []) true (L6 h j g f d ls pz k ws m)) (beq sz e)) (S9 ws fun d l0=>Bool.rec false (K0 h j g f ls pz i ws l0 [] 0) (beq d j)) (beq sz (succ e))) (ble sz (succ e))) true (v3 l ws)
def v8 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac):=let e:=shiftRight g 5;Nat.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>v3 d ws,fun _ _ ws=>v3 d ws) (fun k ih=>Nat.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>v4 false d f ws,fun _ _ ws=>v4 true d f ws) (fun k1 _=>Nat.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>x8 false h d f ws,fun _ _ ws=>x8 true h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun ih0 ih1=>(S2 h d i g e (succ (succ k2)) ih0,S7 h d i g e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def j8 (g d e h f:ℕ) (k:ℕ) (nb:ac) (ls pz:ℕ) (ws:W J):ac:=if nb then (v8 g d e h f k).2 ls pz ws else (v8 g d e h f k).1 ls pz ws
lemma Q4 (f e g h d k:ℕ) :
  v8 f e g h d (k+3) =
   (S2 f e h d (shiftRight d 5) (k+2)
    (v8 f e g h d (k+2)).1,
    S7 f e h d (shiftRight d 5) (k+2)
    (v8 f e g h d (k+2)).1
    (v8 f e g h d (k+2)).2):=by
 rfl
def A5 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J):W h7:=if chkT then (if beq (c8 false c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if l5 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def k4 (v g f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (r u:W J) (h:ac):W h7 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !i1 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then n2 v tt ws else n1 tt ws) then [] else
 let x:=if h then land a.a b.a else lor a.a b.a
 let y:=if h then lor a.b b.b else land a.b b.b
 let zc:=lor x y
 let k:=shiftRight f 5
 let znc:=xor k zc
 let p:=if h then lor a.lo b.lo else land a.lo b.lo
 let q:=if h then lor a.hi b.hi else land a.hi b.hi
 let m:=xor p q
 let j:=land p m
 let n:=xor m j
 let nw:J:=⟨tt,p,q,j,m,n,x,y,zc,znc⟩
 let other:=lor pmCut (c8 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then A5 g false (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||A7 g other j n a.s0 a.a0)
  then A5 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||A7 g other j n b.s0 b.a0)
  then A5 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then A5 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def k5 (h i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J) (a:J) (sa:ℕ) (j:W J) :
  W J->W J->ℕ->W h7
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=e6 d b
  let r:=e4 j k g
  k4 h i f d e sz ls pz ws a b sa sb pmCut r g false ++
  k4 h i f d e sz ls pz ws a b sa sb pmCut r g true ++
  k5 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def i5 (g i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W h7
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=e6 d a
  k5 g i f d e sz ls pz ws a sa h rest [] preCut ++
  i5 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def F6 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W J) (a:J) (f:ℕ) (r k:W J):W h7 :=
 let tt:=xor h a.tt
 if !A6 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !t7 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:J:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (c8 false k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def v5 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W h7
 | [],_,_=>[]
 | a::post,h,d =>
  F6 g i f e sz ls pz ws a d (h.reverse++post) post ++
  v5 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def p0 (f g e nk:ℕ) (p:ac×h7):W (ac×h7) :=
 let sz:=g7 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (c8 false p.2.ws) g then
   (i5 f g e false d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (i5 f g e true d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (v5 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma m0 {α:Type} (c:ac) (l:W α) (f:α->ac) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c<;>simp
lemma m1 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J) (f:h7->ac) :
  (A5 d chkT chkS ls pz c).any f =
   if chkT then (beq (c8 false c) d&&f ⟨ls,pz,c⟩)
   else if chkS then (l5 d c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold A5;cases chkT<;>cases chkS<;>cases beq (c8 false c) d<;>cases l5 d c<;>simp
lemma P7 (nw a b:J) (e f d:W J) :
  c8 false (nw::a::b::e4 e f d) =
   lor (b4 (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 simp only[e4,m3,n9,z5,Z2,e6,i7];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (c8 false e).testBit r<;>cases (c8 false f).testBit r<;>cases (c8 false d).testBit r<;>rfl
lemma z3 (nw a:J) (e f d:W J) :
  c8 false (nw::a::e4 e f d) =
   lor (lor (lor (lor (b4 e) (b4 f)) (b4 d)) nw.s0) a.s0:=by
 simp only[e4,m3,n9,z5,Z2,e6,i7];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (c8 false e).testBit r<;>cases (c8 false f).testBit r<;>cases (c8 false d).testBit r<;>rfl
lemma Yh (o l e d ls pz:ℕ) (j:ℕ->ℕ->W J->ac)
  (ws:W J) (a b:J) (k:ℕ) (m n f:W J) :
  (Bool.rec false
   (J6 l e (shiftRight e 5) pz j ws a b k (b4 f) m n (q8 f) (land a.tt b.tt))
   (i1 ls a.tt b.tt (land a.tt b.tt))) =
  (k4 o l e false d (succ d) ls pz ws a b a.s0 b.s0 k (e4 m n f) f false).any
   (fun s=>j s.ls s.pz s.ws):=by
 unfold J6 j0 k4 e4;simp only[g3,k6,Y4,m3,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have i:ble (succ d) d=false:=by
  cases h:ble (succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have g:ble (succ (succ d)) d=false:=by
  cases h:ble (succ (succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i1 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor k (c8 false f)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) l
   . cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
     cases n1 (land a.tt b.tt) ws<;>simp[i,g]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n1 (land a.tt b.tt) ws<;>simp[i,g,m1]
lemma Yo (g m e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac)
  (ws:W J) (a b:J) (l:ℕ) (n o f:W J) :
  (Bool.rec false
   (J9 g m e (shiftRight e 5) pz k ws a b l (b4 f) n o (q8 f) (lor a.tt b.tt))
   (i1 ls a.tt b.tt (lor a.tt b.tt))) =
  (k4 g m e false d (succ d) ls pz ws a b a.s0 b.s0 l (e4 n o f) f true).any
   (fun s=>k s.ls s.pz s.ws):=by
 unfold J9 j1 k4 e4;simp only[g3,k6,Y4,m3,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have j:ble (succ d) d=false:=by
  cases h:ble (succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have i:ble (succ (succ d)) d=false:=by
  cases h:ble (succ (succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i1 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor l (c8 false f)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m
   . cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
     cases n2 g (lor a.tt b.tt) ws<;>simp[j,i]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n2 g (lor a.tt b.tt) ws<;>simp[j,i,m1]
lemma Q8 (i l d e ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) :
  ∀ m g n,
   K0 i l d (shiftRight d 5) ls pz f ws (q8 m) g n =
    (i5 i l d false e (succ e) ls pz ws m g n).any (fun s=>f s.ls s.pz s.ws):=by
 have o:∀ a g m k j,
   n6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
    (fun b p h ih2 k j =>
     Bool.rec (Bool.rec (ih2 (b::k) (lor j b.s0)) true (g9 (lor a.tt b.tt) fun tt=>Bool.rec false (J9 i l d (shiftRight d 5) pz f ws a b j p g k h tt) (i1 ls a.tt b.tt tt))) true (g9 (land a.tt b.tt) fun tt=>Bool.rec false (J6 l d (shiftRight d 5) pz f ws a b j p g k h tt) (i1 ls a.tt b.tt tt)))
    (q8 m) k j =
   (k5 i l d false e (succ e) ls pz ws a a.s0 g m k j).any (fun s=>f s.ls s.pz s.ws):=by
  intro a g m;induction m with
  | nil=>intro _ _;rfl
  | cons b h ih =>
   intro k j;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (g9 (lor a.tt b.tt) fun tt=>Bool.rec false (J9 i l d (shiftRight d 5) pz f ws a b j (b4 h) g k (q8 h) tt) (i1 ls a.tt b.tt tt))) true (g9 (land a.tt b.tt) fun tt=>Bool.rec false (J6 l d (shiftRight d 5) pz f ws a b j (b4 h) g k (q8 h) tt) (i1 ls a.tt b.tt tt))=_;rw[e8,e8,ih];simp only[k5,e6,aq];rw[Bool.or_assoc];congr 1
   . rw[f3];simpa only[e4,bd] using Yh i l d e ls pz f ws a b j g k h
   . congr 1;rw[f3];simpa only[e4,bd] using Yo i l d e ls pz f ws a b j g k h
 intro m;induction m with
 | nil=>intro _ _;rfl
 | cons a q ih =>
  intro g n
  conv_lhs=>unfold K0
  change Bool.rec (motive:=fun _=>ac) (K0 i l d (shiftRight d 5) ls pz f ws (q8 q) (a::g) (lor n a.s0)) true _=_;rw[e8,ih];simp only[i5,e6,aq];congr 1;exact o a g q [] n
lemma Fb (h o d e sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (y:sz<=e) :
  ∀ r i n,
   R8 h o d (shiftRight d 5) e sz ls pz l ws (q8 r) i n =
    (i5 h o d false e sz ls pz ws r i n).any (fun s=>l s.ls s.pz s.ws):=by
 have x:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have w:ble sz e=true:=ble_eq.mpr y
 have v:∀ (g:ac) (a b:J) (j:ℕ) (i k f:W J),
   (Bool.rec false
    (g9 (sub pz (if g then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun m =>
     Bool.rec false
      (g9 (if g then lor a.lo b.lo else land a.lo b.lo) fun p =>
       g9 (if g then lor a.hi b.hi else land a.hi b.hi) fun q =>
        F7 h o d (shiftRight d 5) e sz pz l ws g a b j (b4 f) i k (q8 f)
         (if g then lor a.tt b.tt else land a.tt b.tt) m p q)
      (beq (land m d) d))
    (i1 ls a.tt b.tt (if g then lor a.tt b.tt else land a.tt b.tt))) =
   (k4 h o d false e sz ls pz ws a b a.s0 b.s0 j (e4 i k f) f g).any (fun s=>l s.ls s.pz s.ws):=by
  intro g a b j i k f;unfold F7 j0 j1 k4 e4
  simp only[f3,g3,A4,k6,Y4,m3,x,w,
   al,ak,aj,an,ao,ap]
  cases g<;>simp only[↓reduceIte,ae]
  . cases i1 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n1 (land a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,m0,m1,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,Bool.and_assoc];congr 1;congr 1
          . rw[Bool.and_left_comm]
          . congr 1
            . rw[Bool.and_left_comm]
  . cases i1 ls a.tt b.tt (lor a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n2 h (lor a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,m0,m1,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,Bool.and_assoc];congr 1;congr 1
          . rw[Bool.and_left_comm]
          . congr 1
            . rw[Bool.and_left_comm]
 intro r;induction r with
 | nil=>intro _ _;rfl
 | cons a u ih =>
  intro i n
  conv_lhs=>unfold R8
  change Bool.rec (motive:=fun _=>ac) (R8 h o d (shiftRight d 5) e sz ls pz l ws (q8 u) (a::i) (lor n a.s0)) true _=_;rw[e8,ih];simp only[i5,e6,aq];congr 1;clear ih
  have z:∀ rem2 k j,
    n6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
     (fun b t f ih2 k j =>
      Bool.rec (Bool.rec (ih2 (b::k) (lor j b.s0)) true (g9 (lor a.tt b.tt) fun tt =>
        Bool.rec false
         (g9 (sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun m =>
          Bool.rec false
           (g9 (lor a.lo b.lo) fun p=>g9 (lor a.hi b.hi) fun q =>
            F7 h o d (shiftRight d 5) e sz pz l ws true a b j t i k f tt m p q)
           (beq (land m d) d))
         (i1 ls a.tt b.tt tt))) true (g9 (land a.tt b.tt) fun tt =>
        Bool.rec false
         (g9 (sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun m =>
          Bool.rec false
           (g9 (land a.lo b.lo) fun p=>g9 (land a.hi b.hi) fun q =>
            F7 h o d (shiftRight d 5) e sz pz l ws false a b j t i k f tt m p q)
           (beq (land m d) d))
         (i1 ls a.tt b.tt tt)))
     (q8 rem2) k j =
    (k5 h o d false e sz ls pz ws a a.s0 i rem2 k j).any (fun s=>l s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b f ih2 =>
    intro k j;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (g9 (lor a.tt b.tt) _)) true (g9 (land a.tt b.tt) _)=_;rw[e8,e8,ih2];simp only[k5,e6,aq,bd];congr 1
    . rw[f3];have hF:=v false a b j i k f;simp only[ae,↓reduceIte,e4] at hF;exact hF
    . congr 1;rw[f3];have hT:=v true a b j i k f;simp only[↓reduceIte,e4] at hT;exact hT
  exact z u [] n
lemma Z4 (i l e j f sz ls pz:ℕ) (d:ac)
  (k:ℕ->ℕ->W J->ac) (ws:W J)
  (t:sz<=f) (u:d=ble (succ sz) f) :
  ∀ o g,
   C2 i l e j ls pz d k ws o g=true ->
    (v5 i l e f sz ls pz ws o g (b4 g)).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have p:ble sz f=true:=ble_eq.mpr t;intro o;induction o with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro g h;change Bool.rec (motive:=fun _=>ac) (C2 i l e j ls pz d k ws m (a::g)) true _=true at h;rw[e8,af] at h;simp only[v5,aq,af];rcases h with h1 | h2
  . left;unfold F6;simp only[Al,g3,k6,m3] at h1
    by_cases hw:beq (lor j a.s1) l=true
    . simp only[hw,↓reduceIte] at h1
      by_cases hp:A6 ls a.tt (xor i a.tt)=true
      . simp only[hp,↓reduceIte] at h1
        by_cases hg:beq (land (sub pz a.c) e) e=true
        . simp only[hg,↓reduceIte] at h1
          by_cases hf:t7 i (xor i a.tt) ws=true
          . simp only[hf,↓reduceIte,A4,af] at h1
            simp only[hp,hg,hf,ai,ae,↓reduceIte,aq,
             m0,List.any_cons,bc,bq,p,ak,
             <- u,m3,af]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (c8 false g) (c8 false m)) a.a0) l=true
              . simp only[hb,↓reduceIte] at hd;exact ag.mpr ⟨hb,hd⟩
              . simp only[hb] at hd;cases hd
            . right
              by_cases ha:d=true
              . simp only[ha,↓reduceIte] at hk
                by_cases n:beq (land (sub (sub pz a.c) a.c) e) e=true
                . simp only[n,↓reduceIte] at hk
                  by_cases q:beq (lor (lor (lor (c8 false g) (c8 false m)) a.a0) a.s0) l=true
                  . simp only[q,↓reduceIte] at hk;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨ha,n⟩,q⟩,hk⟩
                  . simp only[q] at hk;cases hk
                . simp only[n] at hk;cases hk
              . simp only[ha] at hk;cases hk
          . simp only[hf] at h1;cases h1
        . simp only[hg] at h1;cases h1
      . simp only[hp] at h1;cases h1
    . simp only[hw] at h1;cases h1
  . right
    have r:b4 (a::g)=lor (b4 g) a.s0:=by
     change a.s0|||b4 g=b4 g|||a.s0;exact bl _ _
    rw[<- r];exact ih (a::g) h2
abbrev I3 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac) (a:J) (pre:W J) (l:e5) (mid:W J) (pm1 pm0:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (g9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) l mid pm1 pm0
abbrev O3 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac) (a:J) (pre:W J) (l:e5) (mid:W J) (pm1 pm0:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (Bool.rec
    (g9 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
    (Bool.rec (g9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) true (g9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt))
    (beq b.tt ls))) l mid pm1 pm0
abbrev O2 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac) (a:J) (pre:W J) (l:e5) (mid:W J) (pm1 pm0:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec
    (Bool.rec (g9 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))
    (g9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (beq b.tt ls))) l mid pm1 pm0
abbrev M0 (ls:ℕ) (doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac) (a:J) (pre:W J) (l:e5) (mid:W J) (pm1 pm0:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g9 (lor a.tt b.tt) fun tt=>Bool.rec (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))) l mid pm1 pm0
abbrev L9 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac) (a:J) (pre:W J) (l:e5) (mid:W J) (pm1 pm0:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   Bool.rec (Bool.rec (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (g9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (Bool.rec (g9 (land a.tt b.tt) fun tt=>Bool.rec (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))) l mid pm1 pm0
abbrev T2 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac) (l:e5) (pre:W J) (pre1 pre0:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0=>Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (I3 doAnd doOr a pre rest [] pre1 pre0)) l pre pre1 pre0
abbrev T3 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac) (l:e5) (pre:W J) (pre1 pre0:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0 =>
   Bool.rec (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (Bool.rec
    (Bool.rec (O2 ls doAnd doOr a pre rest [] pre1 pre0) (O3 ls doAnd doOr a pre rest [] pre1 pre0) (ble a.tt ls))
    (I3 doAnd doOr a pre rest [] pre1 pre0) (beq a.tt ls))) l pre pre1 pre0
abbrev T4 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac) (l:e5) (pre:W J) (pre1 pre0:ℕ):ac :=
 e5.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a2 _ _ rest2 ih pre pre1 pre0 =>
   Bool.rec (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) true (Bool.rec (L9 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (M0 ls doOr a2 pre rest2 [] pre1 pre0) (ble a2.tt ls))) l pre pre1 pre0
lemma R2 (v z o k sz ls pz:ℕ) (r:ℕ->ℕ->W J->ac) (ws:W J)
  (p u:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac)
  (z1:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i1 ls a.tt b.tt (land a.tt b.tt)=true ->
   p a b (lor (c0 d) (c0 e)) (c0 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) (land a.tt b.tt)=true ->
   (k4 v z o true k sz ls pz ws a b a.s1 b.s1 (lor (c0 d) (c0 e)) (e4 d e f) f false).any (fun s=>r s.ls s.pz s.ws)=true)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i1 ls a.tt b.tt (lor a.tt b.tt)=true ->
   u a b (lor (c0 d) (c0 e)) (c0 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) (lor a.tt b.tt)=true ->
   (k4 v z o true k sz ls pz ws a b a.s1 b.s1 (lor (c0 d) (c0 e)) (e4 d e f) f true).any (fun s=>r s.ls s.pz s.ws)=true) :
  A0 ls p u (f4 ws)=true ->
   (i5 v z o true k sz ls pz ws ws [] 0).any (fun s=>r s.ls s.pz s.ws)=true:=by
 have m:∀ (x:J) (xs:W J),lor (c0 xs) x.s1=c0 (x::xs):=fun x xs=>by
  change c0 xs|||x.s1=x.s1|||c0 xs;exact bl _ _
 have t:∀ (x:J) (xs:W J),lor (b4 xs) x.s0=b4 (x::xs):=fun x xs=>by
  change b4 xs|||x.s0=x.s0|||b4 xs;exact bl _ _
 have j:∀ (d e:W J) (b:J),lor (lor (c0 d) (c0 e)) b.s1=lor (c0 d) (c0 (b::e)):=fun d e b=>by
  change (c0 d|||c0 e)|||b.s1=c0 d|||(b.s1|||c0 e);rw[bk,bl (c0 e) b.s1]
 have q:∀ (d e:W J) (b:J),lor (lor (b4 d) (b4 e)) b.s0=lor (b4 d) (b4 (b::e)):=fun d e b=>by
  change (b4 d|||b4 e)|||b.s0=b4 d|||(b.s0|||b4 e);rw[bk,bl (b4 e) b.s0]
 have i:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra zr;have:=ble_eq.mpr (cy zr);rw[this] at h;cases h
 unfold A0;dsimp only
 have zd:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (ls=0\/a.tt=ls) ->
   I3 p u a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true ->
   (k5 v z o true k sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zl h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (g9 (lor a.tt b.tt) fun tt=>u a b (lor (c0 d) (c0 e)) (c0 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) tt)) true (g9 (land a.tt b.tt) fun tt=>p a b (lor (c0 d) (c0 e)) (c0 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) tt)=true at h;rw[e8,e8,f3,f3,af,af] at h;simp only[k5,e6,aq,af];rcases h with h1 | h2 | h3
   . left;left;exact z1 a b d e f l (o4 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zf a b d e f l (o4 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zl h3
 have zs:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   O3 ls p u a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true ->
   (k5 v z o true k sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[k5,e6,aq,af];rcases h with h1 | h2
   . simp only[f3,g3,A4] at h1
     by_cases za:beq b.tt ls=true
     . simp only[za,↓reduceIte,af] at h1;have zp:b.tt=ls:=beq_eq.mp za;rcases h1 with ha1 | ho1
       . left;left;exact z1 a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ha1
       . left;right;exact zf a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ho1
     . simp only[za,ae,↓reduceIte] at h1
       cases n:ble (lor a.tt b.tt) ls
       . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
       . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zt:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   O2 ls p u a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true ->
   (k5 v z o true k sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true at h;rw[e8,e8,af,af] at h;simp only[k5,e6,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f3,g3] at h1
     by_cases za:beq b.tt ls=true
     . simp only[za,↓reduceIte] at h1;exact z1 a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inl (beq_eq.mp za))))) h1
     . simp only[za,ae,↓reduceIte] at h1
       cases zi:ble b.tt ls
       . simp only[zi,ae,↓reduceIte] at h1
         cases zb:ble (land a.tt b.tt) ls
         . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
         . simp only[zb,↓reduceIte] at h1;cases h1
       . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f3] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (Z0 a.tt b.tt);exact zf a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have zn:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   M0 ls u a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true ->
   (k5 v z o true k sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[k5,e6,aq,af];rcases h with h1 | h2
   . simp only[f3,g3] at h1
     cases n:ble (lor a.tt b.tt) ls
     . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
     . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zo:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   L9 ls p u a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true ->
   (k5 v z o true k sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true at h;rw[e8,e8,af,af] at h;simp only[k5,e6,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f3,g3] at h1
     cases zi:ble b.tt ls
     . simp only[zi,ae,↓reduceIte] at h1
       cases zb:ble (land a.tt b.tt) ls
       . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
       . simp only[zb,↓reduceIte] at h1;cases h1
     . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f3] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (Z0 a.tt b.tt);exact zf a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have ze:∀ g d,
   ws=d.reverse++g ->
   ls=0 ->
   T2 p u (f4 g) d (c0 d) (b4 d)=true ->
   (i5 v z o true k sz ls pz ws g d (c0 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a w ih =>
   intro d l zl h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[i5,e6,aq,af];rcases h with h1 | h2
   . left;have z2:c0 d=lor (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
     have zk:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[z2,zk] at h1;rw[z2];exact zd a d w [] (by simpa using l) (inl zl) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) zl h2
 have zj:∀ g d,
   ws=d.reverse++g ->
   T3 ls p u (f4 g) d (c0 d) (b4 d)=true ->
   (i5 v z o true k sz ls pz ws g d (c0 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a w ih =>
   intro d l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[i5,e6,aq,af];rcases h with h1 | h2
   . left;have z2:c0 d=lor (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
     have zk:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[z2,zk] at h1;rw[z2];rw[g3] at h1
     by_cases zc:beq a.tt ls=true
     . simp only[zc,↓reduceIte] at h1;exact zd a d w [] (by simpa using l) (inr (beq_eq.mp zc)) h1
     . simp only[zc,ae,↓reduceIte] at h1;rw[g3] at h1
       cases n:ble a.tt ls
       . simp only[n,ae,↓reduceIte] at h1;exact zt a d w [] (by simpa using l) (i _ _ n) h1
       . simp only[n,↓reduceIte] at h1;exact zs a d w [] (by simpa using l) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) h2
 have zm:∀ g d,
   ws=d.reverse++g ->
   T4 ls p u (f4 g) d (c0 d) (b4 d)=true ->
   (i5 v z o true k sz ls pz ws g d (c0 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a2 zg ih =>
   intro d l h;change Bool.rec (motive:=fun _=>ac) _ true _=true at h;rw[e8,af] at h;simp only[i5,e6,aq,af];rcases h with h1 | h2
   . left;have z2:c0 d=lor (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
     have zk:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[z2,zk] at h1;rw[z2];rw[g3] at h1
     cases n:ble a2.tt ls
     . simp only[n,ae,↓reduceIte] at h1;exact zo a2 d zg [] (by simpa using l) (i _ _ n) h1
     . simp only[n,↓reduceIte] at h1;exact zn a2 d zg [] (by simpa using l) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a2::d) (by simpa[be,bd] using l) h2
 intro h;rw[g3] at h
 by_cases h0:beq ls 0=true
 . simp only[h0,↓reduceIte] at h;exact ze ws [] rfl (beq_eq.mp h0) h
 . simp only[h0,ae,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a w =>
    change Bool.rec (motive:=fun _=>ac) _ _ (beq a.tt ls)=true at h;rw[g3] at h
    by_cases zc:beq a.tt ls=true
    . simp only[zc,↓reduceIte] at h;rw[e8,af] at h;simp only[i5,e6,aq,af];rcases h with h1 | h2
      . left;exact zd a [] w [] rfl (inr (beq_eq.mp zc)) h1
      . right;have zu:c0 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zv:b4 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zq:lor 0 a.s1=c0 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw[<- zu,<- zv] at h2;rw[zq];exact zm w [a] rfl h2
    . simp only[zc,ae,↓reduceIte] at h;exact zj (a::w) [] rfl h
lemma Q3 (z z2 p l sz ls pz:ℕ) (u:ℕ->ℕ->W J->ac) (ws:W J)
  (zy:(ws.map J.tt).Nodup)
  (q w:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (k4 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (c0 d) (c0 e)) (e4 d e f) f false).any (fun s=>u s.ls s.pz s.ws)=true ->
   i1 ls a.tt b.tt (land a.tt b.tt)=true /\
   q a b (lor (c0 d) (c0 e)) (c0 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) (land a.tt b.tt)=true)
  (zr:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (k4 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (c0 d) (c0 e)) (e4 d e f) f true).any (fun s=>u s.ls s.pz s.ws)=true ->
   i1 ls a.tt b.tt (lor a.tt b.tt)=true /\
   w a b (lor (c0 d) (c0 e)) (c0 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) (lor a.tt b.tt)=true) :
  (i5 z z2 p true l sz ls pz ws ws [] 0).any (fun s=>u s.ls s.pz s.ws)=true ->
   A0 ls q w (f4 ws)=true:=by
 have n:∀ (x:J) (xs:W J),lor (c0 xs) x.s1=c0 (x::xs):=fun x xs=>by
  change c0 xs|||x.s1=x.s1|||c0 xs;exact bl _ _
 have v:∀ (x:J) (xs:W J),lor (b4 xs) x.s0=b4 (x::xs):=fun x xs=>by
  change b4 xs|||x.s0=x.s0|||b4 xs;exact bl _ _
 have j:∀ (d e:W J) (b:J),lor (lor (c0 d) (c0 e)) b.s1=lor (c0 d) (c0 (b::e)):=fun d e b=>by
  change (c0 d|||c0 e)|||b.s1=c0 d|||(b.s1|||c0 e);rw[bk,bl (c0 e) b.s1]
 have r:∀ (d e:W J) (b:J),lor (lor (b4 d) (b4 e)) b.s0=lor (b4 d) (b4 (b::e)):=fun d e b=>by
  change (b4 d|||b4 e)|||b.s0=b4 d|||(b.s0|||b4 e);rw[bk,bl (b4 e) b.s0]
 have i:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=ble_eq.mp hb;omega
 unfold A0;dsimp only
 have zk:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   I3 q w a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e m h;simp only[k5,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true (g9 (lor a.tt b.tt) fun tt=>w a b (lor (c0 d) (c0 e)) (c0 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) tt)) true (g9 (land a.tt b.tt) fun tt=>q a b (lor (c0 d) (c0 e)) (c0 f) (lor (b4 d) (b4 e)) (b4 f) d e (f4 f) tt)=true;rw[e8,e8,f3,f3,af,af];rcases h with (h1 | h2) | h3
   . left;exact (zf a b d e f m h1).2
   . right;left;simpa only[f3] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) h3
 have x1:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls ->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   O3 ls q w a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze h;simp only[k5,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with (h1 | h2) | h3
   . left;simp only[f3,g3,A4];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o4 _ _ _ _).mp z0;have zm:land a.tt b.tt<=ls:=le_trans (Y6 a.tt b.tt) ze;have zz:b.tt=ls:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact h | omega
     simp only[beq_eq.mpr zz,↓reduceIte,af,za,true_or]
   . left;simp only[f3,g3,A4];have ⟨z0,za⟩:=zr a b d e f m h2
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,af,za,or_true]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o4 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       simp only[zi,i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze h3
 have x2:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls ->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   O2 ls q w a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o h;simp only[k5,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true;rw[e8,e8,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f3,g3];have ⟨z0,za⟩:=zf a b d e f m h1
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,za]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o4 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       have zn:ls < b.tt:=lt_of_lt_of_le zb (Eu a.tt b.tt);simp only[zi,i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f3] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o h3
 have zv:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls->(∀ b ∈ g,b.tt≠ls) ->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   M0 ls w a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[k5,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(o4 _ _ _ _).mp (zf a b d e f m h1).1;have zm:land a.tt b.tt<=ls:=le_trans (Y6 a.tt b.tt) ze;rcases hpor' with h | h | h | h<;>first | exact k h | exact o h | exact z1 h | omega
   . left;simp only[f3,g3];have ⟨z0,za⟩:=zr a b d e f m h2;have hpor':=(o4 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     simp only[i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze (fun x hx=>zd x (by simp[hx])) h3
 have zw:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->(∀ b ∈ g,b.tt≠ls) ->
   (k5 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   L9 ls q w a d (f4 g) e (lor (c0 d) (c0 e)) (lor (b4 d) (b4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[k5,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (Bool.rec (motive:=fun _=>ac) _ true _) true _=true;rw[e8,e8,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f3,g3];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o4 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     have zn:ls < b.tt:=lt_of_lt_of_le zb (Eu a.tt b.tt);simp only[i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f3] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o (fun x hx=>zd x (by simp[hx])) h3
 have zl:∀ g d,
   ws=d.reverse++g ->
   (i5 z z2 p true l sz ls pz ws g d (c0 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   T2 q w (f4 g) d (c0 d) (b4 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a t ih =>
   intro d m h;simp only[i5,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with h1 | h2
   . left;have zg:c0 d=lor (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
     have zs:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[zg] at h1;rw[zg,zs];exact zk a d t [] (by simpa using m) h1
   . right;rw[n] at h2;rw[n,v];exact ih (a::d) (by simpa[be,bd] using m) h2
 have zq:∀ g d,
   ws=d.reverse++g ->
   ls≠0 ->
   (i5 z z2 p true l sz ls pz ws g d (c0 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   T3 ls q w (f4 g) d (c0 d) (b4 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a t ih =>
   intro d m k h;simp only[i5,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with h1 | h2
   . left;have zg:c0 d=lor (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
     have zs:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[zg] at h1;rw[zg,zs];rw[g3]
     by_cases zj:beq a.tt ls=true
     . simp only[zj,↓reduceIte];exact zk a d t [] (by simpa using m) h1
     . simp only[zj,ae,↓reduceIte];have o:a.tt≠ls:=fun he=>zj (beq_eq.mpr he)
       cases zo:ble a.tt ls
       .
        exact x2 a d t [] (by simpa using m) k o h1
       .
        exact x1 a d t [] (by simpa using m) k o (ble_eq.mp zo) h1
   . right;rw[n] at h2;rw[n,v];exact ih (a::d) (by simpa[be,bd] using m) k h2
 have zt:∀ g d,
   ws=d.reverse++g ->
   ls≠0->(∀ x ∈ g,x.tt≠ls) ->
   (i5 z z2 p true l sz ls pz ws g d (c0 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   T4 ls q w (f4 g) d (c0 d) (b4 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zh ih =>
   intro d m k zd h;have zp:a2.tt≠ls:=zd a2 (by simp);have zc:∀ x ∈ zh,x.tt≠ls:=fun x hx=>zd x (by simp[hx]);simp only[i5,e6,aq,af] at h;change Bool.rec (motive:=fun _=>ac) _ true _=true;rw[e8,af];rcases h with h1 | h2
   . left;have zg:c0 d=lor (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
     have zs:b4 d=lor (b4 d) (b4 []):=by change b4 d=b4 d|||0;simp
     rw[zg] at h1;rw[zg,zs]
     cases zo:ble a2.tt ls
     .
      exact zw a2 d zh [] (by simpa using m) k zp zc h1
     .
      exact zv a2 d zh [] (by simpa using m) k zp (ble_eq.mp zo) zc h1
   . right;rw[n] at h2;rw[n,v];exact ih (a2::d) (by simpa[be,bd] using m) k zc h2
 intro h;rw[g3]
 by_cases h0:beq ls 0=true
 . simp only[h0,↓reduceIte];exact zl ws [] rfl h
 . simp only[h0,ae,↓reduceIte];have k:ls≠0:=fun he=>h0 (beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a t =>
    change Bool.rec (motive:=fun _=>ac) _ _ (beq a.tt ls)=true;rw[g3]
    by_cases zj:beq a.tt ls=true
    . simp only[zj,↓reduceIte];rw[e8,af];simp only[i5,e6,aq,af] at h;rcases h with h1 | h2
      . left;exact zk a [] t [] rfl h1
      . right;have xa:c0 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have xb:b4 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zx:lor 0 a.s1=c0 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zu:a.tt ∉ t.map J.tt:=(bf.mp zy).1
        have zc:∀ x ∈ t,x.tt≠ls:=fun x hx he =>
         zu (az.mpr ⟨x,hx,he.trans (beq_eq.mp zj).symm⟩)
        rw[zx] at h2;rw[<- xa,<- xb];exact zt t [a] rfl k zc h2
    . simp only[zj,ae,↓reduceIte];exact zq (a::t) [] rfl k h
lemma Q5 (ck:J->ac) (ls:ℕ)
  (n o:J->ac->J->ac->ℕ->ℕ->W J->W J->d4->ℕ->ac)
  (fAnd fOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e5->ℕ->ac)
  (hA:∀ a b f d e h tt,
   n a (ck a) b (ck b) f (c0 h) d e (f5 ck h) tt =
   fAnd a b f (c0 h) (lor (b4 d) (b4 e)) (b4 h) d e (f4 h) tt)
  (hO:∀ a b f d e h tt,
   o a (ck a) b (ck b) f (c0 h) d e (f5 ck h) tt =
   fOr a b f (c0 h) (lor (b4 d) (b4 e)) (b4 h) d e (f4 h) tt)
  (ws:W J) :
  v9 ls n o (f5 ck ws)=A0 ls fAnd fOr (f4 ws):=by
 have m:∀ (x:J) (xs:W J),lor (b4 xs) x.s0=b4 (x::xs):=fun x xs=>by
  change b4 xs|||x.s0=x.s0|||b4 xs;exact bl _ _
 have k:∀ (d e:W J) (b:J),lor (lor (b4 d) (b4 e)) b.s0=lor (b4 d) (b4 (b::e)):=fun d e b=>by
  change (b4 d|||b4 e)|||b.s0=b4 d|||(b.s0|||b4 e);rw[bk,bl (b4 e) b.s0]
 have w:∀ d:W J,b4 d=lor (b4 d) (b4 []):=fun d=>by change b4 d=b4 d|||0;simp
 have z0:∀ a:J,a.s0=b4 [a]:=fun a=>by change a.s0=a.s0|||0;simp
 let iF (a:J) (ka:ac) (d:W J) (g:d4):=d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (n a ka b kb f j d e h (land a.tt b.tt))) g
 let iL (a:J) (ka:ac) (d:W J) (g:d4):=d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (ih (b::e) (lor f b.s1)) true (Bool.rec (let tt:=lor a.tt b.tt;Bool.rec (o a ka b kb f j d e h tt) false (ble tt ls)) (Bool.rec (o a ka b kb f j d e h (lor a.tt b.tt)) true (n a ka b kb f j d e h (land a.tt b.tt))) (beq b.tt ls))) g
 let iG (a:J) (ka:ac) (d:W J) (g:d4):=d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (Bool.rec (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb f j d e h tt) false (ble tt ls)) false (ble b.tt ls)) (n a ka b kb f j d e h (land a.tt b.tt)) (beq b.tt ls))) g
 let iLN (a:J) (ka:ac) (d:W J) (g:d4):=d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (ih (b::e) (lor f b.s1)) true (let tt:=lor a.tt b.tt;Bool.rec (o a ka b kb f j d e h tt) false (ble tt ls))) g
 let iGN (a:J) (ka:ac) (d:W J) (g:d4):=d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>Bool.rec (Bool.rec (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (Bool.rec (let tt:=land a.tt b.tt;Bool.rec (n a ka b kb f j d e h tt) false (ble tt ls)) false (ble b.tt ls))) g
 have q:∀ a d g e f,iF a (ck a) d (f5 ck g) e f=I3 fAnd fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iF,f5,f4,I3] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have y:∀ a d g e f,iL a (ck a) d (f5 ck g) e f=O3 ls fAnd fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iL,f5,f4,O3] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have z:∀ a d g e f,iG a (ck a) d (f5 ck g) e f=O2 ls fAnd fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iG,f5,f4,O2] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have u:∀ a d g e f,iLN a (ck a) d (f5 ck g) e f=M0 ls fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iLN,f5,f4,M0] at ih ⊢;rw[hO,k,ih (b::e) (lor f b.s1)];rfl
 have v:∀ a d g e f,iGN a (ck a) d (f5 ck g) e f=L9 ls fAnd fOr a d (f4 g) e f (lor (b4 d) (b4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iGN,f5,f4,L9] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have t:∀ g d i,d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>Bool.rec (ih (a::d) (lor i a.s1)) true (iF a ka d l [] i)) (f5 ck g) d i=T2 fAnd fOr (f4 g) d i (b4 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f5,f4,T2];rw[q,m,<- w d,ih (a::d) (lor i a.s1)]
 have s:∀ g d i,d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>Bool.rec (ih (a::d) (lor i a.s1)) true (Bool.rec (Bool.rec (iG a ka d l [] i) (iL a ka d l [] i) (ble a.tt ls)) (iF a ka d l [] i) (beq a.tt ls))) (f5 ck g) d i=T3 ls fAnd fOr (f4 g) d i (b4 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f5,f4,T3];rw[z,y,q,m,<- w d,ih (a::d) (lor i a.s1)]
 have r:∀ g d i,d4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a2 ka2 _ p ih d i=>Bool.rec (ih (a2::d) (lor i a2.s1)) true (Bool.rec (iGN a2 ka2 d p [] i) (iLN a2 ka2 d p [] i) (ble a2.tt ls))) (f5 ck g) d i=T4 ls fAnd fOr (f4 g) d i (b4 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a2 p ih=>intro d i;dsimp only[f5,f4,T4];rw[v,u,m,<- w d,ih (a2::d) (lor i a2.s1)]
 unfold v9 A0;dsimp only
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a l=>change Bool.rec (motive:=fun _=>ac) _ _ (beq a.tt ls)=_;have hF:=q a [] l [] 0;dsimp only[iF] at hF;rw[s (a::l) [] 0,r l [a] a.s1,hF,<- z0 a];rfl
 . exact t ws [] 0
lemma B6 (j e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (i f:ℕ) (k l:W J) (g:d4) (tt:ℕ) :
  E8 j e d pz h ws a b i f k l g tt =
  o5 j e d pz false h ws a false b false i f k l g tt:=by
 unfold E8 o5;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
 cases beq (lor (lor i f) (xor (land a.lo b.lo) (land a.hi b.hi))) j<;>simp[g3]
lemma B7 (i k e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (j f:ℕ) (l m:W J) (g:d4) (tt:ℕ) :
  F1 i k e d pz h ws a b j f l m g tt =
  o6 i k e d pz false h ws a false b false j f l m g tt:=by
 unfold F1 o6;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
 cases beq (lor (lor j f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) k<;>simp[g3]
lemma F3 (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:d4) (tt:ℕ) :
  An l e d pz h ws a ka b kb j f i k g tt =
  o5 l e d pz false h ws a ka b kb j f i k g tt:=by
 unfold An
 cases ka<;>cases kb
 . exact B6 ..
 . simp[Q6,o5,g3]
 . simp[Q6,o5,g3]
 . rfl
lemma F5 (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:d4) (tt:ℕ) :
  At i m e d pz h ws a ka b kb k f j l g tt =
  o6 i m e d pz false h ws a ka b kb k f j l g tt:=by
 unfold At
 cases ka<;>cases kb
 . exact B7 ..
 . simp[Q7,o6,g3]
 . simp[Q7,o6,g3]
 . rfl
lemma Er (g h e d ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (l1:d4) :
  Z1 g h e d ls pz f ws l1 =
  v9 ls (fun a _ b _=>E8 h e d pz f ws a b)
         (fun a _ b _=>F1 g h e d pz f ws a b) l1:=by
 unfold Z1 v9;rfl
lemma X4 {m e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W J->ac} {ws:W J}
  {a:J} {ka:ac} {b:J} {kb:ac} {k f:ℕ} {j l:W J} {g:d4} {tt:ℕ} :
  o5 m e d pz w0 i ws a false b false k f j l g tt=true ->
  o5 m e d pz w0 i ws a ka b kb k f j l g tt=true:=by
 unfold o5;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g3]<;>tauto
lemma X5 {j n e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W J->ac} {ws:W J}
  {a:J} {ka:ac} {b:J} {kb:ac} {l f:ℕ} {k m:W J} {g:d4} {tt:ℕ} :
  o6 j n e d pz w0 i ws a false b false l f k m g tt=true ->
  o6 j n e d pz w0 i ws a ka b kb l f k m g tt=true:=by
 unfold o6;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g3]<;>tauto
abbrev d8 (guard:ℕ) (isOr:ac) (a b:J):J :=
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
abbrev z7 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->W J->ac) (ws:W J) (isOr:ac) (a b:J) (pre mid post:W J):ac :=
 g9 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  Bool.rec false
   (g9 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    g9 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    g9 (xor zlo zhi) fun zs1 =>
    g9 (lor (lor (lor (c0 pre) (c0 mid)) (c0 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->W J->ac):ac :=
      Bool.rec false (g9 (land zlo zs1) fun zs0=>g9 (xor zs1 zs0) fun za0=>Bool.rec (j0 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>i6 mid (l7 (f4 post)) fun m=>i6 pre m fun r=>k nw r) (j1 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>i6 mid (l7 (f4 post)) fun m=>i6 pre m fun r=>k nw r) isOr) (Bool.rec (n1 tt ws) (n2 cell tt ws) isOr)
     Bool.rec (Bool.rec (Bool.rec (g9 (sub (sub pz0 a.c) b.c) fun pzab=>Bool.rec false (mkC fun nw r=>Bool.rec (next tt pzab (nw::a::b::r)) (Bool.rec false (next tt pzab (nw::a::b::r)) (l5 m60 (nw::a::b::r))) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) true (Bool.rec false (g9 (sub pz0 b.c) fun pzb=>Bool.rec false (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) true (Bool.rec false (g9 (sub pz0 a.c) fun pza=>Bool.rec false (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) true (Bool.rec false (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma aP (m j d e sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (zk:succ sz=e) :
  G5 m j d (shiftRight d 5) (b4 ws) ls pz l ws (f5 (fun _=>false) ws)=true ->
   (i5 m j d true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
 have zb:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have za:ble sz e=true:=ble_eq.mpr (by omega);have z2:ble (succ sz) e=true:=ble_eq.mpr (by omega);have ze:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zd:beq (succ sz) e=true:=beq_eq.mpr zk;have zc:beq (succ (succ sz)) e=false:=by cases h:beq (succ (succ sz)) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:∀ (ck':J->ac) (q:ac) a b g i f,
   ws=g.reverse++a::(i.reverse++b::f) ->
   i1 ls a.tt b.tt (if q then lor a.tt b.tt else land a.tt b.tt)=true ->
   (if q then o6 m j d (shiftRight d 5) pz (beq (b4 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (c0 g) (c0 i)) (c0 f) g i (f5 ck' f) (lor a.tt b.tt)
    else o5 j d (shiftRight d 5) pz (beq (b4 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (c0 g) (c0 i)) (c0 f) g i (f5 ck' f) (land a.tt b.tt))=true ->
   (k4 m j d true e sz ls pz ws a b a.s1 b.s1 (lor (c0 g) (c0 i)) (e4 g i f) f q).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro ck' q a b g i f t o h
  cases q<;>(
   simp only[o5,o6,ae,↓reduceIte] at o h;obtain ⟨zl,h⟩:=f9 h;rw[e8,e8,e8,af,af,af] at h;unfold k4
   simp only[ae,↓reduceIte,o,zl,ai,zb,za,z2,ze,zd,zc,
    aj,ak,an,ao,ap,
    j7]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f9 h1
     first | unfold K5 at h1 | unfold K8 at h1
     obtain ⟨hf,h1⟩:=f9 h1;simp only[j7] at hb
     (first | unfold j0 at h1 | unfold j1 at h1)
     simp only[k6,m4] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m0,m1,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=f9 h2;obtain ⟨hb,h2⟩:=f9 h2;simp only[j7] at hb
     first | unfold C0 at h2 | unfold C1 at h2
     obtain ⟨zh,h2⟩:=f9 h2;obtain ⟨u,h2⟩:=f9 h2;simp only[j7] at u;obtain ⟨r,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2
     (first | unfold j0 at h2 | unfold j1 at h2);simp only[k6,m4] at h2
     simp only[hf,ai,ae,↓reduceIte,aq,m0,m1,af]
     first
     | (have hd:=y9 j (d8 d false a b) a g i (f5 ck' f);simp only[d8,ae,↓reduceIte,m4] at hd;rw[hd] at r)
     | (have hd:=y9 j (d8 d true a b) a g i (f5 ck' f);simp only[d8,↓reduceIte,m4] at hd;rw[hd] at r)
     left;left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zh,hb⟩,u⟩,ag.mpr ⟨r,h2⟩⟩
   . obtain ⟨_,h3⟩:=f9 h3;obtain ⟨hb,h3⟩:=f9 h3;simp only[j7] at hb
     first | unfold C0 at h3 | unfold C1 at h3
     obtain ⟨zg,h3⟩:=f9 h3;obtain ⟨u,h3⟩:=f9 h3;simp only[j7] at u;obtain ⟨r,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3
     (first | unfold j0 at h3 | unfold j1 at h3);simp only[k6,m4] at h3
     simp only[hf,ai,ae,↓reduceIte,aq,m0,m1,af]
     first
     | (have hd:=y9 j (d8 d false a b) b g i (f5 ck' f);simp only[d8,ae,↓reduceIte,m4] at hd;rw[hd] at r)
     | (have hd:=y9 j (d8 d true a b) b g i (f5 ck' f);simp only[d8,↓reduceIte,m4] at hd;rw[hd] at r)
     left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zg,hb⟩,u⟩,ag.mpr ⟨r,h3⟩⟩
   . obtain ⟨zf,h4⟩:=f9 h4;have z1:b4 ws=j:=beq_eq.mp zf
     first | unfold Z6 at h4 | unfold Z9 at h4
     obtain ⟨z0,h4⟩:=f9 h4;obtain ⟨y,h4⟩:=f9 h4;obtain ⟨hf,h4⟩:=f9 h4
     conv at y=>arg 1;arg 1;rw[<- z1]
     (first | unfold j0 at h4 | unfold j1 at h4);simp only[k6,m4] at h4
     simp only[hf,ai,ae,↓reduceIte,aq,m0,m1,af]
     first
     | (have hc:=(P7 (d8 d false a b) a b g i f).symm;simp only[d8,ae,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     | (have hc:=(P7 (d8 d true a b) a b g i f).symm;simp only[d8,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     right;exact ag.mpr ⟨z0,ag.mpr ⟨y,h4⟩⟩)
 let ck (w:J):=beq (land (sub pz w.c) d) d
 have x:∀ (ck':J->ac) (fA fO:J->ac->J->ac->ℕ->ℕ->W J->W J->d4->ℕ->ac),
   (∀ a b p k g i f tt,fA a (ck' a) b (ck' b) p k g i f tt=true->o5 j d (shiftRight d 5) pz (beq (b4 ws) j) l ws a (ck a) b (ck b) p k g i f tt=true) ->
   (∀ a b p k g i f tt,fO a (ck' a) b (ck' b) p k g i f tt=true->o6 m j d (shiftRight d 5) pz (beq (b4 ws) j) l ws a (ck a) b (ck b) p k g i f tt=true) ->
   v9 ls fA fO (f5 ck' ws)=true ->
    (i5 m j d true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro ck' fA fO zn zm z
  rw[Q5 ck' ls fA fO
   (fun a b p k _ _ g i f tt=>fA a (ck' a) b (ck' b) p k g i (f5 ck' (l7 f)) tt)
   (fun a b p k _ _ g i f tt=>fO a (ck' a) b (ck' b) p k g i (f5 ck' (l7 f)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j3])
   (fun _ _ _ _ _ _ _=>by simp only[j3]) ws] at z
  exact R2 m j d e sz ls pz l ws _ _
   (fun a b g i f t o h=>v ck' false a b g i f t o (by simpa only[j3,ae,↓reduceIte] using zn a b _ _ g i _ _ h))
   (fun a b g i f t o h=>v ck' true a b g i f t o (by simpa only[j3,↓reduceIte] using zm a b _ _ g i _ _ h)) z
 unfold G5
 cases n:beq (b4 ws) j
 . rw[u9];dsimp only;rw[Fi]
   cases ws.filter (fun w=>!m5 (xor j (0|||(0&&&f6 ws)|||d9 ws)) w) with
   | nil =>
    rw[S1];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n,F3];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n,F5];exact id)
   | cons u1 zj =>
    cases zj with
    | nil =>
     exact x (fun _=>false) _ _
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[F3] at h;exact h) | (rw[B6] at h;exact X4 h))
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[F5] at h;exact h) | (rw[B7] at h;exact X5 h))
    | cons u2 zi =>
     cases zi with
     | nil =>
      exact x (fun _=>false) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[F3] at h;exact h) | (rw[B6] at h;exact X4 h))
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[F5] at h;exact h) | (rw[B7] at h;exact X5 h))
     | cons u3 tl3 =>
      rw[Er];exact x (fun _=>false) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[B6] at h;exact X4 h) (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[B7] at h;exact X5 h)
 . rw[S1];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n];exact id)
lemma aO (l j e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) :
  L6 l j e (shiftRight e 5) (b4 ws) ls pz k ws (f5 (fun _=>false) ws)=true ->
   (i5 l j e true d d ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have u:ble (sub d 1) d=true:=ble_eq.mpr (by change d - 1<=d;omega);have t:ble d d=true:=ble_eq.mpr (le_refl _);have r:ble (succ d) d=false:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have w:beq d d=true:=beq_eq.mpr rfl;have v:beq (succ d) d=false:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 unfold L6
 cases beq (b4 ws) j
 . intro x
   rw[Q5 (fun _=>false) ls _ _
    (fun a b y p _ _ g i f tt=>J3 j e (shiftRight e 5) pz k ws a b y p g i (f5 (fun _=>false) (l7 f)) tt)
    (fun a b y p _ _ g i f tt=>J5 l j e (shiftRight e 5) pz k ws a b y p g i (f5 (fun _=>false) (l7 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j3])
    (fun _ _ _ _ _ _ _=>by simp only[j3]) ws] at x
   refine R2 l j e d d ls pz k ws _ _ ?_ ?_ x
   all_goals (
    intro a b g i f _ q h;dsimp only[J3,J5] at h;simp only[j3] at h;obtain ⟨hb,h⟩:=f9 h;obtain ⟨z,h⟩:=f9 h;obtain ⟨m,h⟩:=f9 h;obtain ⟨n,h⟩:=f9 h;obtain ⟨hf,h⟩:=f9 h;simp only[j7] at hb m;rw[e8] at m
    (first | unfold j0 at h | unfold j1 at h);simp only[k6,m4] at h
    unfold k4
    simp only[ae,↓reduceIte,q,z,hf,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j7,aq,bc,m0,m1,af,bq]
    first
    | (have hd:=P2 j (d8 e false a b) g i (f5 (fun _=>false) f);simp only[d8,ae,↓reduceIte,m4] at hd;rw[hd] at n)
    | (have hd:=P2 j (d8 e true a b) g i (f5 (fun _=>false) f);simp only[d8,↓reduceIte,m4] at hd;rw[hd] at n)
    left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h⟩⟩)
 . rw[S6];unfold Ag;refine R2 l j e d d ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b g i f _ q h;dsimp only at h;obtain ⟨z,h⟩:=f9 h;rw[e8,af] at h;unfold k4
    simp only[ae,↓reduceIte,q,z,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j7]
    rcases h with h1 | z2
    . obtain ⟨hb,h1⟩:=f9 h1;simp only[j7] at hb;obtain ⟨m,h1⟩:=f9 h1;simp only[j7] at m;obtain ⟨n,h1⟩:=f9 h1;obtain ⟨hf,h1⟩:=f9 h1
      (first | unfold j0 at h1 | unfold j1 at h1);simp only[k6,j3] at h1
      simp only[hf,ai,ae,↓reduceIte,aq,bc,m0,m1,af,bq]
      first
      | (have hd:=Q1 j (d8 e false a b) g i (f4 f);simp only[d8,ae,↓reduceIte,j3] at hd;rw[hd] at n)
      | (have hd:=Q1 j (d8 e true a b) g i (f4 f);simp only[d8,↓reduceIte,j3] at hd;rw[hd] at n)
      rw[e8] at m;left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h1⟩⟩
    . rw[e8,af] at z2;rcases z2 with h2 | h3
      . obtain ⟨o,h2⟩:=f9 h2;obtain ⟨z1,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2
        (first | unfold j0 at h2 | unfold j1 at h2);simp only[k6,j3] at h2
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m0,m1,af,bq]
        first
        | (have hc:=(z3 (d8 e false a b) a g i f).symm;simp only[d8,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(z3 (d8 e true a b) a g i f).symm;simp only[d8,↓reduceIte] at hc;rw[hc] at o)
        left;right;exact ag.mpr ⟨z1,ag.mpr ⟨o,h2⟩⟩
      . obtain ⟨o,h3⟩:=f9 h3;obtain ⟨z0,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3
        (first | unfold j0 at h3 | unfold j1 at h3);simp only[k6,j3] at h3
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m0,m1,af,bq]
        first
        | (have hc:=(z3 (d8 e false a b) b g i f).symm;simp only[d8,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(z3 (d8 e true a b) b g i f).symm;simp only[d8,↓reduceIte] at hc;rw[hc] at o)
        right;exact ag.mpr ⟨z0,ag.mpr ⟨o,h3⟩⟩)
lemma aQ (m n f d sz ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J)
  (hsz:succ sz < d) :
  L8 m n f (shiftRight f 5) ls pz (beq (succ (succ sz)) d) k ws (f4 ws)=true ->
   (i5 m n f true d sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have u:ble (sub sz 1) d=true:=ble_eq.mpr (by change sz - 1<=d;omega);have t:ble sz d=true:=ble_eq.mpr (by omega);have r:ble (succ sz) d=true:=ble_eq.mpr (by omega);have w:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:beq (succ sz) d=false:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have o:∀ (l:ac) a b i j e,
   ws=i.reverse++a::(j.reverse++b::e) ->
   i1 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=true ->
   z7 m n f d sz pz k ws l a b i j e=true ->
   (k4 m n f true d sz ls pz ws a b a.s1 b.s1 (lor (c0 i) (c0 j)) (e4 i j e) e l).any (fun s=>k s.ls s.pz s.ws)=true:=by
  intro l a b i j e _ g h
  cases l<;>(
   simp only[z7,ae,↓reduceIte] at g h;rw[f3] at h;obtain ⟨z,h⟩:=f9 h;rw[f3,f3,f3,f3,e8,e8,e8,af,af,af] at h;unfold k4
   simp only[ae,↓reduceIte,g,z,ai,u,t,r,w,v,
    aj,ak,an,ao,ap,
    j7]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f9 h1;obtain ⟨hf,h1⟩:=f9 h1;simp only[j7] at hb;rw[f3,f3] at h1;(first | unfold j0 at h1 | unfold j1 at h1);simp only[k6,j3] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m0,m1,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f9 h2;simp only[j7] at hb;rw[f3] at h2;obtain ⟨y,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2;rw[f3,f3] at h2;(first | unfold j0 at h2 | unfold j1 at h2);simp only[k6,j3] at h2;simp only[hf,ai,ae,↓reduceIte,aq,m0,m1,af];left;left;right;exact ag.mpr ⟨ag.mpr ⟨y,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f9 h3;simp only[j7] at hb;rw[f3] at h3;obtain ⟨x,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3;rw[f3,f3] at h3;(first | unfold j0 at h3 | unfold j1 at h3);simp only[k6,j3] at h3;simp only[hf,ai,ae,↓reduceIte,aq,m0,m1,af];left;right;exact ag.mpr ⟨ag.mpr ⟨x,hb⟩,h3⟩
   . rw[f3] at h4;obtain ⟨q,h4⟩:=f9 h4;obtain ⟨hf,h4⟩:=f9 h4;rw[f3,f3] at h4;(first | unfold j0 at h4 | unfold j1 at h4);simp only[k6,j3] at h4;simp only[hf,ai,ae,↓reduceIte,aq,m0,m1,af];right;rw[ah];refine ⟨q,?_⟩
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h4 ⊢;exact h4
     . simp only[hc,↓reduceIte] at h4 ⊢;obtain ⟨z0,h4⟩:=f9 h4;exact ag.mpr ⟨z0,h4⟩)
 unfold L8
 exact R2 m n f d sz ls pz k ws _ _
  (fun a b i j e p g h=>o false a b i j e p g (by simpa only[z7,f3,ae,↓reduceIte] using h))
  (fun a b i j e p g h=>o true a b i j e p g (by simpa only[z7,f3,↓reduceIte] using h))
lemma aA (f i m g e k2:ℕ) (p:ac×h7) :
  j8 f i m g e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (v3 i p.2.ws||(p0 f g e (succ (succ k2)) p).any
    (fun q=>j8 f i m g e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases s:p.1
 . unfold j8 p0;simp only[s,ae,↓reduceIte,aj,an,Q4];unfold S2;simp only[e8,S5,m3,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f9 d;obtain ⟨o,d⟩:=f9 d;simp only[o,↓reduceIte,List.any_map,bs]
     cases n:beq (g7 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[n] at d
       have w:g7 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=ble_eq.mp r
        have hne:g7 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
         rw[beq_eq.mpr he] at n;cases n
        omega
       rw[Fb f g e (succ (succ (succ k2))) (g7 p.2.ws) p.2.ls p.2.pz _ p.2.ws w] at d;exact d
     . rw[n] at d;rw[beq_eq.mp n];rw[Q8 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
 . unfold j8 p0;simp only[s,↓reduceIte,ai,ao,Q4];unfold S7;simp only[e8,S5,S6,Fh,m3,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f9 d;have hle_all:g7 p.2.ws<=succ (succ (succ (succ k2))):=ble_eq.mp r
     cases j:beq (g7 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[j] at d;simp only[↓reduceIte,ae,aq,List.any_map,bs,af]
       have hneT:g7 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
        rw[beq_eq.mpr he] at j;cases j
       cases l:beq (g7 p.2.ws) (succ (succ (succ k2)))
       . rw[l] at d
         have hne0:g7 p.2.ws≠succ (succ (succ k2)):=fun he=>by
          rw[beq_eq.mpr he] at l;cases l
         cases k:beq (succ (g7 p.2.ws)) (succ (succ (succ k2)))
         . rw[k] at d;rw[af] at d
           have hne1:succ (g7 p.2.ws)≠succ (succ (succ k2)):=fun he=>by
            rw[beq_eq.mpr he] at k;cases k
           have v:succ (g7 p.2.ws) < succ (succ (succ k2)):=by omega
           rcases d with hb | hu
           . left;exact aQ f g e (succ (succ (succ k2))) (g7 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact Z4 f g e (c8 false p.2.ws) (succ (succ (succ k2))) (g7 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw[k] at d;rw[af] at d;have t:succ (g7 p.2.ws)=succ (succ (succ k2)):=beq_eq.mp k;rcases d with hb | hu
           . left;exact aP f g e (succ (succ (succ k2))) (g7 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa[m3] using hb)
           . right;exact Z4 f g e (c8 false p.2.ws) (succ (succ (succ k2))) (g7 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw[l] at d;rw[af] at d;have u:g7 p.2.ws=succ (succ (succ k2)):=beq_eq.mp l;rcases d with hb | hu
         . left;rw[u];exact aO f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws (by simpa[m3] using hb)
         . right
           have y:false=ble (succ (g7 p.2.ws)) (succ (succ (succ k2))):=by
            cases x:ble (succ (g7 p.2.ws)) (succ (succ (succ k2))) with
            | false=>rfl
            | true=>have:=ble_eq.mp x;omega
           exact Z4 f g e (c8 false p.2.ws) (succ (succ (succ k2))) (g7 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) y p.2.ws [] hu
     . rw[j] at d;obtain ⟨o,d⟩:=f9 d;simp only[o,↓reduceIte,List.any_map,bs];rw[beq_eq.mp j];rw[Q8 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
lemma X6 (f d g i e k2:ℕ) (ps:W (ac×h7))
  (k:ps.all (fun p=>!v3 d p.2.ws)=true)
  (j:(ps.flatMap (p0 f i e (succ (succ k2)))).all
   (fun q=>!j8 f d g i e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!j8 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw[bt] at k j ⊢;intro p hp;have hg:v3 d p.2.ws=false:=by simpa using k p hp
 rw[cj]
 cases h:j8 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=aA f d g i e k2 p h;rw[hg,ao,bz] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (p0 f i e (succ (succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp[m] at this
lemma P9 (g d f h e k2:ℕ) (rs:W h7)
  (j:rs.all (fun s=>!v3 d s.ws)=true)
  (i:(rs.flatMap (fun s=>p0 g h e (succ (succ k2)) (true,s))).all
   (fun q=>!j8 g d f h e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!j8 g d f h e (succ (succ (succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=X6 g d f h e k2 (rs.map (fun s=>(true,s)))
  (by simpa[List.all_map,Function.comp] using j)
  (by simpa[List.flatMap_map,Function.comp] using i)
 simpa[List.all_map,Function.comp] using h1
def f7 (ws:W J):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def q7 (f d e k:ℕ) (l:W J):ac:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (f7 l)) d) d&&beq (c8 (!beq l.length (k+1)) l) f&&(if beq l.length k then l5 f l else true)
end FastEval
section Soundness
def L1 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,c7 x l<=1/\(c7 x l=1->P l)
structure d6 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=r0 pairs w.tt
 hhi:w.hi=q9 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:L1 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:L1 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=n4 lanes.length^^^w.c
lemma n0 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (hw:d6 M e d w) :
  L1 w.c d.length (fun l=>g1 (d.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ t0 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw[hw.hc,o9];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨g,f⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=Ah i g;refine ⟨h1,fun he=>(u7 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact inl (h ha)
 . exact inr (f hb)
lemma m9 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d6 M d e w) (r:ℕ) :
  w.s0.testBit r=if h:r < d.length then (w.tt.testBit d[r].1&&!w.tt.testBit d[r].2) else false:=by
 rw[hw.hs0,hw.hs1,hw.hlo,hw.hhi,ar,ay,t4,t1];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma m6 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d6 M d e w) (r:ℕ) :
  w.s1.testBit r=if h:r < d.length then (w.tt.testBit d[r].1 != w.tt.testBit d[r].2) else false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,t4,t1];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma v6 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d6 M d e w) (r:ℕ) :
  w.a0.testBit r=if h:r < d.length then (!w.tt.testBit d[r].1&&w.tt.testBit d[r].2) else false:=by
 rw[hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,ay,ar,ay,t4,t1];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma Zc {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d6 M d e w):w.s0|||w.a0=w.s1:=by
 rw[hw.ha0,hw.hs0];apply aw;intro r;simp only[au,ay,ar]
 cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma bE {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d6 M e d a) (hb:d6 M e d b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  d6 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n4 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[r3,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,bA]
 . rw[ha.hhi,hb.hhi,aY]
 . refine ⟨t0 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw[o9];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Ah u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r3];rcases h2 he with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨u5 ha.hb.1,fun l hl=>?_⟩;rw[u8];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=S4 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r3,uP (h2 he).1,vP (h2 he).2,cm]
lemma bN {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d6 M e d a) (hb:d6 M e d b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  d6 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n4 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[t5,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,bK]
 . rw[ha.hhi,hb.hhi,bG]
 . refine ⟨u5 ha.ha.1,fun l hl=>?_⟩;rw[u8];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=S4 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t5,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨t0 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw[o9];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Ah u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t5];rcases h2 he with h | h
   . rw[uP h,bl,z4 (by rw[bn,cm])]
   . rw[vP h,z4 (by rw[bn,cm])]
lemma bF {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a:J}
  (j:∀ pq ∈ d,M.testBit pq.1=true/\M.testBit pq.2=true)
  (f:∀ p ∈ e,p.1&&&M=p.1)
  (ha:d6 M d e a) :
  let k:=2^d.length - 1
  let lo:=k^^^a.lo
  let hi:=k^^^a.hi
  d6 M d e ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply aw;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only[ar,ay] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[ha.hlo,bB (fun pq h=>(j pq h).1)]
 . rw[ha.hhi,aZ (fun pq h=>(j pq h).2)]
 . rw[ha.hs1];apply aw;intro r;simp only[ay]
   cases (2^d.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply aw;intro r;simp only[ar,ay,ax,t4,t1]
   by_cases hr:r < d.length
   . simp only[hr,↓reduceDIte,decide_true]
     cases a.tt.testBit d[r].1<;>cases a.tt.testBit d[r].2<;>rfl
   . simp[hr]
 . rw[ha.ha0];apply aw;intro r;simp only[ay]
   cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[J8 (f _ g),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[J8 (f _ g),hP he,Nat.xor_zero]
 . rw[ha.hc,bl]
 . exact ha.hnc
lemma Zn {M:ℕ} {o:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a b:J} {pz:ℕ}
  (z0:∀ p ∈ e,p.1≠0)
  (ha:d6 M o e a) (hb:d6 M o e b)
  (m:pz < 64^e.length)
  (g:∀ l < e.length,32<=c7 pz l)
  (v:∀ l < e.length,c7 pz l<=62)
  (r:ac) :
  (if r then sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if r then a.a&&&b.a else a.a|||b.a)|||(if r then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:J),d6 M o e w->∀ l < e.length,¬(c7 w.a l=1/\c7 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z1:e.getD l (0,0) ∈ e:=by
   rw[cw,cx hl];exact cc hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z0 _ z1 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^e.length:=ha.hnc ▸ Fg (Y7 _) (n0 ha).1;have hnc_lt_b:b.nc < 64^e.length:=hb.hnc ▸ Fg (Y7 _) (n0 hb).1;have x:a.c < 64^e.length:=(n0 ha).1;have hbc_lt:b.c < 64^e.length:=(n0 hb).1
 have j:=X7 e.length pz (a.c&&&b.c) m (u5 x) (fun l hl=>by
  rw[u8];have:=v l hl;have:=((n0 ha).2 l hl).1;have:=((n0 hb).2 l hl).1;have:=(S4 (by omega:c7 a.c l<=1) (by omega:c7 b.c l<=1)).1;omega)
 cases r<;>simp only[↓reduceIte,ae,h9,i7]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have q:d < 64^e.length:=t0 (u5 ha.ha.1) (u5 hb.ha.1);have k:zc < 64^e.length:=t0 (t0 ha.ha.1 hb.ha.1) (u5 ha.hb.1)
   have f:∀ l < e.length,c7 d l<=1/\c7 d l+c7 (a.c&&&b.c) l=c7 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=Ze h1 h2 h3 h4 h5 h6
    have t:c7 a.nc l=1^^^(c7 a.a l|||c7 a.b l):=by
     rw[ha.hnc,ha.hc,K4,J0 _ _ hl,o9]
    have s:c7 b.nc l=1^^^(c7 b.a l|||c7 b.b l):=by
     rw[hb.hnc,hb.hc,K4,J0 _ _ hl,o9]
    have z:c7 a.c l=c7 a.a l|||c7 a.b l:=by rw[ha.hc,o9]
    have y:c7 b.c l=c7 b.a l|||c7 b.b l:=by rw[hb.hc,o9]
    simpa[d,zc,o9,u8,t,s,z,y] using u
   have i:=l8 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=l8 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Et e.length _ _ i.1 h.1 (fun l hl=>by
    change c7 (pz - d) l=c7 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have q:d < 64^e.length:=t0 (u5 ha.hb.1) (u5 hb.hb.1);have k:zc < 64^e.length:=t0 (u5 ha.ha.1) (t0 ha.hb.1 hb.hb.1)
   have f:∀ l < e.length,c7 d l<=1/\c7 d l+c7 (a.c&&&b.c) l=c7 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=Zl h1 h2 h3 h4 h5 h6
    have t:c7 a.nc l=1^^^(c7 a.a l|||c7 a.b l):=by
     rw[ha.hnc,ha.hc,K4,J0 _ _ hl,o9]
    have s:c7 b.nc l=1^^^(c7 b.a l|||c7 b.b l):=by
     rw[hb.hnc,hb.hc,K4,J0 _ _ hl,o9]
    have z:c7 a.c l=c7 a.a l|||c7 a.b l:=by rw[ha.hc,o9]
    have y:c7 b.c l=c7 b.a l|||c7 b.b l:=by rw[hb.hc,o9]
    simpa[d,zc,o9,u8,t,s,z,y] using u
   have i:=l8 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=l8 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Et e.length _ _ i.1 h.1 (fun l hl=>by
    change c7 (pz - d) l=c7 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
lemma Xh {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d6 M e d a) (hb:d6 M e d b) (f:ac) :
  ∀ l < d.length,
   let za:=if f then a.a&&&b.a else a.a|||b.a
   let zb:=if f then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   c7 (a.c&&&b.c) l<=c7 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw[ha.hc,hb.hc]
 cases f<;>simp only[↓reduceIte,ae,u8,o9]
 . exact Xw h1 h2 h3 h4
 . exact Yi h1 h2 h3 h4
lemma aU (M p q a b z:ℕ) (hz:z ∈ e7 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[e7,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma bD (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ g2 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only[g2,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only[ay,hp,hq]
 cases a.testBit p<;>cases a.testBit q<;>simp
lemma F8 (M p q a b z:ℕ) (hz:z ∈ e7 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only[e7,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma aI (M p q a b z:ℕ) (hz:z ∈ e7 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only[e7,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma E7 {M f:ℕ} {e:W (ℕ×ℕ)} {i:W (ℕ×ℕ)}
  (hp:∀ pq ∈ e,M.testBit pq.1=true/\f.testBit pq.1=true /\
            M.testBit pq.2=true/\f.testBit pq.2=false)
  {nu:ℕ} {zs:W ℕ} {ws:W J} (k:∀ w ∈ ws,d6 M e i w)
  (h:i9 (e7 M) (g2 M) f nu zs (ws.map J.tt).toFinset) :
  c8 true ws=2^e.length - 1:=by
 apply aw;intro r;rw[l9,ax]
 by_cases hr:r < e.length
 . simp only[hr,decide_true,bz];have g:=hp _ (cc hr);have l:f.testBit e[r].1≠f.testBit e[r].2:=by simp[g.2.1,g.2.2.2]
   obtain ⟨t,ht,hd⟩:=Wy (fun w=>w.testBit e[r].1≠w.testBit e[r].2)
    l (aU M e[r].1 e[r].2) (bD M e[r].1 e[r].2 g.1 g.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw[m6 (k w hw)];simp[hr,hd]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e6 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,j⟩:=bz.mp h1;change w.s1.testBit r=true at j;rw[m6 (k w hw)] at j;simp[hr] at j
lemma Y1 {M e:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {zs:W ℕ} {ws:W J} (i:∀ w ∈ ws,d6 M d f w)
  (h:i9 (e7 M) (g2 M) e 0 zs (ws.map J.tt).toFinset) :
  c8 false ws=2^d.length - 1:=by
 apply aw;intro r;rw[l9,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have j:=hp _ (cc hr);have k:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨j.2.1,j.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Wz (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    k (F8 M d[r].1 d[r].2) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[m9 (i w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e6 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,g⟩:=bz.mp h1;change w.s0.testBit r=true at g;rw[m9 (i w hw)] at g;simp[hr] at g
lemma B8 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (n:(ws.map J.tt).Nodup)
  (l:∀ w ∈ ws,d6 M d g w)
  (h:i9 (e7 M) (g2 M) e nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  c8 false ws=2^d.length - 1:=by
 have f:=o3 h;rw[bR n,cb,hc] at f;have j:zs.length=k:=by omega
 apply aw;intro r;rw[l9,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have m:=hp _ (cc hr);have o:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨m.2.1,m.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Y0 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    o (F8 M d[r].1 d[r].2) h (by rw[bR n,cb,hc,j])
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[m9 (l w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e6 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=bz.mp h1;change w.s0.testBit r=true at i;rw[m9 (l w hw)] at i;simp[hr] at i
lemma X1 {M j:ℕ} {d:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false) :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ),i9 (e7 M) (g2 M) j nu zs s->s.card=zs.length ->
  ∃ R S:ad ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S /\
   ∀ r (hr:r < d.length),
    (∃ w ∈ R,w.testBit d[r].1=true/\w.testBit d[r].2=false) \/
    (∃ w ∈ S,w.testBit d[r].1=false/\w.testBit d[r].2=true):=by
 intro zs;induction zs with
 | nil=>intro nu s h hc;change s={j} at h;simp[h] at hc
 | cons z zs ih =>
  intro nu s zj hc
  rcases zj with ⟨s',⟨⟨A,e,⟨a,b,zl,rfl,hz⟩,y,hs,rfl⟩,t⟩ |
            ⟨_,⟨A,e,⟨a,rfl,hz⟩,y,hs,rfl⟩,t⟩⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=o3 t;rw[bv q] at l;have hs':s=insert a (insert b e):=by rw[hs];ext x;simp
    by_cases m:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw[hs'] at hc;simp only[bg] at hc;rcases m with ha' | hb'
       . rw[Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc;have:=ct b e;omega
       . rw[Finset.insert_eq_of_mem hb'] at hc;have:=ct a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw[bv q];omega
      refine ⟨s,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩;have o:=hp _ (cc hr)
      obtain ⟨w,hw,hd⟩:=Y0 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
       ⟨o.2.1,o.2.2.2⟩ (F8 M d[r].1 d[r].2) t k
      rcases bh.mp hw with rfl | hw'
      . rcases F8 M d[r].1 d[r].2 a b w hz hd with h1 | h2
        . exact inl ⟨a,hs' ▸ by simp,h1⟩
        . exact inl ⟨b,hs' ▸ by simp,h2⟩
      . exact inl ⟨w,hs' ▸ by simp[hw'],hd⟩
    . push Not at m;obtain ⟨i,p⟩:=m
      have zk:s.card=e.card+2:=by
       rw[hs',bv (by simp[zl,i]),bv p]
      have k:(insert z e).card=zs.length:=by
       rw[bv q];simp only[bg] at hc;omega
      obtain ⟨R',S',hR',hS',n,z0⟩:=ih nu (insert z e) t k
      have zh:R'.erase z ⊆ e:=fun u hu =>
       (bh.mp (hR' (cu.mp hu).2)).resolve_left (cu.mp hu).1
      have zg:S'.erase z ⊆ e:=fun u hu =>
       (bh.mp (hS' (cu.mp hu).2)).resolve_left (cu.mp hu).1
      by_cases zb:z ∈ R'
      . have za:z ∉ S':=cz.mp n zb;have f:S' ⊆ e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu))
        refine ⟨insert a (insert b (R'.erase z)),S',
         hs' ▸ ce a (ce b zh),
         f.trans (fun u hu=>hs' ▸ by simp[hu]),?_,fun r hr=>?_⟩
        . rw[cz];intro u hu zc;rcases bh.mp hu with rfl | zf
          . exact i (f zc)
          . rcases bh.mp zf with rfl | ze
            . exact p (f zc)
            . exact cz.mp n (cu.mp ze).2 zc
        . rcases z0 r hr with ⟨w,hw,z2⟩ | ⟨w,hw,z1⟩
          . by_cases v:w=z
            . subst v;rcases F8 M d[r].1 d[r].2 a b w hz z2 with h1 | h2
              . exact inl ⟨a,by simp,h1⟩
              . exact inl ⟨b,by simp,h2⟩
            . exact inl ⟨w,by simp[v,hw],z2⟩
          . exact inr ⟨w,hw,z1⟩
      . by_cases za:z ∈ S'
        . have g:R' ⊆ e:=fun u hu=>(bh.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu))
          refine ⟨R',insert a (insert b (S'.erase z)),
           g.trans (fun u hu=>hs' ▸ by simp[hu]),
           hs' ▸ ce a (ce b zg),?_,fun r hr=>?_⟩
          . rw[Finset.disjoint_right];intro u hu zd;rcases bh.mp hu with rfl | zf
            . exact i (g zd)
            . rcases bh.mp zf with rfl | ze
              . exact p (g zd)
              . exact Finset.disjoint_right.mp n (cu.mp ze).2 zd
          . rcases z0 r hr with ⟨w,hw,z2⟩ | ⟨w,hw,z1⟩
            . exact inl ⟨w,hw,z2⟩
            . by_cases v:w=z
              . subst v;rcases aI M d[r].1 d[r].2 a b w hz z1 with h1 | h2
                . exact inr ⟨a,by simp,h1⟩
                . exact inr ⟨b,by simp,h2⟩
              . exact inr ⟨w,by simp[v,hw],z1⟩
        . have g:R' ⊆ e:=fun u hu=>(bh.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',g.trans (fun u hu=>hs' ▸ by simp[hu]),f.trans (fun u hu=>hs' ▸ by simp[hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=o3 t;rw[bv q] at l;have hs':s=insert a e:=by rw[hs];ext x;simp
    have i:a ∉ e:=by
     intro hm;rw[hs',Finset.insert_eq_of_mem hm] at hc;simp only[bg] at hc;omega
    have zk:s.card=e.card+1:=by rw[hs',bv i]
    have k:(insert z e).card=zs.length+1:=by
     rw[bv q];simp only[bg] at hc;omega
    have zi:z=M^^^a:=bj.mp (bi.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp[hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have o:=hp _ (cc hr)
    obtain ⟨w,hw,hd⟩:=Y0 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
     ⟨o.2.1,o.2.2.2⟩ (F8 M d[r].1 d[r].2) t k
    rcases bh.mp hw with rfl | hw'
    . right;refine ⟨a,dd _,?_⟩;rw[zi,ay,ay,o.1,o.2.2.1] at hd
      cases ha1:a.testBit d[r].1<;>cases ha2:a.testBit d[r].2<;>simp_all
    . exact inl ⟨w,hw',hd⟩
lemma El {M:ℕ} {e:W (ℕ×ℕ)} {z1:W (ℕ×ℕ)}
  (ws:W J) (h:∀ w ∈ ws,d6 M e z1 w)
  (R S:ad ℕ)
  (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < e.length),
   (∃ u ∈ R,u.testBit e[r].1=true/\u.testBit e[r].2=false) \/
   (∃ u ∈ S,u.testBit e[r].1=false/\u.testBit e[r].2=true)) :
  l5 (2^e.length - 1) ws=true:=by
 rw[K2,ah]
 set z0:=2^e.length - 1
 set d:=z0^^^d9 ws
 have y:∀ w ∈ ws,land d w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z2:∃ r,(d&&&w.s0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.s0).testBit r=false:=by cases hb:(d&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[h9,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have l:=f.2;rw[m9 (h w hw)] at l;split_ifs at l with hr;rw[ah,cj] at l;have j:w.s1.testBit r=true:=by rw[m6 (h w hw)];simp[hr,l.1,l.2]
  have k:(d9 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(d9 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m6 (h w' hw')];simp[hr,g,i]
    have p:=J1 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m6 (h w' hw')];simp[hr,g,i]
    have p:=J1 ws r k w hw w' hw' j hw'_s1;rw[<- p,l.1] at g;cases g
 have x:∀ w ∈ ws,land d w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z2:∃ r,(d&&&w.a0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.a0).testBit r=false:=by cases hb:(d&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[h9,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have m:=f.2;rw[v6 (h w hw)] at m;split_ifs at m with hr;rw[ah,cj] at m;have j:w.s1.testBit r=true:=by rw[m6 (h w hw)];simp[hr,m.1,m.2]
  have k:(d9 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(d9 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m6 (h w' hw')];simp[hr,g,i]
    have p:=J1 ws r k w hw w' hw' j hw'_s1;rw[<- p,m.1] at g;cases g
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m6 (h w' hw')];simp[hr,g,i]
    have p:=J1 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw[bt];intro w hw;unfold m5;rw[af]
   by_cases h1:land d w.s0=0
   . exact inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr;by_contra h2;exact cz.mp q (y w hw h1) (x w hw h2)
 . rw[beq_eq];apply aw;intro r;rw[Ym,ax]
   by_cases hr:r < e.length
   . simp only[hr,decide_true,bz];rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land d w.a0) 0=true:=beq_eq.mpr (by
        by_contra o;exact cz.mp q hu (x w hw o))
       unfold w8;simp only[s,↓reduceIte]
       by_cases t:beq (land d w.s0) 0=true
       . simp only[t,↓reduceIte];rw[m6 (h w hw)];simp[hr,g,i]
       . simp only[t,ae,↓reduceIte];rw[m9 (h w hw)];simp[hr,g,i]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land d w.s0) 0=true:=beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold w8;simp only[t,↓reduceIte]
       by_cases s:beq (land d w.a0) 0=true
       . simp only[s,↓reduceIte];rw[m6 (h w hw)];simp[hr,g,i]
       . simp only[s,ae,↓reduceIte];rw[v6 (h w hw)];simp[hr,g,i]
   . simp only[hr,decide_false]
     cases ha:ws.any (fun w=>(w8 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=bz.mp ha;unfold w8 at n;split_ifs at n
       . rw[m6 (h w hw)] at n;simp[hr] at n
       . rw[v6 (h w hw)] at n;simp[hr] at n
       . rw[m9 (h w hw)] at n;simp[hr] at n
lemma X8 {M d:ℕ} {f:W (ℕ×ℕ)} {l:W (ℕ×ℕ)}
  (hp:∀ pq ∈ f,M.testBit pq.1=true/\d.testBit pq.1=true /\
            M.testBit pq.2=true/\d.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (m:(ws.map J.tt).Nodup)
  (j:∀ w ∈ ws,d6 M f l w)
  (h:i9 (e7 M) (g2 M) d nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  l5 (2^f.length - 1) ws=true:=by
 have g:=o3 h;rw[bR m,cb,hc] at g
 by_cases htight:zs.length+1=k
 . have o:=B8 hp m j h (Nat.le_refl _) (by omega);refine El ws j (ws.map J.tt).toFinset ∅ (de _) (Finset.empty_subset _) (Finset.disjoint_empty_right _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) o;rw[l9,ax] at i;simp only[hr,decide_true,bz] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=true at e;rw[m9 (j w hw)] at e;simp only[hr,↓reduceDIte,ah,cj] at e;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have p:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,n,q⟩ :=
    X1 hp zs nu (ws.map J.tt).toFinset h (by rw[bR m,cb,hc,p])
   exact El ws j R S hR hS n q
lemma Yn {M j:ℕ} {d:W (ℕ×ℕ)} {p:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw:J} {r:W J} (z0:((nw::r).map J.tt).Nodup)
  (s:∀ w ∈ nw::r,d6 M d p w)
  (h:i9 (e7 M) (g2 M) j nu zs ((nw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::r).length=k) :
  (beq (lor (c8 true r) nw.s0) (2^d.length - 1) ||
   beq (lor (c8 true r) nw.a0) (2^d.length - 1))=true:=by
 have o:=o3 h;rw[bR z0,cb,hc] at o
 have t:∃ R S:ad ℕ,R ⊆ ((nw::r).map J.tt).toFinset/\S ⊆ ((nw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z2:=B8 hp z0 s h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map J.tt).toFinset,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have q:=congrArg (fun x=>x.testBit i) z2;rw[l9,ax] at q;simp only[hi,decide_true,bz] at q;obtain ⟨w,hw,n⟩:=q;change w.s0.testBit i=true at n;rw[m9 (s w hw)] at n;simp only[hi,↓reduceDIte,ah,cj] at n;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact X1 hp zs nu _ h (by rw[bR z0,cb,hc];omega)
 obtain ⟨R,S,hR,hS,z1,z⟩:=t;have e:=s nw (by simp);have g:∀ w ∈ r,d6 M d p w:=fun w hw=>s w (by simp[hw])
 have y:∀ i,d.length<=i->(c8 true r).testBit i=false:=fun i hi=>by
  rw[l9];simp only[List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw[m6 (g w hw)];simp[show ¬ i < d.length by omega]
 rw[af,beq_eq,beq_eq]
 by_cases v:nw.tt ∈ R
 . left;apply aw;intro i;rw[i7,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . right;rw[m9 e];simp[hi,m,l]
       . left;rw[l9,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m6 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . exact absurd hu (cz.mp z1 v)
       . left;rw[l9,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m6 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[m9 e];simp[hi]
 . right;apply aw;intro i;rw[i7,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . exact absurd hu v
       . left;rw[l9,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m6 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . right;rw[v6 e];simp[hi,m,l]
       . left;rw[l9,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m6 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[v6 e];simp[hi]
lemma Fa {M j:ℕ} {d:W (ℕ×ℕ)} {s:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw kw:J} {r:W J} (z2:((nw::kw::r).map J.tt).Nodup)
  (v:∀ w ∈ nw::kw::r,d6 M d s w)
  (h:i9 (e7 M) (g2 M) j nu zs ((nw::kw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::kw::r).length=k) :
  A7 (2^d.length - 1) (c8 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have q:=o3 h;rw[bR z2,cb,hc] at q
 have z:∃ R S:ad ℕ,R ⊆ ((nw::kw::r).map J.tt).toFinset/\S ⊆ ((nw::kw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have za:=B8 hp z2 v h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map J.tt).toFinset,∅,de _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun i hi=>?_⟩;left;have y:=congrArg (fun x=>x.testBit i) za;rw[l9,ax] at y;simp only[hi,decide_true,bz] at y;obtain ⟨w,hw,m⟩:=y;change w.s0.testBit i=true at m;rw[m9 (v w hw)] at m;simp only[hi,↓reduceDIte,ah,cj] at m;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact X1 hp zs nu _ h (by rw[bR z2,cb,hc];omega)
 obtain ⟨R,S,hR,hS,l,zc⟩:=z;have e:=v nw (by simp);have f:=v kw (by simp);have n:∀ w ∈ r,d6 M d s w:=fun w hw=>v w (by simp[hw])
 have zb:∀ i,d.length<=i->(c8 true r).testBit i=false:=fun i hi=>by
  rw[l9];simp only[List.any_eq_false];intro w hw;change ¬ w.s1.testBit i=true;rw[m6 (n w hw)];simp[show ¬ i < d.length by omega]
 have g:∀ (b1 b2:ac),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (c8 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^d.length - 1:=by
  intro b1 b2 zd ze zf zg;apply aw;intro i;rw[i7,i7,au,au,ax]
  by_cases hi:i < d.length
  . simp only[hi,decide_true,af];rcases zc i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (ze rfl)
        . left;right;simp only[↓reduceIte];rw[m9 e];simp[hi,p,o]
      . rcases aN.mp hw' with rfl | t
        . cases b2;· exact absurd hu (zg rfl)
          . right;simp only[↓reduceIte];rw[m9 f];simp[hi,p,o]
        . left;left;rw[l9,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[m6 (n w t)];simp[hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· left;right;simp only[↓reduceIte,ae];rw[v6 e];simp[hi,p,o]
        . exact absurd hu (zd rfl)
      . rcases aN.mp hw' with rfl | t
        . cases b2;· right;simp only[↓reduceIte,ae];rw[v6 f];simp[hi,p,o]
          . exact absurd hu (zf rfl)
        . left;left;rw[l9,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[m6 (n w t)];simp[hi,p,o]
  . simp only[hi,decide_false,zb i (cy hi),ao]
    cases b1<;>cases b2<;>simp only[↓reduceIte,ae]
    . rw[v6 e,v6 f];simp[hi]
    . rw[v6 e,m9 f];simp[hi]
    . rw[m9 e,v6 f];simp[hi]
    . rw[m9 e,m9 f];simp[hi]
 unfold A7;simp only[e8,af,beq_eq]
 by_cases z0:nw.tt ∈ R<;>by_cases z1:kw.tt ∈ R
 . left;exact g true true (fun _=>cz.mp l z0) (by simp) (fun _=>cz.mp l z1) (by simp)
 . right;left;exact g true false (fun _=>cz.mp l z0) (by simp) (by simp) (fun _=>z1)
 . right;right;left;exact g false true (by simp) (fun _=>z0) (fun _=>cz.mp l z1) (by simp)
 . right;right;right;exact g false false (by simp) (fun _=>z0) (by simp) (fun _=>z1)
lemma Y2 {M d:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (j:(ws.map J.tt).Nodup)
  (h:i9 (e7 M) (g2 M) d nb.toNat zs (ws.map J.tt).toFinset) (s:zs.length<=1) :
  v4 nb d (M^^^d) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=Q0 j h;simp[v4,ha]
 | cons z zs =>
  have p:zs=[]:=List.eq_nil_of_length_eq_zero (by simp only[bg] at s;omega);subst p
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,u,rfl,hz⟩,i,hs,rfl⟩,f⟩ |
            ⟨n,⟨A,e,⟨a,rfl,hz⟩,i,hs,rfl⟩,f⟩⟩
  . change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
    have m:e=∅:=by
     have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst m;have l:z=d:=Finset.singleton_injective (by simpa using f);subst l;have hs':(ws.map J.tt).toFinset={a,b}:=by simpa using hs
    have o:ws.length=2:=by
     rw[<- cb J.tt,<- bR j,hs',Finset.card_pair u]
    match ws,o,hs' with
    | [x,y],_,hs' =>
     have g:({x.tt,y.tt}:ad ℕ)={a,b}:=by simpa using hs'
     have q:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:ad ℕ):=g ▸ by simp
      have hy:y.tt ∈ ({a,b}:ad ℕ):=g ▸ by simp
      simp only[bh,bj] at hx hy;have r:x.tt≠y.tt:=by simpa using (bf.mp j).1
      rcases hx with h1 | h1<;>rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) r | exact inl ⟨h1,h2⟩ | exact inr ⟨h1,h2⟩
     simp only[e7,bi,bh,bj] at hz;rcases q with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he<;>simp[v4,e8,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only[v4,e8,af,beq_eq,h9];left;rw[h1,h2,bo,<- he]
       . simp only[v4,e8,af,beq_eq,i7];right;rw[h1,h2,bl,<- he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
     have m:e=∅:=by
      have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=d:=Finset.singleton_injective (by simpa using f);subst l;have hs':(ws.map J.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=Q0 j hs';simp only[g2,bi,bj] at hz
     have t:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa[<- Nat.xor_assoc] using this.symm
     simp[v4,e8,hx,t]
lemma Ev {M e:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (xd:(ws.map J.tt).Nodup) (zu:∀ w ∈ ws,w.tt&&&M=w.tt) (xb:e≠0) (xa:e≠M)
  (h:i9 (e7 M) (g2 M) e nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length<=2) :
  x8 nb M e (M^^^e) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,ay,cp] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,au,ay] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length<=1
 . have zw:=Y2 xd h h1
   cases ws with
   | nil=>simp[v4] at zw
   | cons a t =>
    cases t with
    | nil=>simpa[x8,v4] using zw
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only[v4,e8,af,beq_eq] at zw;simp only[x8,e8,af,beq_eq];rcases zw with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp[v4] at zw
 . have zy:zs.length=2:=by omega
   have ze:=o3 h;rw[bR xd,cb,zy] at ze
   match zs,zy with
   | [z1,z2],_ =>
    have xv:∃ za o s1 i2,
      za.toNat+o.toNat<=nb.toNat /\
      q5 (e7 M) (g2 M) za (ws.map J.tt).toFinset z1 s1 /\
      q5 (e7 M) (g2 M) o s1 z2 i2/\i2={e}:=by
     rcases h with ⟨s1,⟨hs1,⟨i2,⟨zj,zd⟩ | ⟨xu,zj,zd⟩⟩⟩ | ⟨xw,hs1,⟨i2,⟨zj,zd⟩ | ⟨xu,zj,zd⟩⟩⟩⟩
     . exact ⟨false,false,s1,i2,by simp,hs1,zj,zd⟩
     . exact ⟨false,true,s1,i2,by simp;omega,hs1,zj,zd⟩
     . exact ⟨true,false,s1,i2,by simp;omega,hs1,zj,zd⟩
     . exact ⟨true,true,s1,i2,by cases nb<;>simp at xw xu,hs1,zj,zd⟩
    obtain ⟨za,o,s1,i2,zh,⟨A1,d,z,xk,hs0,rfl⟩,⟨A2,zr,s,xj,hs1,rfl⟩,zd⟩:=xv;have xr:z2 ∉ zr:=fun hm=>xj (hs1 ▸ bw _ hm)
    have xt:zr=∅:=by
     have hc:=congrArg Finset.card zd;rw[bv xr,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst xt;have hz2g:z2=e:=Finset.singleton_injective (by simpa using zd);subst z2;have hs1':insert z1 d=A2:=by simpa using hs1
    have zl:z1 ∉ d:=fun hm=>xk (hs0 ▸ bw _ hm)
    have x2:ws≠[]:=by
     intro he;subst he;simp only[List.map_nil,List.toFinset_nil] at hs0
     cases za
     . rcases z with ⟨a,_,_,rfl,_⟩;exact absurd (hs0 ▸ bx _ (by simp):a ∈ (∅:ad ℕ)) (Finset.notMem_empty a)
     . rcases z with ⟨a,rfl,_⟩;exact absurd (hs0 ▸ bx _ (by simp):a ∈ (∅:ad ℕ)) (Finset.notMem_empty a)
    match ws,ze,x2 with
    | [x],_,_ =>
     have zo:({x.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     cases za with
     | false =>
      exfalso;rcases z with ⟨a,b,x1,rfl,_⟩;have ha:a ∈ ({x.tt}:ad ℕ):=zo ▸ bx _ (by simp);have hb:b ∈ ({x.tt}:ad ℕ):=zo ▸ bx _ (by simp);simp only[bj] at ha hb;exact x1 (ha.trans hb.symm)
     | true =>
      rcases z with ⟨a,rfl,zc⟩;have xs:x.tt=a:=(bj.mp (zo ▸ bx _ (by simp))).symm;have f:z1=M^^^a:=bj.mp (bi.mp zc).1
      have zv:d ⊆ {a}:=fun u hu=>by
       have:u ∈ ({x.tt}:ad ℕ):=zo ▸ bw _ hu;simpa[xs] using this
      cases o with
      | false =>
       exfalso;rcases s with ⟨u,v,z0,rfl,l⟩;have zt:({u,v}:ad ℕ) ⊆ {z1,a}:=hs1' ▸ ce z1 zv;have hu:u=z1\/u=a:=by simpa using zt (by simp)
       have hv:v=z1\/v=a:=by simpa using zt (by simp)
       have m:(u=z1/\v=a)\/(u=a/\v=z1):=by
        rcases hu with rfl | rfl<;>rcases hv with rfl | rfl <;>
         first | exact absurd rfl z0 | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
       have zb:=j a (xs ▸ zu x (by simp));simp only[e7,bi,bh,bj] at l;rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . rcases l.1 with h | h
         . exact xb (h.trans (f ▸ zb.1))
         . exact xa (h.trans (f ▸ zb.2))
       . rcases l.1 with h | h
         . exact xb (h.trans (bo _ _ ▸ f ▸ zb.1))
         . exact xa (h.trans (bl _ _ ▸ f ▸ zb.2))
      | true =>
       cases nb<;>simp at zh
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (bf.mp xd).1
     have xh:({x.tt,y.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     have i:∀ u,u ∈ A1 ∪ d->u=x.tt\/u=y.tt:=fun u hu=>by
      rw[<- xh] at hu;simpa only[bh,bj] using hu
     cases za with
     | false =>
      rcases z with ⟨a,b,x1,rfl,zc⟩
      have xf:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
       have ha:=i a (bx _ (by simp));have hb:=i b (bx _ (by simp))
       rcases ha with rfl | rfl<;>rcases hb with rfl | rfl <;>
        first | exact absurd rfl x1 | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
      have zn:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
       simp only[e7,bi,bh,bj] at zc;rcases xf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . exact zc.1
       . rcases zc.1 with h | h
         . left;rw[h,bo]
         . right;rw[h,bl]
      cases o with
      | false =>
       rcases s with ⟨u,v,z0,rfl,l⟩
       have zf:z1=u\/z1=v:=by
        have:z1 ∈ ({u,v}:ad ℕ):=hs1' ▸ cg _ _;simpa using this
       have zg:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
        rcases zf with rfl | rfl
        . have hv:v ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:ad ℕ)))).resolve_left z0.symm;exact ⟨v,i v (bw _ hv),inl ⟨rfl,rfl⟩⟩
        . have hu:u ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:ad ℕ)))).resolve_left z0;exact ⟨u,i u (bw _ hu),inr ⟨rfl,rfl⟩⟩
       obtain ⟨w,hw,zk⟩:=zg;simp only[e7,bi,bh,bj] at l
       have zi:e=z1&&&w\/e=z1|||w:=by
        rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       have g:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩<;>(apply aw;intro r;simp only[ar,au];cases p.testBit r<;>cases q.testBit r<;>rfl)
       simp only[x8,e8,af,beq_eq,h9,i7];rcases zn with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases zi with h | h
       . right;right;left;rw[h,(g x.tt y.tt).1]
       . left;rw[h,(g x.tt y.tt).2.1]
       . right;right;left;rw[h,bo x.tt y.tt,(g y.tt x.tt).1,bo]
       . right;left;rw[h,bo x.tt y.tt,(g y.tt x.tt).2.1]
       . left;rw[h,(g x.tt y.tt).2.2.1]
       . right;right;right;left;rw[h,(g x.tt y.tt).2.2.2]
       . right;left;rw[h,bl x.tt y.tt,(g y.tt x.tt).2.2.1]
       . right;right;right;left;rw[h,bl x.tt y.tt,(g y.tt x.tt).2.2.2,bl]
      | true =>
       cases nb with
       | false=>simp at zh
       | true =>
        rcases s with ⟨u,rfl,l⟩;have xi:z1=u:=bj.mp (hs1' ▸ cg z1 d)
        have zm:z1=M^^^e:=by
         have h1:=bj.mp (bi.mp l).1;rw[<- xi] at h1;have:=congrArg (M^^^·) h1;simpa[<- Nat.xor_assoc] using this.symm
        simp only[x8,e8,af,beq_eq,h9,i7,r6];rcases zn with he | he
        . right;right;right;right;left;exact he.symm.trans zm
        . right;right;right;right;right;left;exact he.symm.trans zm
     | true =>
      cases nb with
      | false=>simp at zh
      | true =>
       cases o with
       | true=>simp at zh
       | false =>
        rcases z with ⟨a,rfl,zc⟩;rcases s with ⟨u,v,z0,rfl,l⟩;have xp:a=x.tt\/a=y.tt:=i a (bx _ (by simp));have f:z1=M^^^a:=bj.mp (bi.mp zc).1
        have zf:z1=u\/z1=v:=by
         have:z1 ∈ ({u,v}:ad ℕ):=hs1' ▸ cg _ _;simpa using this
        have zg:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
         rcases zf with rfl | rfl
         . have hv:v ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:ad ℕ)))).resolve_left z0.symm;exact ⟨v,i v (bw _ hv),inl ⟨rfl,rfl⟩⟩
         . have hu:u ∈ d:=(bh.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:ad ℕ)))).resolve_left z0;exact ⟨u,i u (bw _ hu),inr ⟨rfl,rfl⟩⟩
        obtain ⟨w,hw,zk⟩:=zg;simp only[e7,bi,bh,bj] at l
        have zi:e=z1&&&w\/e=z1|||w:=by
         rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact l.1
         . rcases l.1 with h | h
           . left;rw[h,bo]
           . right;rw[h,bl]
        simp only[x8,e8,af,beq_eq,h9,i7,r6];rcases xp with rfl | rfl<;>rcases hw with rfl | rfl
        . exfalso;have zb:=j x.tt (zu x (by simp));rcases zi with h | h
          . exact xb (h.trans (f ▸ zb.1))
          . exact xa (h.trans (f ▸ zb.2))
        . rcases zi with h | h
          . right;right;right;right;right;right;left;exact (f ▸ h).symm
          . right;right;right;right;right;right;right;left;exact (f ▸ h).symm
        . rcases zi with h | h
          . right;right;right;right;right;right;right;right;left;rw[bo];exact (f ▸ h).symm
          . right;right;right;right;right;right;right;right;right;rw[bl];exact (f ▸ h).symm
        . exfalso;have zb:=j y.tt (zu y (by simp));rcases zi with h | h
          . exact xb (h.trans (f ▸ zb.1))
          . exact xa (h.trans (f ▸ zb.2))
    | [x,y,w],_,_ =>
     have zx:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=bf.mp xd;have h2:=bf.mp h1.2;exact ⟨fun he=>h1.1 (by simp[he]),fun he=>h1.1 (by simp[he]),fun he=>h2.1 (by simp[he])⟩
     have xg:({x.tt,y.tt,w.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     have zq:(A1 ∪ d).card=3:=by
      rw[<- xg,bv (by simp[zx.1,zx.2.1]),
        bv (by simp[zx.2.2]),cd]
     cases za with
     | true =>
      exfalso;rcases z with ⟨a,rfl,_⟩
      have zp:d.card<=1:=by
       cases o
       . rcases s with ⟨u,v,z0,rfl,_⟩;have xm:(insert z1 d).card=2:=by rw[hs1',Finset.card_pair z0]
         rw[bv zl] at xm;omega
       . rcases s with ⟨u,rfl,_⟩;have xn:(insert z1 d).card=1:=by rw[hs1',cd]
         rw[bv zl] at xn;omega
      have hu:=cf ({a}:ad ℕ) d;rw[cd] at hu;omega
     | false =>
      rcases z with ⟨a,b,x1,rfl,zc⟩
      cases o with
      | true =>
       exfalso;rcases s with ⟨u,rfl,_⟩;have xn:(insert z1 d).card=1:=by rw[hs1',cd]
       rw[bv zl] at xn;have hr0:d.card=0:=by omega
       have hu:=cf ({a,b}:ad ℕ) d;have h2:=ct a {b};simp at h2;omega
      | false =>
       rcases s with ⟨u,v,z0,rfl,l⟩
       have zp:d.card=1:=by
        have xm:(insert z1 d).card=2:=by rw[hs1',Finset.card_pair z0]
        rw[bv zl] at xm;omega
       obtain ⟨c,xl⟩:=Finset.card_eq_one.mp zp;subst xl
       have m:(u=z1/\v=c)\/(u=c/\v=z1):=by
        have h1:u ∈ ({z1,c}:ad ℕ):=hs1' ▸ by simp
        have h2:v ∈ ({z1,c}:ad ℕ):=hs1' ▸ by simp
        simp only[bh,bj] at h1 h2
        rcases h1 with rfl | rfl<;>rcases h2 with rfl | rfl <;>
         first | exact absurd rfl z0 | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
       have zz:({a,b,c}:ad ℕ)={x.tt,y.tt,w.tt}:=by
        rw[xg];ext q;simp only[Finset.mem_union,bh,bj];tauto
       have xq:a≠c:=by
        intro he;subst he;have:({a,b}:ad ℕ) ∪ {a}={a,b}:=by ext q;simp
        rw[this] at zq;have:=ct a {b};simp at this;omega
       have xo:b≠c:=by
        intro he;subst he;have:({a,b}:ad ℕ) ∪ {b}={a,b}:=by ext q;simp
        rw[this] at zq;have:=ct a {b};simp at this;omega
       have xc:(c=w.tt/\((a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt))) \/
              (c=y.tt/\((a=x.tt/\b=w.tt)\/(a=w.tt/\b=x.tt))) \/
              (c=x.tt/\((a=y.tt/\b=w.tt)\/(a=w.tt/\b=y.tt))):=by
        have ha:a ∈ ({x.tt,y.tt,w.tt}:ad ℕ):=zz ▸ by simp
        have hb:b ∈ ({x.tt,y.tt,w.tt}:ad ℕ):=zz ▸ by simp
        have hc':c ∈ ({x.tt,y.tt,w.tt}:ad ℕ):=zz ▸ by simp
        simp only[bh,bj] at ha hb hc'
        rcases hc' with rfl | rfl | rfl<;>rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl <;>
         first
         | exact absurd rfl x1
         | exact absurd rfl xq
         | exact absurd rfl xo
         | exact inl ⟨rfl,inl ⟨rfl,rfl⟩⟩
         | exact inl ⟨rfl,inr ⟨rfl,rfl⟩⟩
         | exact inr (inl ⟨rfl,inl ⟨rfl,rfl⟩⟩)
         | exact inr (inl ⟨rfl,inr ⟨rfl,rfl⟩⟩)
         | exact inr (inr ⟨rfl,inl ⟨rfl,rfl⟩⟩)
         | exact inr (inr ⟨rfl,inr ⟨rfl,rfl⟩⟩)
       simp only[e7,bi,bh,bj] at zc l
       have zi:e=z1&&&c\/e=z1|||c:=by
        rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       simp only[x8,e8,af,beq_eq,h9,i7]
       have xe:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
         (p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
         (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
        refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
         (apply aw;intro k;simp only[ar,au];
          cases p.testBit k<;>cases q.testBit k<;>cases r.testBit k<;>rfl)
       rcases xc with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
        rcases zc.1 with rfl | rfl<;>rcases zi with h | h
       all_goals
        try (rw[bo y.tt x.tt] at h)
        try (rw[bl y.tt x.tt] at h)
        try (rw[bo w.tt x.tt] at h)
        try (rw[bl w.tt x.tt] at h)
        try (rw[bo w.tt y.tt] at h)
        try (rw[bl w.tt y.tt] at h)
        try (rw[(xe x.tt y.tt w.tt).2.2.1] at h)
        try (rw[(xe x.tt y.tt w.tt).2.2.2.1] at h)
        try (rw[(xe x.tt y.tt w.tt).2.2.2.2.1] at h)
        try (rw[(xe x.tt y.tt w.tt).2.2.2.2.2] at h)
        simp[<- h]
    | _::_::_::_::_,hc,_=>simp only[bg] at hc;omega
def g8 (ws:W J) (l:ℕ):ℕ:=(ws.map fun w=>c7 w.c l).sum
lemma Xo {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (k:(ws.map J.tt).Nodup) (i:∀ w ∈ ws,d6 M e d w)
  {l:ℕ} (hl:l < d.length) :
  g8 ws l<=((ws.map J.tt).toFinset.filter (fun t=>g1 (d.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp[g8]
 | cons w f ih =>
  have hnd':=bf.mp k;have g:=i w (by simp);have h:∀ x ∈ f,d6 M e d x:=fun x hx=>i x (ch _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(n0 g).2 l hl;simp only[g8,bL,da,List.toFinset_cons,Finset.filter_insert]
  have j:w.tt ∉ (f.map J.tt).toFinset.filter (fun t=>g1 (d.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (aF.mp (bi.mp hm).1)
  by_cases hf:g1 (d.getD l (0,0)).1 w.tt=true
  . simp only[hf,↓reduceIte,bv j];unfold g8 at iht;omega
  . have n:c7 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only[hf,n,Nat.zero_add];exact iht
def q6 (f:ℕ->ad ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W J):Prop :=
 pz < 64^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  c7 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ad ℕ,
   un+nu<=1 /\
   m8 (e7 e) (g2 e) u un (f e) av /\
   (∀ w ∈ ws,j9 e av (w.tt&&&e)) /\
   c7 pz l+lb_l+g8 ws l=32+u+k
lemma Xz {d:ℕ->ad ℕ} {e:W (ℕ×ℕ)} {k f nu2 pz:ℕ} {ws:W J}
  (h:q6 d e k nu2 pz ws) (hle:f<=nu2) :
  q6 d e k f pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,g⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,g⟩
lemma E9 {M e:ℕ} {avM_fn:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (s:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e7 p.1) (g2 p.1) (e&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:W ℕ} {ws:W J}
  (z2:(ws.map J.tt).Nodup) (y:∀ w ∈ ws,d6 M n d w)
  (j:q6 avM_fn d k nu pz ws)
  (z0:i9 (e7 M) (g2 M) e nu zs (ws.map J.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f8 d.length=f8 d.length:=by
 rw[u6 d.length pz j.1];intro l hl
 have v:d.getD l (0,0) ∈ d:=by
  rw[cw,cx hl];exact cc hl
 obtain ⟨f,q,o,hlb1,z1⟩:=s _ v;obtain ⟨_,u,un,av,z,r,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map J.tt).toFinset,j9 (d.getD l (0,0)).1 av (t&&&(d.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);exact h w hw
 obtain ⟨m,hm_le,x⟩:=Eb f q o zs nu (ws.map J.tt).toFinset av z0 i;have g:=Ez r x
 have hge_lb:(d.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact z1 (K1 g (by omega) z)
 have hfc:=Xo z2 y hl;omega
lemma Xk {k m i:ℕ} {d:ac} {g sz ls pz:ℕ} {ws l:W J} {a b:J} :
  ∀ (l1 j:W J) (e:ℕ) (f:W J) (c:h7),
   (c ∈ k4 k m i d g sz ls pz ws a b (e6 d a) (e6 d b)
      (lor e (c8 d l1)) (e4 l (l1.reverse++j) f) f false \/
    c ∈ k4 k m i d g sz ls pz ws a b (e6 d a) (e6 d b)
      (lor e (c8 d l1)) (e4 l (l1.reverse++j) f) f true) ->
   c ∈ k5 k m i d g sz ls pz ws a (e6 d a) l (l1++(b::f)) j e:=by
 intro l1;induction l1 with
 | nil =>
  intro j e f c hc;simp only[cq,k5,bp,List.reverse_nil,z9,i7,cs] at hc ⊢;rcases hc with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys ih =>
  intro j e f c hc;simp only[ci,k5,bp];right;apply ih (y::j) (lor e (e6 d y)) f c;simpa[be,bd,n9,i7,bk] using hc
lemma Xl {j k h:ℕ} {d:ac} {g sz ls pz:ℕ} {ws:W J} {a b:J} :
  ∀ (l0 i:W J) (e:ℕ) (l1 f:W J) (c:h7),
   (c ∈ k4 j k h d g sz ls pz ws a b (e6 d a) (e6 d b)
      (lor (lor e (c8 d l0)) (c8 d l1)) (e4 (l0.reverse++i) l1.reverse f) f false \/
    c ∈ k4 j k h d g sz ls pz ws a b (e6 d a) (e6 d b)
      (lor (lor e (c8 d l0)) (c8 d l1)) (e4 (l0.reverse++i) l1.reverse f) f true) ->
   c ∈ i5 j k h d g sz ls pz ws (l0++(a::(l1++(b::f)))) i e:=by
 intro l0;induction l0 with
 | nil =>
  intro i e l1 f c hc;simp only[cq,i5,bp,List.reverse_nil,z9,i7,cs] at hc ⊢;left;exact Xk l1 [] e f c (by simpa using hc)
 | cons y ys ih =>
  intro i e l1 f c hc;simp only[ci,i5,bp];right;apply ih (y::i) (lor e (e6 d y)) l1 f c;simpa[be,bd,n9,i7,bk] using hc
lemma Ys {i j g:ℕ} {f sz ls pz:ℕ} {ws:W J} {a:J} :
  ∀ (l0 h:W J) (d:ℕ) (e:W J) (c:h7),
   c ∈ F6 i j g f sz ls pz ws a (lor d (c8 false l0)) ((l0.reverse++h).reverse++e) e ->
   c ∈ v5 i j g f sz ls pz ws (l0++(a::e)) h d:=by
 intro l0;induction l0 with
 | nil =>
  intro h d e c hc;simp only[cq,v5,bp,List.reverse_nil,z9,i7,cs] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro h d e c hc;simp only[ci,v5,bp];right;apply ih (y::h) (lor d y.s0) e c;simpa[be,bd,n9,e6,i7,bk] using hc
lemma Fj {l1 l2:W J} (hp:l1.Perm l2) (l:ℕ):g8 l1 l=g8 l2 l :=
 (hp.map _).sum_eq
lemma Wx {M:ℕ} {y:ℕ->ad ℕ} {zh:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:W J} {a b nw:J} (m:ac)
  (j:d6 M zh e a) (n:d6 M zh e b)
  (s:nw.tt=if m then a.tt|||b.tt else a.tt&&&b.tt)
  (zd:nw.c=(if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b))
  (zq:nw.tt ∈ e7 M a.tt b.tt)
  (v:ws.Perm (a::b::r))
  (ze:q6 y e (k+1) nu pz ws)
  (zl:∀ l < e.length,32<=c7 pz l)
  (z2 z1:ac) :
  let z0:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match z2,z1 with
   | false,false=>z0
   | true,false=>z0 - a.c
   | false,true=>z0 - b.c
   | true,true=>(z0 - a.c) - b.c
  let xb:=match z2,z1 with
   | false,false=>nw::r
   | true,false=>nw::a::r
   | false,true=>nw::b::r
   | true,true=>nw::a::b::r
  q6 y e k nu pz' xb /\
  (z0 < 64^e.length/\∀ l < e.length,c7 z0 l<=62 /\
   c7 z0 l+c7 nw.c l=c7 pz l+c7 (a.c&&&b.c) l):=by
 have g:=n0 j;have h:=n0 n;have zn:a.c&&&b.c < 64^e.length:=u5 g.1
 have zp:nw.c < 64^e.length:=by
  rw[zd];cases m<;>simp only[↓reduceIte,ae]
  . exact t0 (t0 j.ha.1 n.ha.1) (u5 j.hb.1)
  . exact t0 (u5 j.ha.1) (t0 j.hb.1 n.hb.1)
 have z:∀ l < e.length,c7 nw.c l<=1:=by
  intro l hl;rw[zd];have h1:=(j.ha.2 l hl).1;have h2:=(j.hb.2 l hl).1;have h3:=(n.ha.2 l hl).1;have h4:=(n.hb.2 l hl).1
  cases m<;>simp only[↓reduceIte,ae,u8,o9]
  . exact Yy h1 h2 h3 h4
  . exact Zd h1 h2 h3 h4
 have zg:∀ l < e.length,c7 (a.c&&&b.c) l<=1:=by
  intro l hl;rw[u8];have h1:=(g.2 l hl).1;have h2:=(h.2 l hl).1;exact (S4 h1 h2).1
 have zm:=X7 e.length pz (a.c&&&b.c) ze.1 zn (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have o:=l8 e.length (pz+(a.c&&&b.c)) nw.c zm.1 zp (fun l hl=>by
  rw[zm.2 l hl];have:=zl l hl;have:=z l hl;omega)
 have xa:=Xh j n m
 have d:∀ l < e.length,c7 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=c7 ((pz+(a.c&&&b.c)) - nw.c) l /\
   c7 ((pz+(a.c&&&b.c)) - nw.c) l+c7 nw.c l=c7 pz l+c7 (a.c&&&b.c) l:=by
  intro l hl;rw[o.2 l hl,zm.2 l hl];have zw:=(ze.2 l hl).1;have h32:=zl l hl;have hcz:=z l hl;have hle_cz:c7 (a.c&&&b.c) l<=c7 nw.c l:=by rw[zd];exact xa l hl
  omega
 have i:∀ l (hl:l < e.length),
   let zo:=(e.getD l (0,0)).1;let lb_l:=(e.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+nu<=1 /\
    m8 (e7 zo) (g2 zo) u' un' (y zo) av' /\
    (∀ w ∈ (nw::a::b::r),j9 zo av' (w.tt&&&zo)) /\
    c7 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+g8 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zt,zc,f,heq⟩:=ze.2 l hl;have q:a ∈ ws:=v.mem_iff.mpr (by simp);have p:b ∈ ws:=v.mem_iff.mpr (by simp);have zb:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:g8 ws l=c7 a.c l+c7 b.c l+g8 r l:=by
   rw[Fj v l];simp only[g8,bL,da];omega
  have hsum_nwr:g8 (nw::r) l=c7 nw.c l+g8 r l:=by
   simp only[g8,bL,da]
  have ⟨_,_,zk⟩:=d l hl;have zz:=(g.2 l hl).1;have zy:=(h.2 l hl).1
  by_cases t:c7 a.c l=0/\c7 b.c l=0
  . rcases Ep av (f a q) (f b p) zq with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zt,Ek zc,?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact za
        . rw[hwa];exact f a q
        . rw[hwb];exact f b p
        . exact f w (zb w zj)
      . have x1:c7 (a.c&&&b.c) l=0:=by rw[u8,t.1,t.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(e.getD l (0,0)).1) av,zt,En zc ha' hb' hab' hz',?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact inr (inr (cg _ _))
        . rw[hwa];rcases f a q with h0 | h1 | hm
          . exact inl h0
          . exact inr (inl h1)
          . exact inr (inr (cv hm))
        . rw[hwb];rcases f b p with h0 | h1 | hm
          . exact inl h0
          . exact inr (inl h1)
          . exact inr (inr (cv hm))
        . rcases f w (zb w zj) with h0 | h1 | hm
          . exact inl h0
          . exact inr (inl h1)
          . exact inr (inr (cv hm))
      . have x1:c7 (a.c&&&b.c) l=0:=by rw[u8,t.1,t.2];rfl
        omega
  . have zs:c7 a.c l=1\/c7 b.c l=1:=by omega
    have za:j9 (e.getD l (0,0)).1 av (nw.tt&&&(e.getD l (0,0)).1):=by
     rcases zs with zv | zu
     . rcases (u7 _ _).mp ((g.2 l hl).2 zv) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r3,h0];left;simp
         . rw[t5,h0,Nat.zero_or];exact f b p
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r3,h1,bo,bn,cm];exact f b p
         . rw[t5,h1,bl,z4 (by rw[bn,cm])];right;left;rfl
     . rcases (u7 _ _).mp ((h.2 l hl).2 zu) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r3,h0];left;simp
         . rw[t5,h0,cs];exact f a q
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r3,h1,bn,cm];exact f a q
         . rw[t5,h1,z4 (by rw[bn,cm])];right;left;rfl
    refine ⟨u,un,av,zt,zc,?_,?_⟩
    . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
      . exact za
      . rw[hwa];exact f a q
      . rw[hwb];exact f b p
      . exact f w (zb w zj)
    . have hrel:=(Yx zz zy).2 zs;rw[u8] at zk;omega
 refine ⟨?_,o.1,fun l hl=>⟨(d l hl).1,(d l hl).2.2⟩⟩
 cases z2<;>cases z1
 . refine ⟨o.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;exact ⟨(d l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zx:=l8 e.length ((pz+(a.c&&&b.c)) - nw.c) b.c o.1 h.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zx.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zu:=(h.2 l hl).1;rw[zx.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:g8 (nw::b::r) l=c7 b.c l+g8 (nw::r) l:=by
    simp only[g8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=l8 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;rw[zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:g8 (nw::a::r) l=c7 a.c l+g8 (nw::r) l:=by
    simp only[g8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=l8 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   have zr:=l8 e.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 h.1
    (fun l hl=>by rw[zf.2 l hl];have:=(d l hl).2.1;have:=(g.2 l hl).1;have:=(h.2 l hl).1;omega)
   refine ⟨zr.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;have zu:=(h.2 l hl).1;rw[zr.2 l hl,zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have zi:g8 (nw::a::b::r) l=c7 a.c l+c7 b.c l+g8 (nw::r) l:=by
    simp only[g8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
lemma Xd {M:ℕ} {m:ℕ->ad ℕ} {zc:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (y:∀ p ∈ d,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:W J} {a nw:J}
  (zd:d6 M zc d a)
  (za:nw.tt=M^^^a.tt) (ze:nw.c=a.c)
  (z2:nw.tt ∈ g2 M a.tt)
  (v:ws.Perm (a::r))
  (n:q6 m d (k+1) 1 pz ws)
  (i:∀ l < d.length,32<=c7 pz l)
  (o:ac) :
  let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let zh:=if o then nw::a::r else nw::r
  q6 m d k 0 pz' zh /\
  (z < 64^d.length/\∀ l < d.length,c7 z l<=62/\c7 z l=c7 pz l - c7 a.c l):=by
 have g:=n0 zd
 have e:=l8 d.length pz a.c n.1 g.1 (fun l hl=>by
  have:=i l hl;have:=(g.2 l hl).1;omega)
 have h:∀ l (hl:l < d.length),
   let z1:=(d.getD l (0,0)).1;let lb_l:=(d.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+0<=1 /\
    m8 (e7 z1) (g2 z1) u' un' (m z1) av' /\
    (∀ w ∈ (nw::a::r),j9 z1 av' (w.tt&&&z1)) /\
    c7 (pz - a.c) l+lb_l+g8 (nw::r) l=32+u'+k:=by
  intro l hl
  have zb:d.getD l (0,0) ∈ d:=by
   rw[cw,cx hl];exact cc hl
  obtain ⟨_,u,un,av,hun,t,f,heq⟩:=n.2 l hl;have j:a ∈ ws:=v.mem_iff.mpr (by simp);have s:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:g8 ws l=c7 a.c l+g8 r l:=by
   rw[Fj v l];simp only[g8,bL,da]
  have hsum_nwr:g8 (nw::r) l=c7 a.c l+g8 r l:=by
   simp only[g8,bL,da,ze]
  have hca1:=(g.2 l hl).1;have zg:=i l hl;rw[e.2 l hl]
  by_cases hca0:c7 a.c l=0
  . rcases Eq (y _ zb) av (f a j) z2 with q | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Ek t,?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact q
      . rw[hwa];exact f a j
      . exact f w (s w z0)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(d.getD l (0,0)).1) av,by omega,Eo t ha' hz',?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact inr (inr (cg _ _))
      . rw[hwa];rcases f a j with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
      . rcases f w (s w z0) with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
  . have hca1':c7 a.c l=1:=by omega
    have q:j9 (d.getD l (0,0)).1 av (nw.tt&&&(d.getD l (0,0)).1):=by
     rw[za,J8 (y _ zb)];rcases (u7 _ _).mp ((g.2 l hl).2 hca1') with h0 | h1
     . right;left;rw[h0,Nat.xor_zero]
     . left;rw[h1,Nat.xor_self]
    refine ⟨u,un,av,by omega,t,?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
    . exact q
    . rw[hwa];exact f a j
    . exact f w (s w z0)
 refine ⟨?_,e.1,fun l hl=>⟨by rw[e.2 l hl];have:=(n.2 l hl).1;omega,e.2 l hl⟩⟩
 cases o<;>simp only[↓reduceIte,ae]
 . refine ⟨e.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl
   exact ⟨by rw[e.2 l hl];have:=(n.2 l hl).1;omega,u',un',av',hun',hr',
    fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zf:=l8 d.length (pz - a.c) a.c e.1 g.1
    (fun l hl=>by rw[e.2 l hl];have:=i l hl;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(n.2 l hl).1;have zg:=i l hl;have hca:=(g.2 l hl).1;rw[zf.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:g8 (nw::a::r) l=c7 a.c l+g8 (nw::r) l:=by
    simp only[g8,bL,da];omega
   rw[e.2 l hl] at heq';omega
lemma X9 {M:ℕ} {d u:W (ℕ×ℕ)}
  (i g sz ls pz:ℕ) (e:ac) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (z1:∀ w ∈ ws,d6 M d u w)
  (zb:sz<=g) (ze:e=ble (succ sz) g) :
  ∀ n f,
   ws=f.reverse++n ->
   (v5 M (2^d.length - 1) i g sz ls pz ws n f (b4 f)).any (fun s=>l s.ls s.pz s.ws)=true ->
    C2 M (2^d.length - 1) i (b4 ws) ls pz e l ws n f=true:=by
 have z:ble sz g=true:=ble_eq.mpr zb;intro n;induction n with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f y h;simp only[v5,aq,af] at h;change Bool.rec (motive:=fun _=>ac) (C2 M (2^d.length - 1) i (b4 ws) ls pz e l ws m (a::f)) true _=true;rw[e8,af];rcases h with h1 | h2
  . left;unfold F6 at h1
    cases hp':A6 ls a.tt (xor M a.tt)
    . simp only[hp',aj,↓reduceIte,bc,ae] at h1
    cases hg':beq (land (sub pz a.c) i) i
    . simp only[hp',hg',ai,aj,ae,↓reduceIte,bc] at h1
    cases hf':t7 M (xor M a.tt) ws
    . simp only[hp',hg',hf',ai,aj,ae,↓reduceIte,bc] at h1
    simp only[hp',hg',hf',ai,ae,↓reduceIte,aq,m0,List.any_cons,bc,bq,z,ak,<- ze,m3,af] at h1;simp only[Al,g3,A4,k6,m3]
    have p:beq (lor (c8 false ws) a.s1) (2^d.length - 1)=true:=by
     have z0:a ∈ ws:=y ▸ by simp
     have o:=z1 a z0
     have zc:∀ r,d.length<=r->(c8 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw[au,l9,m6 o]
      have h1:ws.any (fun w=>(e6 false w).testBit r)=false:=by
       simp only[List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw[m9 (z1 w hw)];simp[show ¬ r < d.length by omega]
      simp[h1,show ¬ r < d.length by omega]
     have k:∀ (x:ℕ),lor (lor (c8 false f) (c8 false m)) a.a0=x ->
       (x=2^d.length - 1\/lor x a.s0=2^d.length - 1) ->
       lor (c8 false ws) a.s1=2^d.length - 1:=by
      intro x hx v;apply aw;intro r;rw[i7,ax]
      by_cases hr:r < d.length
      . simp only[hr,decide_true]
        have t:(x|||a.s0).testBit r=true:=by
         rcases v with rfl | v
         . rw[au,ax];simp[hr]
         . rw[<- i7,v,ax];simp[hr]
        rw[<- hx] at t
        have q:c8 false ws|||a.s1=((c8 false f|||c8 false m)|||a.a0)|||a.s0:=by
         rw[y,z5,Z2,n9,<- Zc o];apply aw;intro j;simp only[au,e6]
         cases (c8 false f).testBit j<;>cases (c8 false m).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
        rw[q];exact t
      . simp only[hr,decide_false];exact zc r (cy hr)
     apply beq_eq.mpr;rcases h1 with hd | hk
     . have hb:=(ag.mp hd).1;exact k _ rfl (inl (beq_eq.mp hb))
     . have hb:=(ag.mp (ag.mp hk).1).2;exact k _ rfl (inr (beq_eq.mp hb))
    simp only[p,hp',hg',hf',↓reduceIte];rw[af];rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=ag.mp hd;simp only[hb,hn,↓reduceIte]
    . right;obtain ⟨h1',hn⟩:=ag.mp hk;obtain ⟨h2',zd⟩:=ag.mp h1';obtain ⟨ha,z2⟩:=ag.mp h2';simp only[ha,z2,zd,hn,↓reduceIte]
  . right
    have za:b4 (a::f)=lor (b4 f) a.s0:=by
     change a.s0|||b4 f=b4 f|||a.s0;exact bl _ _
    rw[<- za] at h2;exact ih (a::f) (by simpa[be,bd] using y) h2
lemma P3 {L pz δ c:ℕ}
  (n:pz < 64^L) (j:∀ l < L,32<=c7 pz l)
  (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,c7 δ l<=1)
  (k:c < 64^L) (m:∀ l < L,c7 c l<=1)
  (h1:beq (land (sub pz δ) (f8 L)) (f8 L)=true)
  (h2:beq (land (sub (sub pz δ) c) (f8 L)) (f8 L)=true) :
  beq (land (sub pz c) (f8 L)) (f8 L)=true:=by
 have d:=l8 L pz δ n hδ_lt (fun l hl=>by have:=j l hl;have:=hδ_le l hl;omega)
 have i:∀ l < L,32<=c7 (pz - δ) l :=
  (u6 L (pz - δ) d.1).mp (by simpa[h9,beq_eq] using h1)
 have f:=l8 L (pz - δ) c d.1 k (fun l hl=>by have:=i l hl;have:=m l hl;omega)
 have g:∀ l < L,32<=c7 (pz - δ - c) l :=
  (u6 L (pz - δ - c) f.1).mp (by simpa[h9,beq_eq] using h2)
 have e:=l8 L pz c n k (fun l hl=>by have:=j l hl;have:=m l hl;omega)
 exact beq_eq.mpr ((u6 L (pz - c) e.1).mpr fun l hl=>by
  have hA:=d.2 l hl;have hB:=f.2 l hl;have hC:=e.2 l hl;have hG:=g l hl;omega)
lemma Es {L x1 y1 x2 y2:ℕ}
  (h:x1 < 64^L/\∀ l < L,c7 x1 l<=1)
  (f:y1 < 64^L/\∀ l < L,c7 y1 l<=1)
  (g:x2 < 64^L/\∀ l < L,c7 x2 l<=1)
  (e:y2 < 64^L/\∀ l < L,c7 y2 l<=1) :
  lor (land x1 y1) (land x2 y2) < 64^L /\
  ∀ l < L,c7 (lor (land x1 y1) (land x2 y2)) l<=1:=by
 have d:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b ha hb;have i:(64:ℕ)^L=2^(6*L):=by rw[Nat.pow_mul]
  rw[i] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(d x1 y1 h.1 f.1).1;have h2:=(d x2 y2 g.1 e.1).1;refine ⟨(d _ _ h1 h2).2,fun l hl=>?_⟩;simp only[i7,h9,o9,u8];have a1:=h.2 l hl;have b1:=f.2 l hl;have a2:=g.2 l hl;have b2:=e.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma S3 {M:ℕ} {e d:W (ℕ×ℕ)} {w:J} (hw:d6 M e d w) :
  w.nc < 64^d.length/\∀ l < d.length,c7 w.nc l<=1:=by
 have hc:=n0 hw;have h1:n4 d.length < 64^d.length:=Y7 d.length;have f:(64:ℕ)^d.length=2^(6*d.length):=by rw[Nat.pow_mul]
 rw[hw.hnc];refine ⟨by rw[f];exact Nat.xor_lt_two_pow (f ▸ h1) (f ▸ hc.1),fun l hl=>?_⟩;rw[K4,J0 d.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases c7 w.c l<;>decide
lemma Eh {M:ℕ} {e j:W (ℕ×ℕ)} {ws:W J} {a b:J} (f:ac)
  (k:∀ w ∈ ws,d6 M e j w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:lor (b4 ws) (land (if f then lor a.lo b.lo else land a.lo b.lo)
   (xor (if f then lor a.lo b.lo else land a.lo b.lo)
        (if f then lor a.hi b.hi else land a.hi b.hi)))=2^e.length - 1) :
  b4 ws=2^e.length - 1:=by
 apply aw;intro r;have ha':=k a ha;have hb':=k b hb;have g:=congrArg (fun x=>x.testBit r) h;rw[i7,h9,r6,au,ar,ay] at g;rw[<- g]
 cases d:(b4 ws).testBit r
 . simp only[ao]
   have m:a.s0.testBit r=false:=by
    by_contra h1;have ht:a.s0.testBit r=true:=by cases h2:a.s0.testBit r<;>simp_all
    have i:(b4 ws).testBit r=true:=by
     rw[m3,l9,bz];exact ⟨a,ha,ht⟩
    rw[i] at d;cases d
   have l:b.s0.testBit r=false:=by
    by_contra h1;have ht:b.s0.testBit r=true:=by cases h2:b.s0.testBit r<;>simp_all
    have i:(b4 ws).testBit r=true:=by
     rw[m3,l9,bz];exact ⟨b,hb,ht⟩
    rw[i] at d;cases d
   rw[ha'.hs0,ha'.hs1,ar,ay] at m;rw[hb'.hs0,hb'.hs1,ar,ay] at l
   cases f<;>simp only[ae,↓reduceIte,h9,i7,ar,au] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma Yv {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:d6 M d e a) (hb:d6 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   land g (xor g h)).testBit r=true->a.s0.testBit r=true\/b.s0.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs0,ha.hs1,hb.hs0,hb.hs1,
   h9,i7,r6,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma Yw {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:d6 M d e a) (hb:d6 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   xor g h).testBit r=true->a.s1.testBit r=true\/b.s1.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs1,hb.hs1,
   h9,i7,r6,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma R0 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d)) (h:w ∈ e4 e f d):w ∈ ws:=by
 rw[g];unfold e4 at h;simp only[bp,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma P8 {M:ℕ} {d f:W (ℕ×ℕ)} {guard:ℕ} {ws i j h:W J} {a b k:J} {isOr:ac}
  (l:∀ w ∈ ws,d6 M d f w) (g:ws=i.reverse++a::(j.reverse++b::h))
  (hk:k=a\/k=b)
  (o:c8 false (d8 guard isOr a b::k::e4 i j h)=2^d.length - 1) :
  b4 ws=2^d.length - 1:=by
 rw[m3];have ha:d6 M d f a:=l a (g ▸ by simp)
 have hb:d6 M d f b:=l b (g ▸ by simp)
 apply aw;intro r;rw[ax,l9]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz]
   have n:(c8 false (d8 guard isOr a b::k::e4 i j h)).testBit r=true:=by
    rw[o,ax];simp[hr]
   rw[l9,bz] at n;rcases n with ⟨w,m,e⟩;simp only[aN] at m;rcases m with rfl | rfl | p
   . rcases Yv ha hb isOr r e with ha' | hb'
     . exact ⟨a,g ▸ by simp,ha'⟩
     . exact ⟨b,g ▸ by simp,hb'⟩
   . rcases hk with rfl | rfl
     . exact ⟨w,g ▸ by simp,e⟩
     . exact ⟨w,g ▸ by simp,e⟩
   . exact ⟨w,R0 g p,e⟩
 . simp only[hr,decide_false,List.any_eq_false];intro w hw;change ¬ w.s0.testBit r=true;rw[m9 (l w hw)];simp[hr]
lemma Wr (ws:W J) (r:ℕ) :
  (d9 ws).testBit r=true <->
   ∃ l1 w1 l2 w2 l3,ws=l1++w1::l2++w2::l3/\w1.s1.testBit r=true/\w2.s1.testBit r=true:=by
 induction ws with
 | nil =>
  simp only[d9,cp,ae,false_iff,not_exists];intro l1 w1 l2 w2 l3 ⟨h,_⟩;cases l1<;>cases h
 | cons w tl ih =>
  simp only[d9,au,ar,af,ah,Z8,bz,ih];constructor
  . rintro (⟨hw,⟨w2,f,e⟩⟩ | ⟨l1,w1,l2,w2,l3,g,h1,h2⟩)
    . obtain ⟨l2,l3,rfl⟩:=List.append_of_mem f;exact ⟨[],w,l2,w2,l3,by simp,hw,e⟩
    . exact ⟨w::l1,w1,l2,w2,l3,by simp[g],h1,h2⟩
  . rintro ⟨l1,w1,l2,w2,l3,d,h1,h2⟩
    cases l1 with
    | nil =>
     simp only[cq] at d;rcases d with ⟨rfl,rfl⟩;left;exact ⟨h1,⟨w2,by simp,h2⟩⟩
    | cons x l1' =>
     simp only[ci,List.cons.injEq] at d;rcases d with ⟨rfl,rfl⟩;right;exact ⟨l1',w1,l2,w2,l3,rfl,h1,h2⟩
lemma E5 {M:ℕ} {e q:W (ℕ×ℕ)} {n:ℕ}
  {ws k l d:W J} {a b i w:J} {p:ac}
  (zt:(ws.map J.tt).Nodup) (zh:∀ u ∈ ws,d6 M e q u)
  (z:ws=k.reverse++a::(l.reverse++b::d))
  (zj:i=a\/i=b) (t:w ∈ e4 k l d)
  (v:m5 ((2^e.length - 1)^^^d9 ws) w=false) :
  l5 (2^e.length - 1) (d8 n p a b::i::e4 k l d)=false:=by
 set o:=2^e.length - 1
 have ha:d6 M e q a:=zh a (z ▸ by simp)
 have hb:d6 M e q b:=zh b (z ▸ by simp)
 have zc:w ∈ ws:=R0 z t;have s:d6 M e q w:=zh w zc
 have j:(a::b::e4 k l d).map J.tt |>.Nodup:=by
  have hp:List.Perm (a::b::e4 k l d) ws:=by
   rw[z];unfold e4;have h1:List.Perm (k.reverse++a::(l.reverse++b::d)) (a::(k.reverse++(l.reverse++b::d))):=List.perm_middle
   have h2:List.Perm (k.reverse++(l.reverse++b::d)) (b::(k.reverse++(l.reverse++d))):=by
    rw[<- bd];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map J.tt).nodup_iff.mpr zt
 have zo:w.tt≠a.tt:=fun zk=>(bf.mp j).1 (zk ▸ az.mpr ⟨w,ch _ t,rfl⟩);have zn:w.tt≠b.tt:=fun zk=>(bf.mp (bf.mp j).2).1 (zk ▸ az.mpr ⟨w,t,rfl⟩);have z1:(e4 k l d).map J.tt |>.Nodup:=(bf.mp (bf.mp j).2).2
 set g:=d8 n p a b::i::e4 k l d
 have za:∀ r,w.s1.testBit r=true->(d9 ws).testBit r=false->(d9 g).testBit r=false:=by
  intro r z2 zi;by_contra htrue;have ht:(d9 g).testBit r=true:=by cases h:(d9 g).testBit r<;>simp_all
  rw[Wr] at ht;have x:∀ u ∈ ws,u.s1.testBit r=true->u=w:=fun u hu zq=>J1 ws r zi u hu w zc zq z2;have ha0:a.s1.testBit r=false:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x a (z ▸ by simp) h)).symm zo
  have hb0:b.s1.testBit r=false:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x b (z ▸ by simp) h)).symm zn
  have zl:(d8 n p a b).s1.testBit r=false:=by
   cases h:(d8 n p a b).s1.testBit r with
   | false=>rfl
   | true=>rcases Yw ha hb p r h with ha' | hb'<;>simp_all
  have zw:i.s1.testBit r=false:=by rcases zj with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,y,zd,zr⟩
  have ze:∃ l1',l1=d8 n p a b::i::l1':=by
   cases l1 with
   | nil=>simp only[g,cq] at y;rw[<- (List.cons.inj y).1,zl] at zd;cases zd
   | cons x1 l1a =>
    cases l1a with
    | nil=>simp only[g,ci,cq] at y;rw[<- (List.cons.inj (List.cons.inj y).2).1,zw] at zd;cases zd
    | cons x2 l1'=>simp only[g,ci] at y;exact ⟨l1',by rw[(List.cons.inj y).1,(List.cons.inj (List.cons.inj y).2).1]⟩
  rcases ze with ⟨l1',rfl⟩;simp only[g,ci,List.cons.injEq] at y;have z0:e4 k l d=l1'++u1::l2++u2::l3:=y.2.2;have zy:u1=w:=x u1 (R0 z (z0 ▸ by simp)) zd
  have zx:u2=w:=x u2 (R0 z (z0 ▸ by simp)) zr
  subst zy;subst zx;rw[z0] at z1;simp only[bd,List.map_append,bL,List.nodup_append,bf,bp,aN] at z1;exact z1.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have zb:m5 (o^^^d9 g) w=false:=by
  unfold m5 at v ⊢;simp only[Bool.or_eq_false_iff] at v ⊢
  have m:∀ f:ℕ,(∀ r,f.testBit r=true->w.s1.testBit r=true) ->
    beq (land (o^^^d9 ws) f) 0=false->beq (land (o^^^d9 g) f) 0=false:=by
   intro f zu zm;have zs:land (o^^^d9 ws) f≠0:=fun hz=>by rw[beq_eq.mpr hz] at zm;cases zm
   by_contra htr;have hz':land (o^^^d9 g) f=0:=beq_eq.mp (by cases h:beq (land (o^^^d9 g) f) 0<;>simp_all);apply zs;apply aw;intro r;rw[cp,h9,ar]
   cases hm:f.testBit r
   . simp
   . simp only[ap];have z2:=zu r hm;have zv:r < e.length:=by have hs:=m6 s r;rw[z2] at hs;by_contra hge;simp[hge] at hs
     have zg:o.testBit r=true:=by simp[o,zv]
     have h0':((o^^^d9 g)&&&f).testBit r=false:=by rw[<- h9,hz',cp]
     rw[ar,hm,ap,ay,zg] at h0'
     cases hd:(d9 ws).testBit r
     . rw[za r z2 hd] at h0';cases h0'
     . rw[ay,zg,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) v.1,m w.a0 (fun r hr=>?_) v.2⟩
  . rw[s.hs0,ar,ah] at hr;exact hr.2
  . rw[s.ha0,s.hs0,ay,ar] at hr
    cases zp:w.s1.testBit r<;>simp[zp] at hr;rfl
 rw[K2]
 have zf:g.all (m5 (o^^^d9 g))=false:=by
  rw[List.all_eq_false];exact ⟨w,ch _ (ch _ t),by simp[zb]⟩
 simp[zf]
lemma F0 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d))
  (hw:w ∈ ws) (j:w.tt≠a.tt) (i:w.tt≠b.tt):w ∈ e4 e f d:=by
 rw[g] at hw;unfold e4;simp only[bp,aN] at hw ⊢;rcases hw with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl j
 . exact inr (inl h)
 . exact absurd rfl i
 . exact inr (inr h)
lemma Ec {ws:W J} (d:(ws.map J.tt).Nodup)
  {x y:J} (hx:x ∈ ws) (hy:y ∈ ws) (e:x.tt=y.tt):x=y:=by
 induction ws with
 | nil=>cases hx
 | cons z zs ih =>
  simp only[bL,bf,az] at d;rcases aN.mp hx with rfl | hx'<;>rcases aN.mp hy with rfl | hy'
  . rfl
  . exact absurd ⟨y,hy',e.symm⟩ d.1
  . exact absurd ⟨x,hx',e⟩ d.1
  . exact ih d.2 hx' hy'
lemma Xy {ws l n j:W J} {a b u1 u2:J}
  (g:(ws.map J.tt).Nodup) (h:ws=l.reverse++a::(n.reverse++b::j))
  (P:J->ac) (hf:ws.filter P=[u1,u2]) (o:¬ (a.tt=u1.tt/\b.tt=u2.tt)) :
  ∃ w ∈ e4 l n j,P w=true:=by
 have e:u1 ∈ ws.filter P:=by rw[hf];simp
 have d:u2 ∈ ws.filter P:=by rw[hf];simp
 by_cases h1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,F0 h (ca.mp e).1 h1.1 h1.2,(ca.mp e).2⟩
 by_cases h2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,F0 h (ca.mp d).1 h2.1 h2.2,(ca.mp d).2⟩
 exfalso;have f:((ws.filter P).map J.tt).Nodup:=g.sublist (List.filter_sublist.map J.tt);rw[hf] at f;have k:u1.tt≠u2.tt:=by simp only[bL,List.map_nil,bf,List.mem_singleton] at f;exact f.1
 have h1':u1.tt=a.tt\/u1.tt=b.tt:=by by_cases ha:u1.tt=a.tt;exact inl ha;right;by_contra hb;exact h1 ⟨ha,hb⟩
 have h2':u2.tt=a.tt\/u2.tt=b.tt:=by by_cases ha:u2.tt=a.tt;exact inl ha;right;by_contra hb;exact h2 ⟨ha,hb⟩
 rcases h1' with h1a | m<;>rcases h2' with q | h2b
 . exact k (h1a.trans q.symm)
 . exact o ⟨h1a.symm,h2b.symm⟩
 . rw[h] at hf g
   have i:a.tt≠b.tt:=by
    rw[List.map_append,bL,List.map_append,bL] at g;exact fun he=>(bf.mp (List.nodup_append.mp g).2.1).1 (by simp[he])
   have s:P a=true:=by rw[<- Ec g (h ▸ (ca.mp d).1) (by simp) q];exact (ca.mp d).2
   have r:P b=true:=by rw[<- Ec g (h ▸ (ca.mp e).1) (by simp) m];exact (ca.mp e).2
   simp only[List.filter_append,List.filter_cons,s,r,↓reduceIte] at hf
   cases hp:l.reverse.filter P with
   | nil=>rw[hp,cq] at hf;exact i ((List.cons.inj hf).1 ▸ m)
   | cons x xs=>rw[hp,ci] at hf;have p:=congrArg List.length hf;simp at p;omega
 . exact k (m.trans h2b.symm)
lemma Xx {ws k l i:W J} {a b u1 u2 u3:J} {us:W J}
  (m:(ws.map J.tt).Nodup) (j:ws=k.reverse++a::(l.reverse++b::i))
  (P:J->ac) (hf:ws.filter P=u1::u2::u3::us) :
  ∃ w ∈ e4 k l i,P w=true:=by
 have d:((ws.filter P).map J.tt).Nodup:=m.sublist (List.filter_sublist.map J.tt);rw[hf] at d;simp only[bL,bf,aN,not_or] at d;have g:u1 ∈ ws.filter P:=by rw[hf];simp
 have f:u2 ∈ ws.filter P:=by rw[hf];simp
 have e:u3 ∈ ws.filter P:=by rw[hf];simp
 by_cases c1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,F0 j (ca.mp g).1 c1.1 c1.2,(ca.mp g).2⟩
 by_cases c2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,F0 j (ca.mp f).1 c2.1 c2.2,(ca.mp f).2⟩
 by_cases c3:u3.tt≠a.tt/\u3.tt≠b.tt
 . exact ⟨u3,F0 j (ca.mp e).1 c3.1 c3.2,(ca.mp e).2⟩
 exfalso;have e1:u1.tt=a.tt\/u1.tt=b.tt:=by by_cases h:u1.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:u2.tt=a.tt\/u2.tt=b.tt:=by by_cases h:u2.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:u3.tt=a.tt\/u3.tt=b.tt:=by by_cases h:u3.tt=a.tt;exact inl h;right;by_contra h';exact c3 ⟨h,h'⟩
 rcases e1 with h1 | h1<;>rcases e2 with h2 | h2<;>rcases e3 with h3 | h3 <;>
  first | exact d.1.1 (h1.trans h2.symm) | exact d.1.2.1 (h1.trans h3.symm) | exact d.2.1.1 (h2.trans h3.symm)
lemma Za {M:ℕ} {zd n:W (ℕ×ℕ)} (j sz ls pz:ℕ)
  (t:ℕ->ℕ->W J->ac) (ws:W J)
  (ze:(ws.map J.tt).Nodup) (za:∀ w ∈ ws,d6 M zd n w)
  (z0:pz < 64^n.length) (zf:∀ l < n.length,32<=c7 pz l)
  (xk:succ sz=j) :
  (i5 M (2^zd.length - 1) (f8 n.length) true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true ->
   G5 M (2^zd.length - 1) (f8 n.length) (shiftRight (f8 n.length) 5) (b4 ws) ls pz t ws (f5 (fun _=>false) ws)=true:=by
 let e:=f8 n.length;let k:=2^zd.length - 1;let ck (w:J):=beq (land (sub pz w.c) e) e;have x2:ble (sub sz 1) j=true:=ble_eq.mpr (by change sz - 1<=j;omega);have x1:ble sz j=true:=ble_eq.mpr (by omega);have zz:ble (succ sz) j=true:=ble_eq.mpr (by omega);have xc:beq sz j=false:=by cases h:beq sz j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have xb:beq (succ sz) j=true:=beq_eq.mpr xk;have xa:beq (succ (succ sz)) j=false:=by cases h:beq (succ (succ sz)) j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zu:∀ (ck':J->ac) (m:ac) (f:J->J->ac) a b g i d,
   ws=g.reverse++a::(i.reverse++b::d) ->
   ((l5 k (d8 e m a b::a::e4 g i d)=true \/
    l5 k (d8 e m a b::b::e4 g i d)=true)->f a b=true) ->
   (k4 M k e true j sz ls pz ws a b a.s1 b.s1 (lor (c0 g) (c0 i)) (e4 g i d) d m).any (fun s=>t s.ls s.pz s.ws)=true ->
   i1 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   (if m then o6 M k e (shiftRight e 5) pz (beq (b4 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (c0 g) (c0 i)) (c0 d) g i (f5 ck' d) (lor a.tt b.tt)
    else o5 k e (shiftRight e 5) pz (beq (b4 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (c0 g) (c0 i)) (c0 d) g i (f5 ck' d) (land a.tt b.tt))=true:=by
  intro ck' m f a b g i d o zk h;have zn:a ∈ ws:=o ▸ by simp
  have zm:b ∈ ws:=o ▸ by simp
  have q:=za a zn;have p:=za b zm;have z2:a.c < 64^n.length/\∀ l < n.length,c7 a.c l<=1:=⟨(n0 q).1,fun l hl=>((n0 q).2 l hl).1⟩;have z1:b.c < 64^n.length/\∀ l < n.length,c7 b.c l<=1:=⟨(n0 p).1,fun l hl=>((n0 p).2 l hl).1⟩;have hδ_and:=Es ⟨q.ha.1,fun l hl=>(q.ha.2 l hl).1⟩ (S3 p) ⟨p.ha.1,fun l hl=>(p.ha.2 l hl).1⟩ (S3 q);have hδ_or:=Es ⟨q.hb.1,fun l hl=>(q.hb.2 l hl).1⟩ (S3 p) ⟨p.hb.1,fun l hl=>(p.hb.2 l hl).1⟩ (S3 q)
  cases m<;>(
   unfold k4 at h
   simp only[ae,↓reduceIte,x2,x1,zz,xc,xb,xa,
    aj,ak,an,ao,ap,j7] at h
   first
   | (
    cases u:i1 ls a.tt b.tt (land a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n1 (land a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m0,m1,af] at h)
   | (
    cases u:i1 ls a.tt b.tt (lor a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n2 M (lor a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m0,m1,af] at h)
   refine ⟨u,?_⟩;simp only[o5,o6,ae,↓reduceIte];apply g0 z;rw[e8,e8,e8,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j7] at hb;apply g0 hb
     first | unfold K5 | unfold K8
     apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,m4];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ag.mp h2;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zx,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xg:f a b=true:=zk (inl (by simpa[d8] using zg))
     have xm:ck a=true:=by
      first
      | exact P3 z0 zf hδ_and.1 hδ_and.2 z2.1 z2.2 z zx
      | exact P3 z0 zf hδ_or.1 hδ_or.2 z2.1 z2.2 z zx
     apply g0 (by simp[xg,xm]);simp only[<- j7] at hb;apply g0 hb
     first | unfold C0 | unfold C1
     apply g0 zx;simp only[<- j7] at zq;apply g0 zq
     first
     | (have hd:=y9 k (d8 e false a b) a g i (f5 ck' d);simp only[d8,ae,↓reduceIte,m4] at hd;rw[<- hd] at zg)
     | (have hd:=y9 k (d8 e true a b) a g i (f5 ck' d);simp only[d8,↓reduceIte,m4] at hd;rw[<- hd] at zg)
     apply g0 zg;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,m4];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ag.mp h3;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zv,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xg:f a b=true:=zk (inr (by simpa[d8] using zg))
     have xl:ck b=true:=by
      first
      | exact P3 z0 zf hδ_and.1 hδ_and.2 z1.1 z1.2 z zv
      | exact P3 z0 zf hδ_or.1 hδ_or.2 z1.1 z1.2 z zv
     apply g0 (by simp[xg,xl]);simp only[<- j7] at hb;apply g0 hb
     first | unfold C0 | unfold C1
     apply g0 zv;simp only[<- j7] at zq;apply g0 zq
     first
     | (have hd:=y9 k (d8 e false a b) b g i (f5 ck' d);simp only[d8,ae,↓reduceIte,m4] at hd;rw[<- hd] at zg)
     | (have hd:=y9 k (d8 e true a b) b g i (f5 ck' d);simp only[d8,↓reduceIte,m4] at hd;rw[<- hd] at zg)
     apply g0 zg;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,m4];exact hn
   . right;right;right;obtain ⟨zw,h2'⟩:=ag.mp h4;obtain ⟨zl,hn⟩:=ag.mp h2'
     first
     | (have hc:=(P7 (d8 e false a b) a b g i d).symm;simp only[d8,ae,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Eh false za zn zm (beq_eq.mp zl);have zo:beq (b4 ws) k=true:=beq_eq.mpr y;apply g0 zo;unfold Z6;apply g0 zw;rw[y] at zl;apply g0 zl)
     | (have hc:=(P7 (d8 e true a b) a b g i d).symm;simp only[d8,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Eh true za zn zm (beq_eq.mp zl);have zo:beq (b4 ws) k=true:=beq_eq.mpr y;apply g0 zo;unfold Z9;apply g0 zw;rw[y] at zl;apply g0 zl)
     apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,m4];exact hn)
 have r:∀ (ck':J->ac) (f:J->J->ac)
   (fA fO:J->ac->J->ac->ℕ->ℕ->W J->W J->d4->ℕ->ac),
   (∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
    (l5 k (d8 e m a b::a::e4 g i d)=true \/
     l5 k (d8 e m a b::b::e4 g i d)=true)->f a b=true) ->
   (∀ a b zc x g i d tt,o5 k e (shiftRight e 5) pz (beq (b4 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fA a (ck' a) b (ck' b) zc x g i d tt=true) ->
   (∀ a b zc x g i d tt,o6 M k e (shiftRight e 5) pz (beq (b4 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fO a (ck' a) b (ck' b) zc x g i d tt=true) ->
   (i5 M k e true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true ->
   v9 ls fA fO (f5 ck' ws)=true:=by
  intro ck' f fA fO zk xo xn v
  rw[Q5 ck' ls fA fO
   (fun a b zc x _ _ g i d tt=>fA a (ck' a) b (ck' b) zc x g i (f5 ck' (l7 d)) tt)
   (fun a b zc x _ _ g i d tt=>fO a (ck' a) b (ck' b) zc x g i (f5 ck' (l7 d)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j3])
   (fun _ _ _ _ _ _ _=>by simp only[j3]) ws]
  exact Q3 M k e j sz ls pz t ws ze _ _
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' false f a b g i d o (zk false a b g i d o) h;exact ⟨hp,by simpa only[j3,ae,↓reduceIte] using xo a b _ _ g i _ _ (by simpa only[ae,↓reduceIte] using hd)⟩)
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' true f a b g i d o (zk true a b g i d o) h;exact ⟨hp,by simpa only[j3,↓reduceIte] using xn a b _ _ g i _ _ (by simpa only[↓reduceIte] using hd)⟩) v
 intro v;change G5 M k e (shiftRight e 5) (b4 ws) ls pz t ws (f5 (fun _=>false) ws)=true;unfold G5
 cases zb:beq (b4 ws) k
 . rw[u9];simp only[Nat.zero_or,Nat.zero_and,r6];rw[Fi]
   cases hf:ws.filter (fun w=>!m5 (k^^^d9 ws) w) with
   | nil =>
    rw[S1];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,F3];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,F5];exact id) v
   | cons u1 xj =>
    cases xj with
    | nil =>
     have xf:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
       (l5 k (d8 e m a b::a::e4 g i d)=true \/
        l5 k (d8 e m a b::b::e4 g i d)=true)->(beq a.tt u1.tt||beq b.tt u1.tt)=true:=by
      intro m a b g i d o hd;rw[af,beq_eq,beq_eq];by_contra zy;push Not at zy;have zt:u1 ∈ ws.filter (fun w=>!m5 (k^^^d9 ws) w):=by rw[hf];simp
      have zs:=F0 o (ca.mp zt).1 zy.1.symm zy.2.symm;have zr:m5 (k^^^d9 ws) u1=false:=by simpa using (ca.mp zt).2
      rcases hd with hda | zj
      . rw[E5 ze za o (inl rfl) zs zr] at hda;cases hda
      . rw[E5 ze za o (inr rfl) zs zr] at zj;cases zj
     exact r (fun _=>false) (fun a b=>beq a.tt u1.tt||beq b.tt u1.tt) _ _ xf
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,F3,B6];all_goals exact id)
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,F5,B7];all_goals exact id) v
    | cons u2 xi =>
     cases xi with
     | nil =>
      have xe:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (l5 k (d8 e m a b::a::e4 g i d)=true \/
         l5 k (d8 e m a b::b::e4 g i d)=true)->(beq a.tt u1.tt&&beq b.tt u2.tt)=true:=by
       intro m a b g i d o hd;rw[ah,beq_eq,beq_eq];by_contra xh;obtain ⟨w,zi,zp⟩:=Xy ze o (fun w=>!m5 (k^^^d9 ws) w) hf xh;have zh:m5 (k^^^d9 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[E5 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[E5 ze za o (inr rfl) zi zh] at zj;cases zj
      exact r (fun _=>false) (fun a b=>beq a.tt u1.tt&&beq b.tt u2.tt) _ _ xe
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,F3,B6];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,F5,B7];all_goals exact id) v
     | cons u3 tl3 =>
      have xd:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (l5 k (d8 e m a b::a::e4 g i d)=true \/
         l5 k (d8 e m a b::b::e4 g i d)=true)->false=true:=by
       intro m a b g i d o hd;obtain ⟨w,zi,zp⟩:=Xx ze o (fun w=>!m5 (k^^^d9 ws) w) hf;have zh:m5 (k^^^d9 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[E5 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[E5 ze za o (inr rfl) zi zh] at zj;cases zj
      rw[Er];exact r (fun _=>false) (fun _ _=>false) _ _ xd (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,B6];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,B7];exact id) v
 . rw[S1];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) v
lemma Yz {M:ℕ} {n za:W (ℕ×ℕ)} (guard d ls pz:ℕ)
  (m:ℕ->ℕ->W J->ac) (ws:W J)
  (ze:(ws.map J.tt).Nodup) (z0:∀ w ∈ ws,d6 M n za w) :
  (i5 M (2^n.length - 1) guard true d d ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true ->
   L6 M (2^n.length - 1) guard (shiftRight guard 5) (b4 ws) ls pz m ws (f5 (fun _=>false) ws)=true:=by
 set l:=2^n.length - 1
 have v:ble (sub d 1) d=true:=ble_eq.mpr (by change d - 1<=d;omega);have u:ble d d=true:=ble_eq.mpr (le_refl _);have t:ble (succ d) d=false:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have y:beq d d=true:=beq_eq.mpr rfl;have x:beq (succ d) d=false:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 intro r;unfold L6
 cases z1:beq (b4 ws) l
 . rw[Q5 (fun _=>false) ls _ _
    (fun a b z2 q _ _ i j f tt=>J3 l guard (shiftRight guard 5) pz m ws a b z2 q i j (f5 (fun _=>false) (l7 f)) tt)
    (fun a b z2 q _ _ i j f tt=>J5 M l guard (shiftRight guard 5) pz m ws a b z2 q i j (f5 (fun _=>false) (l7 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j3])
    (fun _ _ _ _ _ _ _=>by simp only[j3]) ws]
   refine Q3 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f z h;unfold k4 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j7] at h
    first
    | (
     cases e:i1 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n1 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m0,m1,af,bq] at h)
    | (
     cases e:i1 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n2 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m0,m1,af,bq] at h)
    refine ⟨rfl,?_⟩
    first | unfold J3 | unfold J5
    simp only[j3];rcases h with (h1 | h2) | h3
    . obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j7] at hb;apply g0 hb;apply g0 g;simp only[<- j7] at o;rw[<- e8] at o;apply g0 o
      first
      | (have hd:=P2 l (d8 guard false a b) i j (f5 (fun _=>false) f);simp only[d8,ae,↓reduceIte,m4] at hd;rw[<- hd] at p)
      | (have hd:=P2 l (d8 guard true a b) i j (f5 (fun _=>false) f);simp only[d8,↓reduceIte,m4] at hd;rw[<- hd] at p)
      apply g0 p;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,m4];exact hn
    . exfalso;obtain ⟨_,h2'⟩:=ag.mp h2;obtain ⟨k,_⟩:=ag.mp h2'
      have zb:b4 ws=l:=by
       first
       | exact P8 z0 z (inl rfl) (isOr:=false) (guard:=guard) (beq_eq.mp (by simpa[d8] using k))
       | exact P8 z0 z (inl rfl) (isOr:=true) (guard:=guard) (beq_eq.mp (by simpa[d8] using k))
      rw[beq_eq.mpr zb] at z1;cases z1
    . exfalso;obtain ⟨_,h3'⟩:=ag.mp h3;obtain ⟨k,_⟩:=ag.mp h3'
      have zb:b4 ws=l:=by
       first
       | exact P8 z0 z (inr rfl) (isOr:=false) (guard:=guard) (beq_eq.mp (by simpa[d8] using k))
       | exact P8 z0 z (inr rfl) (isOr:=true) (guard:=guard) (beq_eq.mp (by simpa[d8] using k))
      rw[beq_eq.mpr zb] at z1;cases z1)
 . rw[S6];unfold Ag;refine Q3 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f _ h;unfold k4 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j7] at h
    first
    | (
     cases e:i1 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n1 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m0,m1,af,bq] at h)
    | (
     cases e:i1 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n2 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m0,m1,af,bq] at h)
    refine ⟨rfl,?_⟩;dsimp only;apply g0 g;rw[e8,af];rcases h with (h1 | h2) | h3
    . left;obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j7] at hb;apply g0 hb;simp only[<- j7] at o;rw[<- e8] at o;apply g0 o
      first
      | (have hd:=Q1 l (d8 guard false a b) i j (f4 f);simp only[d8,ae,↓reduceIte,j3] at hd;rw[<- hd] at p)
      | (have hd:=Q1 l (d8 guard true a b) i j (f4 f);simp only[d8,↓reduceIte,j3] at hd;rw[<- hd] at p)
      apply g0 p;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,j3];exact hn
    . right;rw[e8,af];left;obtain ⟨zd,h2'⟩:=ag.mp h2;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(z3 (d8 guard false a b) a i j f).symm;simp only[d8,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(z3 (d8 guard true a b) a i j f).symm;simp only[d8,↓reduceIte] at hc;rw[<- hc] at k)
      apply g0 k;apply g0 zd;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,j3];exact hn
    . right;rw[e8,af];right;obtain ⟨zc,h2'⟩:=ag.mp h3;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(z3 (d8 guard false a b) b i j f).symm;simp only[d8,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(z3 (d8 guard true a b) b i j f).symm;simp only[d8,↓reduceIte] at hc;rw[<- hc] at k)
      apply g0 k;apply g0 zc;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,j3];exact hn)
lemma Zb (i o e d sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (z0:(ws.map J.tt).Nodup) (hsz:succ sz < d) :
  (i5 i o e true d sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true ->
   L8 i o e (shiftRight e 5) ls pz (beq (succ (succ sz)) d) l ws (f4 ws)=true:=by
 have v:ble (sub sz 1) d=true:=ble_eq.mpr (by change sz - 1<=d;omega);have u:ble sz d=true:=ble_eq.mpr (by omega);have t:ble (succ sz) d=true:=ble_eq.mpr (by omega);have x:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have w:beq (succ sz) d=false:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have p:∀ (m:ac) a b j k g,
   ws=j.reverse++a::(k.reverse++b::g) ->
   (k4 i o e true d sz ls pz ws a b a.s1 b.s1 (lor (c0 j) (c0 k)) (e4 j k g) g m).any (fun s=>l s.ls s.pz s.ws)=true ->
   i1 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   z7 i o e d sz pz l ws m a b j k g=true:=by
  intro m a b j k g _ h
  cases m<;>(
   unfold k4 at h
   simp only[ae,↓reduceIte,v,u,t,x,w,
    aj,ak,an,ao,ap,j7] at h
   first
   | (
    cases f:i1 ls a.tt b.tt (land a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n1 (land a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m0,m1,af] at h)
   | (
    cases f:i1 ls a.tt b.tt (lor a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n2 i (lor a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m0,m1,af] at h)
   refine ⟨f,?_⟩;simp only[z7,ae,↓reduceIte];rw[f3];apply g0 n;rw[f3,f3,f3,f3,e8,e8,e8,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j7] at hb;apply g0 hb;apply g0 hf;rw[f3,f3]
     (first | unfold j0 | unfold j1);simp only[k6,j3];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ag.mp h2;obtain ⟨z,hb⟩:=ag.mp h1';simp only[<- j7] at hb;apply g0 hb;rw[f3];apply g0 z;apply g0 hf;rw[f3,f3]
     (first | unfold j0 | unfold j1);simp only[k6,j3];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ag.mp h3;obtain ⟨y,hb⟩:=ag.mp h1';simp only[<- j7] at hb;apply g0 hb;rw[f3];apply g0 y;apply g0 hf;rw[f3,f3]
     (first | unfold j0 | unfold j1);simp only[k6,j3];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=ag.mp h4;rw[f3];apply g0 r;apply g0 hf;rw[f3,f3]
     (first | unfold j0 | unfold j1);simp only[k6,j3]
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h2' ⊢;exact h2'
     . simp only[hc,↓reduceIte] at h2' ⊢;obtain ⟨z1,hn⟩:=ag.mp h2';exact g0 z1 hn)
 unfold L8
 exact Q3 i o e d sz ls pz l ws z0 _ _
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p false a b j k g q h;exact ⟨hp,by simpa only[z7,f3,ae,↓reduceIte] using hd⟩)
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p true a b j k g q h;exact ⟨hp,by simpa only[z7,f3,↓reduceIte] using hd⟩)
lemma Yu {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (f k:ℕ) (nb:ac) (st0:h7)
  (p:(st0.ws.map J.tt).Nodup) (g:∀ w ∈ st0.ws,d6 M pairs lanes w)
  (n:st0.pz < 64^lanes.length) (r:∀ l < lanes.length,32<=c7 st0.pz l)
  (t:st0.ws.length<=k+4) :
  (v3 target st0.ws||(p0 M (2^pairs.length - 1) (f8 lanes.length) (k+2) (nb,st0)).any
   (fun q=>j8 M target f (2^pairs.length - 1) (f8 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   j8 M target f (2^pairs.length - 1) (f8 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have o:ble (g7 st0.ws) (succ (succ (k+2)))=true:=by
  rw[w4];exact ble_eq.mpr t
 cases nb
 . unfold j8 p0;simp only[ae,↓reduceIte,aj,an,Q4];unfold S2;simp only[g3,A4,S5,m3,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases hc:beq (c8 false st0.ws) (2^pairs.length - 1)
     . simp[hc] at d
     . simp only[hc,↓reduceIte,List.any_map,bs,ae] at d ⊢
       cases m:beq (g7 st0.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ae]
         have y:g7 st0.ws<=succ (k+2):=by
          rw[w4] at m ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at m;cases m
          omega
         rw[Fb M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) (g7 st0.ws) st0.ls st0.pz _ st0.ws y];exact d
       . simp only[↓reduceIte];rw[beq_eq.mp m] at d;rw[Q8 M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
 . unfold j8 p0;simp only[↓reduceIte,ai,ao,Q4];unfold S7;simp only[g3,A4,S5,S6,Fh,m3,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases e:beq (g7 st0.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ae,aq,List.any_map,bs,af] at d ⊢;have s:g7 st0.ws≠k+4:=fun he=>by rw[beq_eq.mpr he] at e;cases e
       rw[w4] at s
       cases j:beq (g7 st0.ws) (succ (k+2))
       . simp only[↓reduceIte,ae];have hne0:st0.ws.length≠k+3:=fun he=>by rw[w4,beq_eq.mpr he] at j;cases j
         cases i:beq (succ (g7 st0.ws)) (succ (k+2))
         . simp only[↓reduceIte,ae,af];have hne1:succ st0.ws.length≠k+3:=fun he=>by rw[w4,beq_eq.mpr he] at i;cases i
           have x:succ (g7 st0.ws) < succ (k+2):=by rw[w4];omega
           rcases d with hb | hu
           . left;exact Zb M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) (g7 st0.ws) st0.ls st0.pz _ st0.ws p x hb
           . right;rw[<- m3];exact X9 (f8 lanes.length) (succ (k+2)) (g7 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[w4];omega) (ble_eq.mpr (by rw[w4];omega)).symm st0.ws [] rfl hu
         . simp only[↓reduceIte,af];have u:succ (g7 st0.ws)=succ (k+2):=beq_eq.mp i;rcases d with hb | hu
           . left;rw[<- m3];exact Za (succ (k+2)) (g7 st0.ws) st0.ls st0.pz _ st0.ws p g n r u hb
           . right;rw[<- m3];exact X9 (f8 lanes.length) (succ (k+2)) (g7 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[w4];omega) (ble_eq.mpr (by rw[w4];omega)).symm st0.ws [] rfl hu
       . simp only[↓reduceIte,af];have v:g7 st0.ws=succ (k+2):=beq_eq.mp j;rcases d with hb | hu
         . left;rw[v] at hb;rw[<- m3];exact Yz (f8 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws p g hb
         . right
           have z0:false=ble (succ (g7 st0.ws)) (succ (k+2)):=by
            cases z:ble (succ (g7 st0.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp z;omega
           rw[<- m3];exact X9 (f8 lanes.length) (succ (k+2)) (g7 st0.ws) st0.ls st0.pz false _ st0.ws g (by omega) z0 st0.ws [] rfl hu
     . simp only[e,↓reduceIte] at d ⊢
       cases hc:beq (c8 false st0.ws) (2^pairs.length - 1)
       . simp[hc] at d
       . simp only[hc,↓reduceIte,List.any_map,bs,ae] at d ⊢;rw[beq_eq.mp e] at d;rw[Q8 M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
lemma Zq {M y:ℕ} {xh:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ n,M.testBit pq.1=true/\y.testBit pq.1=true /\
            M.testBit pq.2=true/\y.testBit pq.2=false)
  (xn:∀ p ∈ f,p.1&&&M=p.1/\y&&&p.1≠0/\y&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e7 p.1) (g2 p.1) (y&&&p.1) (p.2 - 1) 1 (xh p.1))
  {k ls pz:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (yf:(ws.map J.tt).Nodup) (yb:∀ w ∈ ws,d6 M n f w)
  (xx:q6 xh f (k+3) nb.toNat pz ws)
  (ue:n3 (e7 M) (g2 M) y nb.toNat ls zs (ws.map J.tt).toFinset)
  (va:zs.length<=k+3) (vl:ws.map J.tt≠[y]) :
  ∃ (c:h7) (nb':ac),
   (if !nb||beq ws.length (k+4) then
     c8 false ws=2^n.length - 1/\nb'=false /\
     c ∈ i5 M (2^n.length - 1) (f8 f.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ i5 M (2^n.length - 1) (f8 f.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ v5 M (2^n.length - 1) (f8 f.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d6 M n f w) /\
    q6 xh f (k+2) nb'.toNat c.pz c.ws /\
    n3 (e7 M) (g2 M) y nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have uz:=n8 ue
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=Q0 yf ue;exact absurd (by simp[hx]) vl
 | cons z zs' =>
  let z0:=2^n.length - 1;let gd:=f8 f.length
  have xv:∀ l < f.length,32<=c7 pz l :=
   (u6 f.length pz xx.1).mp (E9 xn yf yb xx uz va)
  have hle':zs'.length<=k+2:=by simp only[bg] at va;omega
  have x2:∀ (nu_c:ℕ) (g:ad ℕ) (zx:i9 (e7 M) (g2 M) y nu_c zs' (insert z g))
    (chkT chkS:ac) (cls zi:ℕ) (m:W J),
    (m.map J.tt).Nodup->(∀ w ∈ m,d6 M n f w) ->
    (m.map J.tt).toFinset=insert z g ->
    (chkT=true->m.length=k+3)->(chkS=true->m.length=k+2) ->
    ⟨cls,zi,m⟩ ∈ A5 z0 chkT chkS cls zi m:=by
   intro nu_c g zx chkT chkS cls zi m hnc u zh hT hS;unfold A5;cases chkT
   . simp only[ae,↓reduceIte]
     cases chkS
     . simp
     . have hd:=X8 hp hnc u (zh ▸ zx) hle' (hS rfl);simp[hd,z0]
   . have h0:=B8 hp hnc u (zh ▸ zx) hle' (hT rfl);simp[h0,z0]
  rcases ue with ⟨s',⟨⟨A,g,⟨a_tt,b_tt,ut,rfl,hz⟩,y1,xo,hs,rfl⟩,zl⟩ |
            ⟨vi,⟨A,g,⟨a_tt,rfl,hz⟩,y1,xo,hs,rfl⟩,zl⟩⟩
  . have zx:=n8 zl;have xr:z ∉ g:=fun hm=>xo (hs ▸ bw _ hm);have xj:=o3 zx;rw[bv xr] at xj;have ya:a_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));have us:b_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨wa,yo,rfl⟩:=az.mp ya;obtain ⟨wb,yn,rfl⟩:=az.mp us;have uv:wa≠wb:=fun he=>ut (congrArg J.tt he)
    have go:∀ {d:ac} {nu_out:ℕ} {a b:J} {l0 l1 t:W J},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::t))) ->
      (ws.map J.tt).toFinset=({a.tt,b.tt}:ad ℕ) ∪ g ->
      z ∈ e7 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      n3 (e7 M) (g2 M) y nu_out z zs' (insert z g) ->
      (∀ m:W J,(m.map J.tt).Nodup->(∀ w ∈ m,d6 M n f w) ->
       (m.map J.tt).toFinset=insert z g->c8 d m=z0) ->
      ∃ c ∈ i5 M z0 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d6 M n f w) /\
        q6 xh f (k+2) nu_out c.pz c.ws /\
        n3 (e7 M) (g2 M) y nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 t uo xi ua hz' ud xf ur;have q:=n8 xf;let r:=l0++l1++t
     have ze:ws.Perm (a::b::r):=by
      rw[xi];have p1:(l0++(a::(l1++(b::t)))).Perm (a::(l0++(l1++(b::t)))):=List.perm_middle
      have p2:(l0++(l1++(b::t))).Perm (b::(l0++l1++t)):=by
       simpa[bd] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=t))
      exact p1.trans (p2.cons a)
     have xg:((a::b::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp yf;have xm:a.tt ∉ r.map J.tt:=fun hm=>(bf.mp xg).1 (ch _ hm);have yl:b.tt ∉ r.map J.tt:=(bf.mp (bf.mp xg).2).1;have xd:(r.map J.tt).Nodup:=(bf.mp (bf.mp xg).2).2;have hab':a.tt≠b.tt:=fun he=>(bf.mp xg).1 (by simp[he]);have ul:ws.length=r.length+2:=by simpa using ze.length_eq
     have zg:d6 M n f a:=yb a (ze.mem_iff.mpr (by simp));have xc:d6 M n f b:=yb b (ze.mem_iff.mpr (by simp));have xb:∀ w ∈ r,d6 M n f w:=fun w hw=>yb w (ze.mem_iff.mpr (by simp[hw]));have z2:=bi.mp hz'
     have uq:t7 M z ws=true :=
      Ff z2.2.1 z2.2.2 (fun hm=>xo (aF.mpr hm))
     have un:i1 ls a.tt b.tt z=true:=bC ls a.tt b.tt z ud
     have ux:∃ e:ac,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bh,bj] at z2;rcases z2.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zw⟩:=ux;let ys:=if e then a.lo|||b.lo else a.lo&&&b.lo;let yx:=if e then a.hi|||b.hi else a.hi&&&b.hi;let ye:=ys^^^yx;let yr:=ys&&&ye;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let vd:=ye^^^yr;let znc:=n4 f.length^^^zc;let nw:J:=⟨z,ys,yx,yr,ye,vd,za,zb,zc,znc⟩
     have zr:d6 M n f nw:=by
      cases e<;>simp only[↓reduceIte,ae] at zw ys yx ye yr za zb zc nw ⊢
      . subst zw;exact bE zg xc
      . subst zw;exact bN zg xc
     have zy:∀ v,v ∈ r.map J.tt<->v ∈ g/\v≠a.tt/\v≠b.tt:=by
      intro v
      have yk:(ws.map J.tt).toFinset=insert a.tt (insert b.tt (r.map J.tt).toFinset):=by
       ext x;simp[(ze.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map J.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ad ℕ) ∪ g:=by
       rw[<- yk,<- ua]
      simp only[bh,Finset.mem_union,bj,aF] at he;constructor
      . intro hv;have h1:v≠a.tt:=fun h=>xm (h ▸ hv);have h2:v≠b.tt:=fun h=>yl (h ▸ hv);rcases he.mp (inr (inr hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩;rcases he.mpr (inr hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let o:ac:=decide (a.tt ∈ g);let zu:ac:=decide (b.tt ∈ g);let zd:=(pz+(a.c&&&b.c)) - nw.c;have yg:=Wx (nw:=nw) e zg xc zw rfl hz' ze (Xz xx uo) xv o zu;have zm:=yg.1;have zn:=yg.2.1
     have ym:∃ m zi,
       m=(match o,zu with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       zi=(match o,zu with | false,false=>zd | true,false=>zd - a.c | false,true=>zd - b.c | true,true=>(zd - a.c) - b.c) /\
       (m.map J.tt).Nodup/\(∀ w ∈ m,d6 M n f w) /\
       (m.map J.tt).toFinset=insert z g/\m.length<=k+3:=by
      have xa:z ∉ r.map J.tt:=fun hm=>xr (zy z |>.mp hm).1;have xy:z≠a.tt:=fun he=>xo (ua ▸ by simp[he])
      have u1:z≠b.tt:=fun he=>xo (ua ▸ by simp[he])
      cases x1:o<;>cases yu:zu
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        have hb':b.tt ∉ g:=by simpa[zu] using yu
        have z1:((nw::r).map J.tt).Nodup:=bf.mpr ⟨xa,xd⟩
        have zp:((nw::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hv
         . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have s:(nw::r).length<=k+3:=by
         rw[<- cb J.tt,<- bR z1,zp,bv xr];omega
        exact ⟨nw::r,zd,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;exact xb w hw,zp,s⟩
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        have hb':b.tt ∈ g:=by simpa[zu] using yu
        have z1:((nw::b::r).map J.tt).Nodup :=
         bf.mpr ⟨by simp[nw,u1,xa],bf.mpr ⟨yl,xd⟩⟩
        have zp:((nw::b::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h2:v=b.tt
           . exact inr (inl h2)
           . exact inr (inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have s:(nw::b::r).length<=k+3:=by
         rw[<- cb J.tt,<- bR z1,zp,bv xr];omega
        exact ⟨nw::b::r,zd - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact xc;exact xb w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using x1
        have hb':b.tt ∉ g:=by simpa[zu] using yu
        have z1:((nw::a::r).map J.tt).Nodup :=
         bf.mpr ⟨by simp[nw,xy,xa],bf.mpr ⟨xm,xd⟩⟩
        have zp:((nw::a::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . exact inr (inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have s:(nw::a::r).length<=k+3:=by
         rw[<- cb J.tt,<- bR z1,zp,bv xr];omega
        exact ⟨nw::a::r,zd - a.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact xb w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using x1
        have hb':b.tt ∈ g:=by simpa[zu] using yu
        have z1:((nw::a::b::r).map J.tt).Nodup :=
         bf.mpr ⟨by simp[nw,xy,u1,xa],bf.mpr ⟨by simp[hab',xm],bf.mpr ⟨yl,xd⟩⟩⟩
        have zp:((nw::a::b::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . by_cases h2:v=b.tt
             . exact inr (inr (inl h2))
             . exact inr (inr (inr ⟨hv,h1,h2⟩))
        have s:(nw::a::b::r).length<=k+3:=by
         rw[<- cb J.tt,<- bR z1,zp,bv xr];omega
        exact ⟨nw::a::b::r,(zd - a.c) - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;rcases aN.mp hw with rfl | hw;exact xc;exact xb w hw,zp,s⟩
     obtain ⟨m,zi,zv,zq,hnc,u,zh,s⟩:=ym;have hstep_inv':q6 xh f (k+2) nu_out zi m:=by rw[zv,zq];exact zm
     have zf:zi&&&gd=gd:=E9 xn hnc u hstep_inv' (zh ▸ q) hle'
     have xt:zd&&&gd=gd:=by
      rw[u6 f.length zd zn];intro l hl;have yq:=(u6 f.length zi hstep_inv'.1).mp zf l hl
      have hsub_le:c7 zi l<=c7 zd l:=by
       rw[zq];have zt:=n0 zg;have xq:=n0 xc
       have uu:∀ j < f.length,31<=c7 zd j:=by
        intro j hj;have hq:c7 zd j+c7 nw.c j=c7 pz j+c7 (a.c&&&b.c) j:=(yg.2.2 j hj).2;have:=xv j hj;have:=(n0 zr).2 j hj |>.1;omega
       cases o<;>cases zu
       . exact le_refl _
       . rw[(l8 f.length zd b.c zn xq.1 (fun j hj=>by
          have:=uu j hj;have:=(xq.2 j hj).1;omega)).2 l hl];omega
       . rw[(l8 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=uu j hj;have:=(zt.2 j hj).1;omega)).2 l hl];omega
       . have ub:=l8 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=uu j hj;have:=(zt.2 j hj).1;omega)
         have vg:=l8 f.length (zd - a.c) b.c ub.1 xq.1 (fun j hj=>by
          rw[ub.2 j hj];have:=uu j hj;have:=(zt.2 j hj).1;have:=(xq.2 j hj).1;omega)
         rw[vg.2 l hl,ub.2 l hl];omega
      omega
     have uh:c8 d m=z0:=ur m hnc u zh
     have zz:lor (lor (lor 0 (c8 d l0)) (c8 d l1)) (c8 d t)=c8 d r:=by
      simp[r,z5,bk]
     have uw:⟨z,zi,m⟩ ∈ k4 M z0 gd d (k+3) ws.length ls pz ws a b (e6 d a) (e6 d b)
       (lor (lor 0 (c8 d l0)) (c8 d l1)) r t e:=by
      unfold k4
      have hpor':i1 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simpa[h9,i7,<- zw] using un
      have hfr':(if e then n2 M z ws else n1 z ws)=true:=by
       cases e<;>simp only[↓reduceIte,ae]
       . exact Xc uq
       . exact Xj uq
      have vc:∀ p ∈ f,p.1≠0:=fun p hp h0=>(xn p hp).2.1 (by rw[h0,Nat.and_zero])
      have uc:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=zd:=by
       have h1:=Zn vc zg xc xx.1 xv (fun l hl=>(xx.2 l hl).1) e;simpa[zd,nw,zc,za,zb] using h1
      have yj:beq (land zd gd) gd=true:=beq_eq.mpr xt;simp only[hpor',uc,yj,ai,ae,↓reduceIte]
      have xl:lor (lor (lor (lor 0 (c8 d l0)) (c8 d l1)) (c8 d t)) (if d then ye else yr) =
        e6 d nw|||c8 d r:=by
       rw[zz,i7,bl];cases d<;>rfl
      have y2:(⟨if e then lor a.tt b.tt else land a.tt b.tt,
        if e then lor a.lo b.lo else land a.lo b.lo,
        if e then lor a.hi b.hi else land a.hi b.hi,
        land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),
        xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),
        if e then land a.a b.a else lor a.a b.a,
        if e then lor a.b b.b else land a.b b.b,
        lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),
        xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:J)=nw:=by
       have vf:gd>>>5=n4 f.length:=Ya f.length
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simp[nw,zw,ys,yx,ye,yr,vd,za,zb,zc,znc,vf]
      have uy:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e<;>simp[zw]
      have yy:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e<;>rfl
      have yz:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e<;>rfl
      have yw:lor (lor (lor (lor 0 (c8 d l0)) (c8 d l1)) (c8 d t))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        e6 d nw|||c8 d r:=by
       cases e<;>simpa[ys,yx,ye,yr,h9,i7,r6] using xl
      rw[y2,uy,yw,zz,yz,yy];simp only[hfr',ai,ae,↓reduceIte,bp]
      cases x1:o<;>cases yu:zu<;>simp only[x1,yu] at zv zq
      . subst zv;subst zq;left;left;left;have zo:ble (sub ws.length 1) (k+3)=true:=ble_eq.mpr (by change ws.length - 1<=k+3;simp at s;omega);have zj:beq (e6 d nw|||c8 d r) z0=true:=by simpa[beq_eq,n9] using uh
        have ve:(!(d&&beq ws.length (k+3))||(beq (lor (c8 d r) nw.s0) z0||beq (lor (c8 d r) nw.a0) z0))=true:=by
         cases ui:d&&beq ws.length (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,v2⟩:=ag.mp ui;have hlen0':=beq_eq.mp v2;exact Yn hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,zj,ve,Bool.and_self,↓reduceIte]
        exact x2 nu_out g q false (d&&beq ws.length (k+3)) z zd (nw::r) hnc u zh (by simp)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub zd b.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e6 d nw|||c8 d r) (e6 d b)) z0=true:=by
         rw[beq_eq,i7,<- uh,n9,n9];apply aw;intro i;simp only[au]
         cases (e6 d nw).testBit i<;>cases (c8 d r).testBit i<;>cases (e6 d b).testBit i<;>rfl
        have u2:(!(d&&beq (succ ws.length) (k+3))||A7 z0 (c8 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases ui:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yh⟩:=ag.mp ui;have hlen1':=beq_eq.mp yh;exact Fa hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xe,zj,u2,Bool.or_true,Bool.and_self,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - b.c) (nw::b::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub zd a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e6 d nw|||c8 d r) (e6 d a)) z0=true:=by
         rw[beq_eq,i7,<- uh,n9,n9];apply aw;intro i;simp only[au]
         cases (e6 d nw).testBit i<;>cases (c8 d r).testBit i<;>cases (e6 d a).testBit i<;>rfl
        have u2:(!(d&&beq (succ ws.length) (k+3))||A7 z0 (c8 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases ui:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yh⟩:=ag.mp ui;have hlen1':=beq_eq.mp yh;exact Fa hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xe,zj,u2,Bool.or_true,Bool.and_self,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - a.c) (nw::a::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;right;have zo:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub (sub zd a.c) b.c) gd) gd=true:=beq_eq.mpr zf;simp only[zo,xe,Bool.and_self,↓reduceIte]
        exact x2 nu_out g q (d&&beq (succ ws.length) (k+3)) (d&&beq (succ (succ ws.length)) (k+3)) z ((zd - a.c) - b.c) (nw::a::b::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
     have yt:⟨z,zi,m⟩ ∈ i5 M z0 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have u3:⟨z,zi,m⟩ ∈ i5 M z0 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::t)))) [] 0:=by
       apply Xl l0 [] 0 l1 t ⟨z,zi,m⟩;have vh:e4 (l0.reverse++[]) l1.reverse t=r:=by simp[e4,r]
       rw[vh]
       cases e
       . exact inl uw
       . exact inr uw
      rwa [<- xi] at u3
     exact ⟨⟨z,zi,m⟩,yt,zs',hle',hnc,u,hstep_inv',zh ▸ xf⟩
    have xu:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases y1 with h0 | hm | v1
     . exact inl h0
     . simp only[bh,bj] at hm;rcases hm with h | h
       . exact inr (inl h)
       . exact inr (inr (inl h))
     . exact inr (inr (inr v1))
    by_cases xk:(!nb||beq ws.length (k+4))=true
    . have yd:c8 false ws=z0:=by
       rcases Bool.or_eq_true_iff.mp xk with hnb0 | xz
       . cases nb with
         | false=>exact Y1 hp yb uz
         | true=>simp at hnb0
       . exact B8 hp yf yb uz va (beq_eq.mp xz)
      have zk:n3 (e7 M) (g2 M) y 0 z zs' (insert z g):=by
       rcases Bool.or_eq_true_iff.mp xk with hnb0 | xz
       . cases nb with
         | false=>simpa using zl
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=beq_eq.mp xz
         have hwr:ws.length<=g.card+2:=by
          rw[<- cb J.tt,<- bR yf,hs];have h1:=cf ({wa.tt,wb.tt}:ad ℕ) g;have h2:=ct wa.tt {wb.tt};simp at h2;omega
         have vb:(insert z g).card=zs'.length+1:=by
          rw[bv xr];omega
         exact Xf zl vb
      have xp:∀ (m:W J),(m.map J.tt).Nodup->(∀ w ∈ m,d6 M n f w) ->
        (m.map J.tt).toFinset=insert z g->c8 false m=z0:=fun m _ u zh =>
       Y1 hp u (zh ▸ n8 zk)
      obtain ⟨l0,l1,t,xi | xi⟩:=Ft yo yn uv
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xi hs hz xu zk xp;exact ⟨c,false,by simp[xk,yd,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xi (by rw[hs,Finset.pair_comm]) (Fq M wa.tt wb.tt ▸ hz) (by tauto) zk xp;exact ⟨c,false,by simp[xk,yd,hc,z0,gd],rest_ex⟩
    . have vj:nb=true:=by
       cases nb with
       | false=>simp at xk
       | true=>rfl
      subst vj
      have yc:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact xk (by simp[hb])
      obtain ⟨l0,l1,t,xi | xi⟩:=Ft yo yn uv
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xi hs hz xu zl (fun _ _ u zh=>E7 hp u (zh ▸ zx));exact ⟨c,true,by simp[yc,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xi (by rw[hs,Finset.pair_comm]) (Fq M wa.tt wb.tt ▸ hz) (by tauto) zl (fun _ _ u zh=>E7 hp u (zh ▸ zx));exact ⟨c,true,by simp[yc,hc,z0,gd],rest_ex⟩
  . cases nb with
    | false=>simp at vi
    | true =>
     have zk:n3 (e7 M) (g2 M) y 0 z zs' (insert z g):=by simpa using zl
     have xs:=n8 zk;have xr:z ∉ g:=fun hm=>xo (hs ▸ bw _ hm);have xj:=o3 xs;rw[bv xr] at xj;have ya:a_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨a,uj,rfl⟩:=az.mp ya;have z2:=bi.mp hz;have xw:z=M^^^a.tt:=bj.mp z2.1
     have uk:ws.length<=k+3:=by
      rw[<- cb J.tt,<- bR yf,hs];have:=cf ({a.tt}:ad ℕ) g;rw[cd] at this;omega
     have uq:t7 M z ws=true :=
      Ff z2.2.1 z2.2.2 (fun hm=>xo (aF.mpr hm))
     have um:A6 ls a.tt z=true:=aM ls a.tt z (by
      rcases y1 with h0 | hm | v1
      . exact inl h0
      . exact inr (inl (bj.mp hm))
      . exact inr (inr v1))
     obtain ⟨l0,t,xi⟩:=List.append_of_mem uj;let r:=l0++t;have ze:ws.Perm (a::r):=by rw[xi];exact List.perm_middle
     have yp:((a::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp yf;have xm:a.tt ∉ r.map J.tt:=(bf.mp yp).1;have xd:(r.map J.tt).Nodup:=(bf.mp yp).2;have ul:ws.length=r.length+1:=by simpa using ze.length_eq
     have zg:d6 M n f a:=yb a uj;have xb:∀ w ∈ r,d6 M n f w:=fun w hw=>yb w (ze.mem_iff.mpr (by simp[hw]));let nw:J:=⟨z,z0^^^a.lo,z0^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zr:d6 M n f nw:=by
      subst xw;exact bF (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(xn p h).1) zg
     have zy:∀ v,v ∈ r.map J.tt<->v ∈ g/\v≠a.tt:=by
      intro v
      have yk:(ws.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by
       ext x;simp[(ze.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map J.tt).toFinset<->v ∈ ({a.tt}:ad ℕ) ∪ g:=by rw[<- yk,<- hs]
      simp only[bh,Finset.mem_union,bj,aF] at he;constructor
      . intro hv;have up:v≠a.tt:=fun h=>xm (h ▸ hv);rcases he.mp (inr hv) with h1 | hr
        . exact absurd h1 up
        . exact ⟨hr,up⟩
      . rintro ⟨hv,up⟩;rcases he.mpr (inr hv) with h1 | hr
        . exact absurd h1 up
        . exact hr
     let o:ac:=decide (a.tt ∈ g);have yg:=Xd (nw:=nw) (fun p h=>(xn p h).1) zg xw rfl hz ze xx xv o;have zm:=yg.1;have zn:=yg.2.1;have xa:z ∉ r.map J.tt:=fun hm=>xr (zy z |>.mp hm).1;have xy:z≠a.tt:=fun he=>xo (hs ▸ by simp[he])
     let m:=if o then nw::a::r else nw::r;let zi:=if o then (pz - a.c) - a.c else pz - a.c
     have z1:(m.map J.tt).Nodup:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . exact bf.mpr ⟨xa,xd⟩
      . exact bf.mpr ⟨by simp[nw,xy,xa],bf.mpr ⟨xm,xd⟩⟩
     have u:∀ w ∈ m,d6 M n f w:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;exact xb w hw
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact xb w hw
     have zh:(m.map J.tt).toFinset=insert z g:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
        . rintro (rfl | ⟨hv,_⟩);exact inl rfl;exact inr hv
        . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv)⟩
      . have ha':a.tt ∈ g:=by simpa[o] using x1
        ext v;simp only[bL,List.toFinset_cons,bh,aF,zy,nw];constructor
        . rintro (rfl | rfl | ⟨hv,_⟩);exact inl rfl;exact inr ha';exact inr hv
        . rintro (rfl | hv);exact inl rfl
          by_cases h1:v=a.tt
          . exact inr (inl h1)
          . exact inr (inr ⟨hv,h1⟩)
     have s:m.length<=k+3:=by
      rw[<- cb J.tt,<- bR z1,zh,bv xr];omega
     have zf:zi&&&gd=gd:=E9 xn z1 u zm (zh ▸ xs) hle'
     have xt:(pz - a.c)&&&gd=gd:=by
      rw[u6 f.length (pz - a.c) zn];intro l hl;have yq:=(u6 f.length zi zm.1).mp zf l hl
      cases x1:o<;>simp only[zi,x1,↓reduceIte,ae] at yq
      . exact yq
      . have zt:=n0 zg
        have ub:=l8 f.length (pz - a.c) a.c zn zt.1
         (fun j hj=>by rw[(yg.2.2 j hj).2];have:=xv j hj;have:=(zt.2 j hj).1;omega)
        rw[ub.2 l hl] at yq;omega
     have yi:c8 false m=z0:=Y1 hp u (zh ▸ xs)
     have zz:lor (lor 0 (c8 false l0)) (c8 false t)=c8 false r:=by
      simp[r,z5]
     have vk:⟨z,zi,m⟩ ∈ F6 M z0 gd (k+3) ws.length ls pz ws a (lor 0 (c8 false l0)) r t:=by
      unfold F6;have hpor':A6 ls a.tt (xor M a.tt)=true:=by simpa[r6,<- xw] using um
      have hpz0':beq (land (sub pz a.c) gd) gd=true:=beq_eq.mpr xt;have hfr':t7 M (xor M a.tt) ws=true:=by simpa[r6,<- xw] using uq
      simp only[hpor',ai,ae,↓reduceIte,hpz0',hfr',bp]
      have y2:(⟨xor M a.tt,xor z0 a.lo,xor z0 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw:=by
       simp[nw,xw]
      have xl:lor (lor (lor 0 (c8 false l0)) (c8 false t)) a.a0 =
        e6 false nw|||c8 false r:=by
       rw[zz,i7,bl];rfl
      rw[y2,xl,show xor M a.tt=z from xw.symm]
      cases x1:o<;>simp only[m,zi,x1,↓reduceIte,ae] at z1 u zh s zf yi ⊢
      . left;have zo:ble ws.length (k+3)=true:=ble_eq.mpr uk;have zj:beq (e6 false nw|||c8 false r) z0=true:=by simpa[beq_eq,n9] using yi
        simp[zo,zj]
      . right;have zo:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub (sub pz a.c) a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e6 false nw|||c8 false r) a.s0) z0=true:=by
         rw[beq_eq,i7,<- yi,n9,n9];apply aw;intro i;simp only[au]
         change ((e6 false nw).testBit i||(c8 false r).testBit i||(e6 false a).testBit i) =
             ((e6 false nw).testBit i||((e6 false a).testBit i||(c8 false r).testBit i))
         cases (e6 false nw).testBit i<;>cases (c8 false r).testBit i<;>cases (e6 false a).testBit i<;>rfl
        simp only[zo,xe,zj,Bool.and_self,↓reduceIte,List.mem_singleton];rfl
     have ug:⟨z,zi,m⟩ ∈ v5 M z0 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have u3:⟨z,zi,m⟩ ∈ v5 M z0 gd (k+3) ws.length ls pz ws (l0++(a::t)) [] 0:=by
       apply Ys l0 [] 0 t ⟨z,zi,m⟩;simpa[r] using vk
      rwa [<- xi] at u3
     have uf:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=beq_eq.mp hb;omega
     exact ⟨⟨z,zi,m⟩,false,by simp[uf,ug,z0,gd],zs',hle',z1,u,zm,zh ▸ zk⟩
lemma Ey {M target:ℕ} {avM_fn:ℕ->ad ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)}
  (z:target≠0) (y:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e7 p.1) (g2 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:ac) (ls pz:ℕ) (zs:W ℕ) (ws:W J),
   (ws.map J.tt).Nodup->(∀ w ∈ ws,d6 M pairs lanes w) ->
   q6 avM_fn lanes k nb.toNat pz ws ->
   n3 (e7 M) (g2 M) target nb.toNat ls zs (ws.map J.tt).toFinset ->
   zs.length<=k ->
   j8 M target (M^^^target) (2^pairs.length - 1) (f8 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws e _ _ d f;have z0:zs=[]:=List.eq_nil_of_length_eq_zero (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=Q0 e d
  cases nb<;>simp[j8,v8,Fo,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws e _ _ d f
   cases nb
   . unfold j8 v8;simp only[ae,↓reduceIte];exact Y2 e (n8 d) f
   . unfold j8 v8;simp only[↓reduceIte];exact Y2 e (n8 d) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws e m _ d f
    cases nb
    . unfold j8 v8;simp only[ae,↓reduceIte];exact Ev e (fun w hw=>(m w hw).sub) z y (n8 d) f
    . unfold j8 v8;simp only[↓reduceIte];exact Ev e (fun w hw=>(m w hw).sub) z y (n8 d) f
   | succ k =>
    intro nb ls pz zs ws e m j d f
    have o:ws.length<=k+4:=by
     have hc:=o3 (n8 d);rw[bR e,cb] at hc;omega
    have n:∀ l < lanes.length,32<=c7 pz l :=
     (u6 lanes.length pz j.1).mp (E9 t e m j (n8 d) f)
    apply Yu (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     e m j.1 n o
    rw[af]
    by_cases hg:ws.map J.tt=[target]
    . left;simp[Fo,hg]
    . right;obtain ⟨c,nb',i,zs',hle',hnc,q,h,g⟩:=Zq hp t e m j d f hg;unfold p0;simp only[w4]
      by_cases r:(!nb||beq ws.length (k+4))=true
      . simp only[r,↓reduceIte] at i ⊢;obtain ⟨s,rfl,v⟩:=i;have u:beq (c8 false ws) (2^pairs.length - 1)=true:=beq_eq.mpr s;simp only[u,↓reduceIte,List.any_map,bs,bz];exact ⟨c,v,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
      . simp only[r,ae,↓reduceIte,aq,List.any_map,bs,af,bz] at i ⊢;rcases i with ⟨rfl,v⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,v,ih true c.ls c.pz zs' c.ws hnc q h g hle'⟩
        . right;exact ⟨c,z1,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
def x5 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*x5 tt rest
def x6 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*x6 tt rest
lemma Xr (tt:ℕ) (d:W (ℕ×ℕ)) :
  L1 (x5 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=0):=by
 induction d with
 | nil=>exact ⟨by simp[x5],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold x5;have f:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[o8];simp only[List.getD_cons_zero]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*x5 tt e) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,h9] using he
    | succ l =>
     rw[o7]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*x5 tt e)/64 =
       x5 tt e:=by omega
     rw[hd];simpa[List.getD_cons_succ] using ih.2 l (dc hl)
lemma Xs (tt:ℕ) (d:W (ℕ×ℕ)) :
  L1 (x6 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=(d.getD l (0,0)).1):=by
 induction d with
 | nil=>exact ⟨by simp[x6],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold x6;have f:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[o8];simp only[List.getD_cons_zero]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*x6 tt e) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,h9] using he
    | succ l =>
     rw[o7]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*x6 tt e)/64 =
       x6 tt e:=by omega
     rw[hd];simpa[List.getD_cons_succ] using ih.2 l (dc hl)
lemma K7 {M:ℕ} {h:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (o:∀ w ∈ ws,d6 M h d w) (i:ws.length<=63) :
  f7 ws < 64^d.length /\
  ∀ l < d.length,c7 (f7 ws) l=g8 ws l/\g8 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[f7,g8,S0],by simp[g8]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,d6 M h d x:=fun x hx=>o x (ch _ hx);have ⟨n,g⟩:=ih m (by simp only[bg] at i;omega);have f:=n0 k
  have j:=X7 d.length w.c (f7 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(g l hl).1;have:=(g l hl).2;simp only[bg] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change c7 (w.c+f7 e) l=c7 w.c l+g8 e l /\
   c7 w.c l+g8 e l<=e.length+1
  rw[j.2 l hl,(g l hl).1];have:=(f.2 l hl).1;have:=(g l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i8:ℕ:=36
def c6:ℕ:=68719476735
def g4:ℕ:=19102182053
lemma aJ:c6=2^i8 - 1:=by decide +kernel
lemma z6 (r:ℕ):c6.testBit r=decide (r < i8):=by
 rw[aJ,ax]
def Fu:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def cP (p:Fin 6×Fin 6):W ac:=PEqualNP.Represents.oneEach p.1 p.2
def x9:W (W ac):=Fu.map cP
def a6:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Df (M:ℕ):ad ℕ:=(a6.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def d5 (M k:ℕ):Prop:=¬ k7 (e7 M) (g2 M) (g4&&&M) k 1 (Df M)
def G2 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:J):ac:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (r0 e w.tt)&&beq w.hi (q9 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (x5 w.tt d)&&beq w.b (x6 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (n4 d.length) w.c)
def I2 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=r0 e w
 let hi:=q9 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=x5 w d
 let b:=x6 w d
 let c:=lor a b
 let nc:=xor (n4 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def v0:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then v0 xs d else v0 xs (x::d)
lemma R9 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (h:G2 M e d w=true):d6 M e d w:=by
 unfold G2 at h;simp only[ah,cj,beq_eq,h9,i7,r6] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨f,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw[ha];exact Xr w.tt d
 . rw[hb];exact Xs w.tt d
def step (w:W ac) (g:Gate):W ac:=w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def g5 (J:W (W ac)) (i:ℕ):ℕ:=w6 (J.map fun w=>w.getD i false)
lemma Zh (J:W (W ac)) (i r:ℕ) :
  (J.map fun w=>w.getD i false).getD r false=(J.getD r []).getD i false:=by
 simp only[cw,List.getElem?_map];cases J[r]?<;>simp
lemma v7 (J:W (W ac)) (i r:ℕ) :
  (g5 J i).testBit r=(J.getD r []).getD i false:=by
 rw[g5,Aa,Zh]
lemma Af {J:W (W ac)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by
 simp only[cw,cx h,Option.getD_some];exact cc h
lemma Ae {J:W (W ac)} {r:ℕ} (h:J.length<=r):J.getD r []=[]:=by
 simp[List.getElem?_eq_none h]
lemma Zj {w:W ac} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only[step,cw];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw[List.getElem?_append_left h]
 . rw[List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
lemma Zi {w:W ac} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp[step]
lemma Fm (J:W (W ac)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only[cw,List.getElem?_map]
 by_cases h:r < J.length
 . simp[h]
 . simp[h]
lemma Am {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):g5 (J.map (fun w=>step w g)) i=g5 J i:=by
 apply aw;intro r;rw[v7,v7,Fm]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];rw[Zj (by rw[hl _ (Af h)];exact hi)]
 . simp only[h,↓reduceIte];rw[Ae (cy h)]
lemma Zs {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) {i:ℕ}
  (hi:L<=i):g5 J i=0:=by
 apply aw;intro r;rw[v7,cp]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw[hl _ (Af h)];exact hi)
 . rw[Ae (cy h)];rfl
lemma aT {J:W (W ac)} (hN:J.length=i8) (i r:ℕ) (hr:i8<=r) :
  (g5 J i).testBit r=false:=by
 rw[v7,Ae (by omega)];rfl
lemma Fs {x:ℕ} (hx:∀ r,i8<=r->x.testBit r=false):x&&&c6=x:=by
 apply aw;intro r;rw[ar,z6]
 by_cases h:r < i8<;>simp[h];exact hx r (cy h)
lemma Fv {x:ℕ} (hx:∀ r,i8<=r->x.testBit r=false):x|||c6=c6:=by
 apply aw;intro r;rw[au,z6]
 by_cases h:r < i8<;>simp[h];exact hx r (cy h)
def Aq (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma x7 {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i8) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i8->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i false)) /\
   (i8<=r->z.testBit r=false)) :
  g5 (J.map (fun w=>step w g)) L=z:=by
 apply aw;intro r;rw[v7,Fm]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];have:=Zi (w:=J.getD r []) (g:=g);rw[hl _ (Af h)] at this;rw[this,(hz r).1 (hN ▸ h)]
 . simp only[h,↓reduceIte];rw[(hz r).2 (by omega)];rfl
def Fx:GateOp->ac
 | GateOp.not=>true
 | _=>false
def w3 (gs:W Gate):ℕ:=(gs.filter fun g=>Fx g.op).length
lemma Wu (C:Circuit):w3 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold w3 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op<;>rfl
lemma Zu {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i8) (av:ad ℕ) (d:∀ i,j9 c6 av (g5 J i))
  (g:Gate) (hg:Aq g) :
  ∃ z,(j9 c6 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e7 c6 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ g2 c6 a)) /\
   g5 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨l,n⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at l;simp only at n;have hi:=aT hN;have m:∀ r,i8<=r->c6.testBit r=false:=fun r hr=>by rw[z6];simp;omega
 have hmk':∀ r,r < i8->c6.testBit r=true:=fun r hr=>by rw[z6];simp;omega
 match inputs,n with
 | [],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨c6,inl (inr (inl rfl)),x7 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
  . refine ⟨0,inl (inl rfl),x7 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨c6,inl (inr (inl rfl)),x7 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
 | [i],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g5 J i,inl (d i),x7 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[v7,GateOp.eval],hi i r⟩
  . refine ⟨g5 J i,inl (d i),x7 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[v7,GateOp.eval],hi i r⟩
  . refine ⟨c6^^^g5 J i,?_,x7 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c6^^^g5 J i=0
        . exact inl (inl f)
        . by_cases e:c6^^^g5 J i=c6
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g5 J i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,v7,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g5 J i&&&g5 J j,?_,x7 hl hN _ _ ?_⟩
    . by_cases f:g5 J i&&&g5 J j=0
      . exact inl (inl f)
      . by_cases e:g5 J i&&&g5 J j=c6
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . simp[hi0] at f
          . left;rw[hi1,bo,Fs (hi j)];exact d j
          . rcases d j with hj0 | hj1 | o
            . simp[hj0] at f
            . left;rw[hj1,Fs (hi i)];exact d i
            . by_cases he:g5 J i=g5 J j
              . left;rw[he,cm];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[v7,GateOp.eval],fun hr=>by simp[hi i r hr]⟩
  . refine ⟨g5 J i|||g5 J j,?_,x7 hl hN _ _ ?_⟩
    . by_cases f:g5 J i|||g5 J j=0
      . exact inl (inl f)
      . by_cases e:g5 J i|||g5 J j=c6
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . left;rw[hi0,Nat.zero_or];exact d j
          . rw[hi1,bl,Fv (hi j)] at e;exact absurd rfl e
          . rcases d j with hj0 | hj1 | o
            . left;rw[hj0,cs];exact d i
            . rw[hj1,Fv (hi i)] at e;exact absurd rfl e
            . by_cases he:g5 J i=g5 J j
              . left;rw[he,Nat.or_self];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[v7,GateOp.eval],fun hr=>by simp[hi i r hr,hi j r hr]⟩
  . refine ⟨c6^^^g5 J i,?_,x7 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c6^^^g5 J i=0
        . exact inl (inl f)
        . by_cases e:c6^^^g5 J i=c6
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g5 J i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,v7,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def L2 (gs:W Gate) (J:W (W ac)):W (W ac):=gs.foldl (fun J g=>J.map (fun w=>step w g)) J
lemma aB (gs:W Gate) :
  ∀ J,L2 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp[L2]
 | cons g gs ih=>intro J;show L2 gs (J.map (fun w=>step w g))=_;rw[ih,List.map_map];rfl
lemma aC (gs:W Gate) (hg:∀ g ∈ gs,Aq g)
  (m:g4≠0) (l:g4≠c6) :
  ∀ (L:ℕ) (J:W (W ac)) (av:ad ℕ),(∀ w ∈ J,w.length=L)->J.length=i8 ->
   (∀ i,j9 c6 av (g5 J i))->∀ o,g5 (L2 gs J) o=g4 ->
   k7 (e7 c6) (g2 c6) g4 gs.length (w3 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN d o ho;obtain ⟨z,hz,f⟩:=Zu hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=az.mp hw;simp[step,hl w0 k]
  have hN':(J.map (fun w=>step w g)).length=i8:=by simp[hN]
  have e:w3 gs<=w3 (g::gs):=by
   unfold w3;rw[List.filter_cons];split_ifs<;>simp
  rw[bg];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,j9 c6 av (g5 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Am hl g hi];exact d i
    exact inl (B9 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,j9 c6 (insert z av) (g5 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Am hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     B9 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,j9 c6 (insert z av) (g5 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Am hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    have hnc_succ:w3 (g::gs)=w3 gs+1:=by
     unfold w3;rw[List.filter_cons,ite_eq_left (by simp[Fx,j])];simp
    have h:w3 (g::gs) - 1=w3 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma bO:x9.length=i8:=by decide +kernel
lemma Fw:∀ w ∈ x9,w.length=12:=by decide +kernel
lemma J4:g4≠0/\g4≠c6/\g4&&&c6=g4:=by decide +kernel
lemma aX:(List.range 12).all (fun i =>
 let x:=g5 x9 i
 beq x 0||beq x c6||(a6.map (fun u=>land u c6)).contains x)=true:=by decide +kernel
lemma aW:w6 (Fu.map (fun p=>(19102182053:ℕ).testBit (6*p.1.val+p.2.val)))=g4:=by decide +kernel
def R5 (i j w:Nat):Nat:=P0 (Nat.pow 2 i) fun pi=>P0 (Nat.pow 2 j) fun pj=>Bool.rec (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q1u (i j w:Nat):R5 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold R5;rw[Av,Av,T1,T1];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma Ye (i j w k:Nat) :
  (R5 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[q1u]
 by_cases eqij:i=j
 . subst j;simp
 by_cases ki:k=i
 . subst k;simp only[Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only[ite_eq_left h] using h
   . simp only[ite_eq_right h,ay,au,Nat.testBit_two_pow_self,an]
     cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 by_cases kj:k=j
 . subst k;simp only[Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only[ite_eq_left h] using h.symm
   . simp only[ite_eq_right h,ay,au,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 . rw[Equiv.swap_apply_of_ne_of_ne ki kj]
   split
   . rfl
   . simp[Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def m7:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>R5 i j (m7 xs w)
def Z3:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Z3 xs)
lemma J2 (xs:W (Nat×Nat)) (w k:Nat) :
  (m7 xs w).testBit k=w.testBit (Z3 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (Ye i j _ k).trans (ih _)
lemma Yc (xs:W (Nat×Nat)):Function.Injective (m7 xs):=by
 intro x y eq;apply aw;intro k;obtain ⟨j,rfl⟩:=(Z3 xs).surjective k;simpa only[J2] using congrArg (fun z:Nat=>z.testBit j) eq
lemma Yb (xs:W (Nat×Nat)) (a b:Nat) :
  m7 xs (a&&&b)=m7 xs a&&&m7 xs b:=by
 apply aw;intro j;simp only[J2,ar]
lemma Yk (xs:W (Nat×Nat)) (a b:Nat) :
  m7 xs (a|||b)=m7 xs a|||m7 xs b:=by
 apply aw;intro j;simp only[J2,au]
lemma Yd (xs:W (Nat×Nat)) (a b:Nat) :
  m7 xs (a^^^b)=m7 xs a^^^m7 xs b:=by
 apply aw;intro j;simp only[J2,ay]
lemma Xt (xs:W (Nat×Nat)):m7 xs 0=0:=by
 apply aw;intro j;simp[J2]
lemma Xg (xs:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ad Nat) :
  k7 (e7 m) (g2 m) g k nu s ->
  k7 (e7 (m7 xs m)) (g2 (m7 xs m))
   (m7 xs g) k nu (s.image (m7 xs)):=by
 let f:=m7 xs;have fi:Function.Injective f:=Yc xs;have z0:f 0=0:=Xt xs
 have proper {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing nu s with
 | zero =>
  intro h;exact Finset.mem_image_of_mem f h
 | succ k ih =>
  rintro (i | ⟨a,ha,b,hb,ne,z,hz,d⟩ | ⟨j,a,ha,z,hz,d⟩)
  . exact inl (ih nu s i)
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inl ⟨f a,Finset.mem_image_of_mem f ha,f b,Finset.mem_image_of_mem f hb,
     fun e=>ne (fi e),f z,bi.mpr ⟨?_,proper pr⟩,?_⟩)
    . rcases bh.mp member with rfl | h
      . exact bh.mpr (inl (Yb xs a b))
      . rcases bj.mp h with rfl;exact bh.mpr (inr (bj.mpr (Yk xs a b)))
    . simpa only[Finset.image_insert] using ih nu _ d
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inr ⟨j,f a,Finset.mem_image_of_mem f ha,f z,bi.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases bj.mp member with rfl;exact bj.mpr (Yd xs m a)
    . simpa only[Finset.image_insert] using ih (nu - 1) _ d
def l6 (M:ℕ) (A:W ℕ):ad ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def V (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ k7 (e7 M) (g2 M) (g4&&&M) k 1 (l6 M A)
def A3:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::A3 xs (am/2) else A3 xs (am/2)
def B (am:ℕ):W ℕ:=A3 a6 am
lemma Xv {M k:ℕ} (h:d5 M k):V M a6 k:=h
lemma Ew {M k:ℕ} (h:V M a6 k):d5 M k:=h
lemma aG {M:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A'):l6 M A ⊆ l6 M A':=by
 intro x hx;simp only[l6,bi,aF,az] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
lemma Eg {M k:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':V M A' k):V M A k :=
 fun hb=>h' (F2 hb (aG h))
lemma Xm {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':V M A' k):V M A k :=
 Eg (fun a ha=>bu.mp (bt.mp h a ha)) h'
lemma R4 (L:W ℕ):∀ (am a:ℕ),a ∈ A3 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp[A3] at ha
 | cons x xs ih =>
  intro am a ha;simp only[A3] at ha;split_ifs at ha
  . rcases aN.mp ha with rfl | h'
    . exact aN.mpr (inl rfl)
    . exact aN.mpr (inr (ih _ _ h'))
  . exact aN.mpr (inr (ih _ _ ha))
lemma Ww (am:ℕ) {M k:ℕ} (h:d5 M k):V M (B am) k :=
 Eg (fun a ha=>R4 a6 am a ha) h
def U (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ad ℕ),zs.length<=K->S ⊆ l6 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n3 (e7 M) (g2 M) (g4&&&M) 1 0 zs S
lemma X0 {M K:ℕ} {A:W ℕ} (h:U M A K []) :
  V M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=Yj hb;exact h zs S e hS (fun _ hr=>nomatch hr) d
lemma Yt (w:ℕ) {M K:ℕ} {A A' f:W ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:U M A' K f) (h2:U M A K (w::f)):U M A K f:=by
 intro zs S h hS d e
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S h hS ?_ e;intro r hr;rcases aN.mp hr with rfl | hr'
   . exact hw
   . exact d r hr'
 . refine h1 zs S h ?_ d e;intro x hx;have g:=hS hx;simp only[l6,bi,aF,az] at g ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=g;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=bt.mp hA a ha;simp only[af,beq_iff_eq,bu] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def L4 (M:ℕ) (d:W ℕ) (l:W J):ac:=d.all (fun r=>(l.map J.tt).contains (land r M))
def j4 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W J :=
 let e:=t8 M d (List.range i8)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (v0 raw []).map (I2 e f)
def x4 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W J)
  (A:W ℕ):ac :=
 let g:=t8 M d (List.range i8)
 beq (land M c6) M &&
 beq d (land g4 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (f8 e.length) &&
 beq j (l4 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g4 p.1) 0&&!beq (land g4 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map J.tt).Nodup &&
 f.all (G2 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map J.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def d0 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):ac :=
 let f:=t8 M d (List.range i8)
 beq (land M c6) M &&
 beq d (land g4 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (f8 e.length) &&
 beq i (l4 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g4 p.1) 0&&!beq (land g4 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def j2 (M d f g:ℕ):ac :=
 let e:=t8 M d (List.range i8)
 beq (land M c6) M &&
 beq d (land g4 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def b5 (M e f K:ℕ) (d:W (ℕ×ℕ)):ac :=
 beq e (f8 d.length) &&
 beq f (l4 K d) &&
 ble K 15 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g4 p.1) 0&&!beq (land g4 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma b7 {M d e i g h K:ℕ} {f:W (ℕ×ℕ)}
  (hb:j2 M d e i=true)
  (hl:b5 M g h K f=true) :
  d0 M d e i g h K f=true:=by
 unfold d0;unfold j2 at hb;unfold b5 at hl;simp only[ah] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
lemma Yp (M d g j h i K:ℕ) (f:W (ℕ×ℕ)) (e:W J)
  (A:W ℕ) :
  x4 M d g j h i K f e A =
   (d0 M d g j h i K f &&
   decide (e.map J.tt).Nodup &&
   e.all (G2 M (t8 M d (List.range i8)) f) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Fl:∀ (xs d:W ℕ) (y:ℕ),y ∈ v0 xs d<->y ∈ xs\/y ∈ d:=by
 intro xs
 induction xs with
 | nil=>intro d y;simp[v0]
 | cons x xs ih =>
  intro d y
  by_cases hc:d.contains x=true
  . have hx:x ∈ d:=bu.mp hc;rw[v0,ite_eq_left hc,ih,aN];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr hx
      . exact inl h
      . exact inr h
  . rw[v0,ite_eq_right hc,ih,aN,aN];tauto
lemma Yq:∀ (xs d:W ℕ),d.Nodup->(v0 xs d).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro d h;rw[v0];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro d h
  by_cases hc:d.contains x=true
  . rw[v0,ite_eq_left hc];exact ih d h
  . rw[v0,ite_eq_right hc];exact ih _ (bf.mpr ⟨fun hx=>hc (bu.mpr hx),h⟩)
lemma cO (d e:W (ℕ×ℕ)) (w:ℕ):(I2 d e w).tt=w:=rfl
lemma Zz (d e:W (ℕ×ℕ)) :
  ∀ L:W ℕ,(L.map (I2 d e)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only[bL,ih,cO]
lemma Fp (M d:ℕ) (e:W (ℕ×ℕ)) (A:W ℕ) :
  (j4 M d e A).map J.tt =
   v0 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 Zz _ _ _
lemma Zt {M:ℕ} {d e:W (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  G2 M d e (I2 d e y)=true:=by
 unfold G2 I2;simp only[hy,h0,h1,aj,Nat.beq_refl,ap]
lemma Fn {M d:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {w:J}
  (hw:w ∈ j4 M d e A) :
  ∃ x ∈ A,w=I2 (t8 M d (List.range i8)) e (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only[j4,az] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Fl _ [] y).mp hy
 simp only[List.not_mem_nil,or_false,ca,az,ah,
  cj] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
lemma R1 {M d f j g i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (h:d0 M d f j g i K e=true) :
  x4 M d f j g i K e (j4 M d e A) A=true:=by
 rw[Yp,h,ak];simp only[ah,decide_eq_true_eq,bt];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Fp];exact Yq _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Fn hw;exact Zt (by rw[h9,h9,bn,cm]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((j4 M d e A).map J.tt).contains (land x M))=true
   rw[Fp]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only[ao];apply bu.mpr;apply (Fl _ _ _).mpr;left;simp only[ca,az,ah,cj];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Fn hw;exact bu.mpr (az.mpr ⟨x,hx,rfl⟩)
lemma I {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=aH ha hl
lemma Xa {M k1 k2:ℕ} {A:W ℕ} (d:k1<=k2)
  (h:V M A k2):V M A k1 :=
 fun hb=>h (K1 hb d (le_refl 1))
lemma Xu {M K:ℕ} {A d req':W ℕ}
  (e:req'.all (fun r=>d.contains r)=true) (h:U M A K req'):U M A K d :=
 fun zs S i hS f g =>
  h zs S i hS (fun r hr=>f r (bu.mp (bt.mp e r hr))) g
lemma Wp {M K:ℕ} {A:W ℕ} (e:W ℕ) (h:V M A K) :
  U M A K e:=by
 intro zs S f hS _ d;exact h (F2 (K1 (Ed (n8 d)) f (le_refl 1)) hS)
lemma Fk {M d xe zv m o K:ℕ} {e:W (ℕ×ℕ)} {z:W J}
  {A zu:W ℕ}
  (zr:x4 M d xe zv m o K e z A=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (xb:∀ l ∈ z.sublists.filter (fun l=>L4 M zu l&&q7 zv m o K l),
   ∀ zs:W ℕ,zs.length<=K->¬ n3 (e7 M) (g2 M) d 1 0 zs (l.map J.tt).toFinset) :
  U M A K zu:=by
 unfold x4 at zr
 simp only[ah,cj,beq_eq,ble_eq,h9,r6,
  decide_eq_true_eq,bt,af,bu] at zr
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zh,k⟩,xi⟩,xh⟩,hngoal⟩,xd⟩,x1⟩,x2⟩,hK15⟩,zi⟩,
  zk⟩,zj⟩,zf⟩,ze⟩:=zr
 have ya:d≠0:=fun he=>by simp[he] at xi
 have y2:d≠M:=fun he=>by simp[he] at xh
 let i:=t8 M d (List.range i8)
 have v:∀ pq ∈ i,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=Z5 M d (List.range i8)
 have z1:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e7 p.1) (g2 p.1) (d&&&p.1) (p.2 - 1) 1 (l6 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zg,xq⟩,xp⟩,xk⟩,_⟩:=zi p hp
  have z2:d&&&p.1=g4&&&p.1:=by
   rw[k,bn,bo M p.1,zg]
  refine ⟨zg,?_,?_,xk,?_⟩
  . rw[z2];intro he;simp[he] at xq
  . rw[z2];intro he;simp[he] at xp
  . rw[z2];exact hL p hp
 have y:∀ p ∈ e,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=zi p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t xa xr xc;rw[<- k] at xc;let l:=z.filter (fun w=>decide (w.tt ∈ S));have zy:l ∈ z.sublists:=List.mem_sublists.mpr List.filter_sublist
 have za:(l.map J.tt).Nodup:=by
  have xj:(l.map J.tt).Sublist (z.map J.tt):=List.Sublist.map J.tt List.filter_sublist;exact zk.sublist xj
 have j:∀ w ∈ l,d6 M i e w:=fun w hw =>
  R9 (zj w (ca.mp hw).1)
 have zq:(l.map J.tt).toFinset=S:=by
  ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xz⟩,rfl⟩;exact xz
  . intro xo;have zl:=xa xo;simp only[l6,bi,aF,az] at zl;rcases zl with ⟨⟨u,zd,rfl⟩,xx,xw⟩;rcases zf u zd with (h0 | h1) | s
    . exact absurd h0 xx
    . exact absurd h1 xw
    . obtain ⟨w,xf,zm⟩:=az.mp s;exact ⟨w,⟨xf,zm.symm ▸ xo⟩,zm⟩
 have hpor':n3 (e7 M) (g2 M) d 1 0 zs (l.map J.tt).toFinset:=zq ▸ xc;have htr':=n8 hpor'
 have zt:l.length<=K+1:=by
  have:=o3 htr';rw[bR za,cb] at this;omega
 have xn:=Q2 K e (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zo:=K7 j (by omega)
 have zb:=l8 e.length (l4 K e) (f7 l) xn.1 zo.1 (fun g f=>by
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have:=y _ s;rw[xn.2 g f,(zo.2 g f).1];have:=(zo.2 g f).2;omega)
 have zz:q6 (fun M'=>l6 M' A) e K 1 (o - f7 l) l:=by
  rw[x2];refine ⟨zb.1,fun g f=>?_⟩
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have yi:=z1 _ s;have hlb:=y _ s;rw[zb.2 g f,xn.2 g f,(zo.2 g f).1];have hsl:=(zo.2 g f).2;refine ⟨by omega,0,0,l6 (e.getD g (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;have zn:w ∈ z:=(ca.mp hw).1;obtain ⟨u,zd,xg⟩:=az.mp (ze w zn)
  have xy:w.tt&&&(e.getD g (0,0)).1=u&&&(e.getD g (0,0)).1:=by
   rw[<- xg,bn,bo M _,yi.1]
  rw[xy]
  by_cases h0:u&&&(e.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD g (0,0)).1=(e.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zd,rfl⟩),h0,h1⟩))
 have xm:(o - f7 l)&&&m=m:=by
  rw[x1];exact E9 (avM_fn:=fun M'=>l6 M' A) z1 za j zz htr' t
 have yh:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=E7 v j htr';rw[hl,z9] at h1
    have zx:0 < i.length:=by
     have xt:∃ b < i8,M.testBit b=true/\d.testBit b=true:=by
      by_contra zc;push Not at zc;apply ya;apply aw;intro b;rw[cp]
      by_cases hb':b < i8
      . by_cases z0:M.testBit b=true
        . exact df.mpr (zc b hb' z0)
        . have xl:M.testBit b=false:=df.mpr z0;rw[k,ar,xl,br]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,z6] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     have xu:∃ b < i8,M.testBit b=true/\d.testBit b=false:=by
      by_contra zc;push Not at zc;apply y2;apply aw;intro b
      by_cases hb':b < i8
      . by_cases z0:M.testBit b=true
        . have y1:d.testBit b=true:=by
           cases h:d.testBit b
           . exact absurd h (zc b hb' z0)
           . rfl
          rw[y1,z0]
        . have xl:M.testBit b=false:=df.mpr z0;rw[k,ar,xl,br]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,z6] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     obtain ⟨p,xk,yf,ye⟩:=xt;obtain ⟨q,yd,yc,yb⟩:=xu
     have s:(p,q) ∈ i:=by
      simp only[i,Y5,K6,List.mem_flatMap,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xk,yf,ye⟩,q,⟨yd,yc,yb⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^i.length:=Nat.one_lt_pow (Nat.ne_of_gt zx) (by decide);omega
  . rfl
 have yg:q7 zv m o K l=true:=by
  unfold q7;simp only[yh,aj,ak,ah,ble_eq,beq_eq,h9];refine ⟨⟨⟨zt,xm⟩,?_⟩,?_⟩
  . rw[xd]
    cases xv:beq l.length (K+1)
    . simp only[aj];exact E7 v j htr'
    . simp only[ai];exact B8 v za j htr' t (beq_eq.mp xv)
  . split_ifs with h
    . rw[xd];exact X8 v za j htr' t h
    . rfl
 have zw:L4 M zu l=true:=by
  simp only[L4,bt,h9,bu];intro r hr;have xs:=xr r hr;rw[<- zq] at xs;exact aF.mp xs
 have zp:l ∈ z.sublists.filter (fun l=>L4 M zu l&&q7 zv m o K l) :=
  ca.mpr ⟨zy,by simp[zw,yg]⟩
 exact xb l zp zs t hpor'
lemma a8 {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':V M A' k):V M A k:=Xm h h'
lemma a5 (am:ℕ) {M k:ℕ} (h:d5 M k):V M (B am) k:=Ww am h
lemma Dw {M k1 k2:ℕ} {A:W ℕ} (d:k1<=k2) (h:V M A k2):V M A k1:=Xa d h
lemma c9 {M k:ℕ} (h:d5 M k):V M a6 k:=h
lemma e0 {M k:ℕ} (h:V M a6 k):d5 M k:=h
lemma c5 (w:ℕ) {M K:ℕ} {A A' d:W ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:U M A' K d) (h2:U M A K (w::d)):U M A K d:=Yt w hA h1 h2
lemma c4 {M K:ℕ} {A d req':W ℕ} (e:req'.all (fun r=>d.contains r)=true) (h:U M A K req'):U M A K d:=Xu e h
lemma k9 {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:V M A K):U M A K d:=Wp d h
lemma g6 {M K:ℕ} {A:W ℕ} (h:U M A K []):V M A K:=X0 h
lemma O {a b:ac} (h:(a&&b)=true):a=true:=(ah a b ▸ h).1
lemma N {a b:ac} (h:(a&&b)=true):b=true:=(ah a b ▸ h).2
lemma H {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):a=true:=O (O (O h))
lemma G {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):b=true:=N (O (O h))
lemma E {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):c=true:=N (O h)
lemma F {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):d=true:=N h
def S8 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Ea {M:ℕ} {A:W ℕ} {x:ℕ} :
  x ∈ S8 M A<->x ∈ l6 M A:=by
 simp only[S8,l6,ca,az,bi,aF,
  ah,cj,h9]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,fun h=>by simp[h] at h0,fun h=>by simp[h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,df.mpr (fun h=>h0 (beq_eq.mp h)),df.mpr (fun h=>h1 (beq_eq.mp h))⟩
def Y (n:ℕ):W (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::Y (n/4096)
def X (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):ac:=beq (m7 xs M) M'&&beq (m7 xs (land g4 M)) (land g4 M')&&(S8 M A).all (fun x=>(S8 M' A').contains (m7 xs x))
lemma Z {xs:W (ℕ×ℕ)} {M M' k:ℕ} {A A':W ℕ}
  (d:X xs M M' A A'=true)
  (h:V M' A' k):V M A k:=by
 unfold X at d;simp only[ah,beq_eq,h9,bt,bu] at d;obtain ⟨⟨hM,hT⟩,e⟩:=d;intro hb;have hb':=Xg xs M (g4&&&M) k 1 (l6 M A) hb;rw[hM,hT] at hb';apply h;apply F2 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Ea.mp (e x (Ea.mpr hx))
def F4 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W J->W ℕ->ℕ->ℕ->ℕ->W J->W h7
 | [],_,len,pz,cut1,f =>
   Bool.rec (motive:=fun _=>W h7) []
    (let l:=f.reverse
     Bool.rec (motive:=fun _=>W h7) [] [⟨0,pz,l⟩]
      (Bool.rec
       (Bool.rec true (l5 e l) (beq len K))
       (beq (c8 false l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   List.rec (motive:=fun _=>W h7) []
    (fun h sufsTl _ =>
     let om :=
      Bool.rec (motive:=fun _=>W h7)
       (Bool.rec (motive:=fun _=>W h7) []
        (F4 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      Bool.rec (motive:=fun _=>W h7) []
       (P0 (sub pz w.c) fun pz' =>
        Bool.rec (motive:=fun _=>W h7) []
         (P0 (lor cut1 w.s1) fun cut1' =>
          Bool.rec (motive:=fun _=>W h7) []
           (F4 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def r5 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W J):W h7:=F4 h e K g M d (G3 true d) 0 f 0 []
lemma Zr (l1 l2:W J):f7 (l1++l2)=f7 l1+f7 l2:=by
 induction l1 with
 | nil=>simp[f7]
 | cons w ws ih=>change w.c+f7 (ws++l2)=(w.c+f7 ws)+f7 l2;omega
lemma aD {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d6 M d e w) (r:ℕ) (hr:d.length<=r):w.s1.testBit r=false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,t4,t1];have hn:¬ r < d.length:=by omega
 simp[hn]
lemma X2 {M:ℕ} {e:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} {d:ac}
  {ws:W J} (g:∀ w ∈ ws,d6 M e f w) (r:ℕ) (hr:e.length<=r) :
  (c8 d ws).testBit r=false:=by
 rw[l9];simp only[List.any_eq_false];intro w hw;have h1:=aD (g w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true);rw[(g w hw).hs0,ar,h1,br];decide
 . change ¬ (w.s1.testBit r=true);rw[h1];decide
lemma Ee {M:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  {ws:W J} (g:∀ w ∈ ws,d6 M d f w) (h:c8 false ws=2^d.length - 1) :
  c8 true ws=2^d.length - 1:=by
 apply aw;intro r
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) h;rw[hm,l9,bz] at hf;obtain ⟨w,hw,e⟩:=hf;rw[l9,bz];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw[(g w hw).hs0,ar,ah] at e;exact e.2
 . have i:d.length<=r:=by omega
   rw[X2 g r i,ax];simp[hr]
lemma Dy {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {l1 l2 ws:W J} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,d6 M d e w) (g:∀ w ∈ ws,d6 M d e w)
  (f:c8 true (l1++l2)=2^d.length - 1) :
  lor (c8 true l1) (c8 true ws)=2^d.length - 1:=by
 apply aw;intro r;change ((c8 true l1)|||(c8 true ws)).testBit r=_;rw[au]
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) f;rw[hm,z5,au,af] at hf;rcases hf with h1 | h2
   . rw[h1,an]
   . rw[l9,bz] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(c8 true ws).testBit r=true:=by
      rw[l9,bz];exact ⟨w,i.subset hw,l⟩
     rw[k,Bool.or_true]
 . have j:d.length<=r:=by omega
   rw[X2 h r j,X2 g r j,ax];simp[hr]
lemma Xq {M K:ℕ} {l:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (hK15:K<=15) (h:∀ p ∈ d,1<=p.2/\p.2<=16+K)
  {p q:W J} (m:∀ w ∈ p,d6 M l d w) (o:∀ w ∈ q,d6 M l d w)
  (t:(p++q).length<=K+1)
  (hg:(l4 K d - f7 (p++q))&&&f8 d.length=f8 d.length) :
  (l4 K d - f7 p)&&&f8 d.length=f8 d.length:=by
 have u:=Q2 K d (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have n:∀ w ∈ p++q,d6 M l d w:=fun w hw=>by
  rcases bp.mp hw with hp | hq
  . exact m w hp
  . exact o w hq
 have g:=K7 n (by omega);have j:=K7 m (by simp at t;omega)
 have i:=l8 d.length (l4 K d) (f7 (p++q)) u.1 g.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(g.2 f e).1];have:=(g.2 f e).2;omega)
 have k:=l8 d.length (l4 K d) (f7 p) u.1 j.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(j.2 f e).1];have:=(j.2 f e).2;simp at t;omega)
 rw[u6 d.length _ i.1] at hg;rw[u6 d.length _ k.1];intro f e;have h1:=hg f e;rw[i.2 f e,(g.2 f e).1] at h1;rw[k.2 f e,(j.2 f e).1]
 have hle_sl:g8 p f<=g8 (p++q) f:=by
  clear h1 i k g j u hg n m o t
  induction p with
  | nil=>simp[g8]
  | cons w ws ih=>simp only[ci,g8];exact Nat.add_le_add_left ih _
 omega
lemma Dz {M K:ℕ} {e:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {zb:W ℕ}
  (zu:K<=15) (zj:∀ p ∈ lanes,1<=p.2/\p.2<=16+K) :
  ∀ (ws d l2:W J),
   l2.Sublist ws ->
   ((d.reverse++ws).map J.tt).Nodup ->
   (∀ w ∈ d.reverse++ws,d6 M e lanes w) ->
   L4 M zb (d.reverse++l2)=true ->
   q7 (2^e.length - 1) (f8 lanes.length) (l4 K lanes) K (d.reverse++l2)=true ->
   (⟨0,l4 K lanes - f7 (d.reverse++l2),d.reverse++l2⟩:h7) ∈
    F4 (2^e.length - 1) (f8 lanes.length) K zb M ws (G3 true ws)
     d.length (l4 K lanes - f7 d.reverse) (c8 true d.reverse) d:=by
 intro ws;induction ws with
 | nil =>
  intro d l2 t _ o _ q
  cases t
  simp only[List.append_nil] at o q ⊢;unfold q7 at q;simp only[ah,cj,ble_eq,beq_eq,h9] at q;obtain ⟨⟨⟨⟨zw,hlen⟩,hgd⟩,hnc⟩,zs⟩:=q
  have z2:(!d.isEmpty)=true:=by
   cases d with
   | nil=>simp at zw
   | cons _ _=>rfl
  have zq:c8 true d.reverse=2^e.length - 1:=by
   cases f:d.length.beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Ee o hnc
  unfold F4
  have zi:(!d.isEmpty&&beq (c8 true d.reverse) (2^e.length - 1))=true:=by
   simp[z2,zq]
  have zh:Bool.rec
    (Bool.rec true (l5 (2^e.length - 1) d.reverse) (beq d.length K))
    (beq (c8 false d.reverse) (2^e.length - 1))
    (beq d.length (K+1))=true:=by
   cases h1:d.length.beq (K+1)
   . simp only[g3]
     cases h2:d.length.beq K
     . rfl
     . simp only[↓reduceIte];have zt:d.length=K:=beq_eq.mp h2;simp[zt] at zs;exact zs
   . simp[h1] at hnc;exact beq_eq.mpr hnc
  rw[zi]
  change (⟨0,l4 K lanes - f7 d.reverse,d.reverse⟩:h7) ∈
   Bool.rec (motive:=fun _=>W h7) [] [⟨0,l4 K lanes - f7 d.reverse,d.reverse⟩]
    (Bool.rec
     (Bool.rec true (l5 (2^e.length - 1) d.reverse) (beq d.length K))
     (beq (c8 false d.reverse) (2^e.length - 1))
     (beq d.length (K+1)))
  rw[zh];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro d l2 t zg o z1 q;have h:∀ x ∈ d.reverse,d6 M e lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zl:d6 M e lanes w:=o w (List.mem_append_right _ (List.mem_cons_self));have j:∀ x ∈ ws,d6 M e lanes x:=fun x hx=>o x (List.mem_append_right _ (ch _ hx))
  have zm:∀ x ∈ d.reverse++l2,d6 M e lanes x:=fun x hx=>by
   rcases bp.mp hx with ha | hl
   . exact h x ha
   . exact o x (List.mem_append_right _ (t.subset hl))
  have i:=q;unfold q7 at i;simp only[ah,cj,ble_eq,beq_eq,h9] at i
  have l:c8 true (d.reverse++l2)=2^e.length - 1:=by
   have hnc:=i.1.2
   cases f:(d.length+l2.length).beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Ee zm hnc
  rw[Zp true (w::ws)];unfold F4;simp only[bp]
  cases t with
  | cons _ hsub' =>
   left
   have v:zb.any (fun r=>beq (land r M) w.tt)=false:=by
    cases ze:zb.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zn,zo⟩:=bz.mp ze;have g:=bt.mp z1 r zn;rw[bu] at g;have zc:land r M=w.tt:=beq_eq.mp zo;rw[zc] at g;rw[List.map_append,List.nodup_append] at zg;obtain ⟨hnd1,zk,zp⟩:=zg;rw[bL,bf] at zk;rw[List.map_append,bp] at g;rcases g with z0 | za
      . exact zp w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zk.1 ((List.Sublist.map J.tt hsub').subset za)
   have k:lor (c8 true d.reverse) (c8 true ws)=2^e.length - 1 :=
    Dy hsub' h j l
   simp only[v,k,Nat.beq_refl]
   have hnd':((d.reverse++ws).map J.tt).Nodup:=by
    have u:(d.reverse++ws).Sublist (d.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zg.sublist (u.map J.tt)
   have hwf':∀ x ∈ d.reverse++ws,d6 M e lanes x:=fun x hx=>by
    rcases bp.mp hx with ha | zv
    . exact h x ha
    . exact j x zv
   exact ih d l2 hsub' hnd' hwf' z1 q
  | cons_cons _ hsub' =>
   rename_i l2'
   right
   have s:ble (succ d.length) (K+1)=true:=by
    apply ble_eq.mpr;have hl:=i.1.1.1.2;simp only[length_append,List.length_reverse,bg] at hl;omega
   have n:(w::d).reverse++l2'=d.reverse++(w::l2'):=by simp
   have zd:f7 (w::d).reverse=f7 d.reverse+w.c:=by
    rw[be,Zr];change f7 d.reverse+(w.c+0)=_;omega
   have zf:sub (l4 K lanes - f7 d.reverse) w.c =
     l4 K lanes - f7 (w::d).reverse:=by
    rw[zd];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::d).reverse,d6 M e lanes x:=fun x hx=>by
    rw[be,bp,List.mem_singleton] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zl
   have hwf_l2':∀ x ∈ l2',d6 M e lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(l4 K lanes - f7 (w::d).reverse)&&&f8 lanes.length =
     f8 lanes.length:=by
    apply Xq zu zj m hwf_l2'
    . rw[n];exact i.1.1.1.2
    . rw[n];exact i.1.1.2
   have z:lor (c8 true d.reverse) w.s1=c8 true (w::d).reverse:=by
    rw[be,z5];change (c8 true d.reverse)|||w.s1=(c8 true d.reverse)|||(w.s1|||0);simp
   have k:lor (c8 true (w::d).reverse) (c8 true ws)=2^e.length - 1:=by
    apply Dy hsub' m j;rw[n];exact l
   simp only[s,g3,↓reduceIte,Av,zf,h9,y,Nat.beq_refl,z,k]
   have hnd':(((w::d).reverse++ws).map J.tt).Nodup:=by
    simpa[be,bd] using zg
   have hwf':∀ x ∈ (w::d).reverse++ws,d6 M e lanes x:=by
    simpa[be,bd] using o
   have zr:=ih (w::d) l2' hsub' hnd' hwf' (by rw[n];exact z1) (by rw[n];exact q);simpa[n] using zr
lemma Yl {M e z1 zf k g K:ℕ} {d:W (ℕ×ℕ)} {m:W J}
  {A zr:W ℕ}
  (zc:x4 M e z1 zf k g K d m A=true)
  (hL:∀ p ∈ d,V p.1 A (p.2 - 1))
  (zq:(r5 zf k g K zr M m).all
   (fun s=>!j8 M e z1 zf k K true s.ls s.pz s.ws)=true) :
  U M A K zr:=by
 have zz:=zc;unfold x4 at zc
 simp only[ah,cj,beq_eq,ble_eq,h9,r6,
  decide_eq_true_eq,bt,af,bu] at zc
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zv⟩,zx⟩,zw⟩,zo⟩,zi⟩,r⟩,t⟩,xb⟩,v⟩,
  n⟩,zd⟩,hcov_inpw⟩,z2⟩:=zc
 have xe:e≠0:=fun he=>by simp[he] at zx
 have xd:e≠M:=fun he=>by simp[he] at zw
 let z0:=t8 M e (List.range i8)
 have zn:∀ pq ∈ z0,M.testBit pq.1=true/\e.testBit pq.1=true /\
   M.testBit pq.2=true/\e.testBit pq.2=false:=Z5 M e (List.range i8)
 have o:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e7 p.1) (g2 p.1) (e&&&p.1) (p.2 - 1) 1 (l6 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨za,xa⟩,x2⟩,xf⟩,_⟩:=v p hp
  have q:e&&&p.1=g4&&&p.1:=by
   rw[zv,bn,bo M p.1,za]
  refine ⟨za,?_,?_,xf,?_⟩
  . rw[q];intro he;simp[he] at xa
  . rw[q];intro he;simp[he] at x2
  . rw[q];exact hL p hp
 have i:∀ p ∈ d,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have x:∀ w ∈ m,d6 M z0 d w:=fun w hw=>R9 (zd w hw);apply Fk zz hL;intro l hl zs zl hpor';obtain ⟨z,zk⟩:=ca.mp hl;have j:l.Sublist m:=List.mem_sublists.mp z;obtain ⟨zm,zy⟩:=ah _ _ ▸ zk
 have ze:(⟨0,g - f7 l,l⟩:h7) ∈ r5 zf k g K zr M m:=by
  unfold r5;rw[zi,r,t]
  have h1:=Dz xb i m [] l j
   (by simpa using n) (by simpa using x)
   (by simpa using zm) (by simpa[zi,r,t] using zy)
  simpa[f7,c8] using h1
 have zg:∀ w ∈ l,d6 M z0 d w:=fun w hw=>x w (j.subset hw);have zj:(l.map J.tt).Nodup:=n.sublist (j.map J.tt);have htr':=n8 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=o3 htr';rw[bR zj,cb] at this;omega
 have x1:=Q2 K d (by omega)
  (fun p hp=>⟨(i p hp).1,by have:=(i p hp).2;omega⟩)
 have zh:=K7 zg (by omega)
 have y:=l8 d.length (l4 K d) (f7 l) x1.1 zh.1 (fun h f=>by
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have:=i _ zb;rw[x1.2 h f,(zh.2 h f).1];have:=(zh.2 h f).2;omega)
 have zp:q6 (fun M'=>l6 M' A) d K 1 (g - f7 l) l:=by
  rw[t];refine ⟨y.1,fun h f=>?_⟩
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have xg:=o _ zb;have hlb:=i _ zb;rw[y.2 h f,x1.2 h f,(zh.2 h f).1];have hsl:=(zh.2 h f).2;refine ⟨by omega,0,0,l6 (d.getD h (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,zt,zu⟩:=az.mp (z2 w (j.subset hw))
  have xc:w.tt&&&(d.getD h (0,0)).1=u&&&(d.getD h (0,0)).1:=by
   rw[<- zu,bn,bo M _,xg.1]
  rw[xc]
  by_cases h0:u&&&(d.getD h (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD h (0,0)).1=(d.getD h (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zt,rfl⟩),h0,h1⟩))
 have h1:=Ey (avM_fn:=fun M'=>l6 M' A) xe xd zn o K true 0
  (g - f7 l) zs l zj zg zp hpor' zl
 rw[<- zo,<- zi,<- r] at h1;have h2:=bt.mp zq ⟨0,g - f7 l,l⟩ ze;change !j8 M e z1 zf k K true 0 (g - f7 l) l=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma b9 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A k:W ℕ}
  (l:d0 M d g j f h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:(r5 j f h K k M (j4 M d e A)).all
   (fun s=>!j8 M d g j f K true s.ls s.pz s.ws)=true) :
  U M A K k :=
 Yl (R1 l) hL i
lemma d7 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d0 M d g j f h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:(r5 j f h K [] M (j4 M d e A)).all
   (fun s=>!j8 M d g j f K true s.ls s.pz s.ws)=true) :
  V M A K :=
 X0 (b9 k hL i)
lemma x3 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)}
  (k:d0 M d g j f h K e=true)
  (hL:∀ p ∈ e,d5 p.1 (p.2 - 1))
  (i:(r5 j f h K [] M (j4 M d e a6)).all
   (fun s=>!j8 M d g j f K true s.ls s.pz s.ws)=true) :
  d5 M K :=
 Ew (d7 k (fun p hp=>Xv (hL p hp)) i)
lemma Em {M d g k f h K:ℕ} {e:W (ℕ×ℕ)} {A l:W ℕ} {j:W J}
  (hI:j=j4 M d e A)
  (m:d0 M d g k f h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:(r5 k f h K l M j).all
   (fun s=>!j8 M d g k f K true s.ls s.pz s.ws)=true) :
  U M A K l:=by
 subst hI;exact b9 m hL i
abbrev y0 (cell target ngoal m60 guard k:ℕ) (s:h7):ac :=
 !j8 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev G1 (cell target ngoal m60 guard k:ℕ) (q:ac×h7):ac :=
 !j8 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a4 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):ac :=
 (r5 M60 GD BI K req M (j4 M T L A)).all (y0 M T NG M60 GD K)
section Cert
abbrev SF (M a K:ℕ):=V M (B a) K
abbrev RF (M a K:ℕ) (r:List ℕ):=U M (B a) K r
lemma pS {M a K:ℕ} (t n m g b:ℕ) (ln:List (ℕ×ℕ)) (hl:∀ p∈ln,V p.1 (B a) (p.2-1)) (hc:d0 M t n m g b K ln=true:=by decide +kernel) (hr:(r5 m g b K [] M (j4 M t ln (B a))).all (fun s=>!j8 M t n m g K true s.ls s.pz s.ws)=true:=by decide +kernel):V M (B a) K:=@d7 M t n m g b K ln (B a) hc hl hr
lemma pR {M a K:ℕ} {req:List ℕ} (t n m g b:ℕ) (ln:List (ℕ×ℕ)) (hl:∀ p∈ln,V p.1 (B a) (p.2-1)) (hc:d0 M t n m g b K ln=true:=by decide +kernel) (hr:(r5 m g b K req M (j4 M t ln (B a))).all (fun s=>!j8 M t n m g K true s.ls s.pz s.ws)=true:=by decide +kernel):U M (B a) K req:=@b9 M t n m g b K ln (B a) req hc hl hr
lemma pSL {M t n m g b K:ℕ} {ln:List (ℕ×ℕ)} {a:ℕ} {inpw:List J} (hI:inpw=j4 M t ln (B a)) (hc:d0 M t n m g b K ln=true) (hl:∀ p∈ln,V p.1 (B a) (p.2-1)) (hr:(r5 m g b K [] M inpw).all (fun s=>!j8 M t n m g K true s.ls s.pz s.ws)=true):V M (B a) K:=g6 (Em hI hc hl hr)
lemma pRL {M t n m g b K:ℕ} {ln:List (ℕ×ℕ)} {a:ℕ} {req:List ℕ} {inpw:List J} (hI:inpw=j4 M t ln (B a)) (hc:d0 M t n m g b K ln=true) (hl:∀ p∈ln,V p.1 (B a) (p.2-1)) (hr:(r5 m g b K req M inpw).all (fun s=>!j8 M t n m g K true s.ls s.pz s.ws)=true):U M (B a) K req:=Em hI hc hl hr
lemma tZ {M M' a a' K:ℕ} (xs:List (ℕ×ℕ)) (h:V M' (B a') K) (hc:X xs M M' (B a) (B a')=true:=by decide +kernel):V M (B a) K:=Z hc h
lemma sM {M K a':ℕ} (a:ℕ) (h:V M (B a') K) (hc:(B a).all (fun x=>(B a').contains x)=true:=by decide +kernel):V M (B a) K:=a8 hc h
lemma sW {M a' k1 k2:ℕ} (a:ℕ) (h:V M (B a') k2) (hA:(B a).all (fun x=>(B a').contains x)=true:=by decide +kernel) (hk:Nat.ble k1 k2=true:=by decide +kernel):V M (B a) k1:=Dw (Nat.ble_eq.mp hk) (a8 hA h)
lemma rSp {M K a:ℕ} {req:List ℕ} (w a':ℕ) (h1:V M (B a') K) (h2:U M (B a) K (w::req)) (hA:(B a).all (fun x=>x==w||(B a').contains x)=true:=by decide +kernel):U M (B a) K req:=c5 w hA (k9 req h1) h2
lemma sSp {M K a:ℕ} (w a':ℕ) (h1:V M (B a') K) (h2:U M (B a) K [w]) (hA:(B a).all (fun x=>x==w||(B a').contains x)=true:=by decide +kernel):V M (B a) K:=g6 (c5 w hA (k9 [] h1) h2)
abbrev u_0:=68719476672
abbrev u_1:=0x7ffffffffffffffffffffffff
abbrev u_2:=258048
abbrev u_3:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev u_4:=67645734912
abbrev u_5:=1056964608
abbrev u_6:=8726282760
abbrev u_7:=2181570690
abbrev u_8:=19102182016
abbrev u_9:=0x7fffffffffffffff
abbrev u_10:=66537656128
abbrev u_11:=49617294656
abbrev u_12:=34359738367
abbrev u_13:=34905131040
abbrev u_14:=1090785345
abbrev u_15:=68719472640
abbrev u_16:=4363141380
abbrev u_17:=68719218624
abbrev u_18:=19102179328
abbrev u_19:=68719214592
abbrev u_20:=17452565520
abbrev u_21:=68719476735
abbrev u_22:=59993190400
abbrev u_23:=64356335296
abbrev u_24:=19068619264
abbrev u_25:=1048575
abbrev u_26:=0xffffffffffffffff
abbrev u_27:=64356093632
abbrev u_28:=58902405120
abbrev u_29:=16515072
abbrev u_30:=0xffffffffffffffffffffffff
abbrev u_31:=0x3fffffffffffffffffffffffffffffffffffff
abbrev u_32:=67628691328
abbrev u_33:=3146496
abbrev u_34:=0x20820820820
abbrev u_35:=49617293312
abbrev u_36:=0x7fffffffffffffffffffffffffffffffff
abbrev u_37:=47469036864
abbrev u_38:=289669120
abbrev u_39:=0x820820
abbrev u_40:=22906404864
abbrev u_41:=51552190464
abbrev u_42:=19102173824
abbrev u_43:=49617044800
abbrev u_44:=0x7fffffffffffffffffffffffffffffffffff
abbrev u_45:=9052160
abbrev u_46:=0x820820820820820820820
abbrev u_47:=65446874880
abbrev u_48:=0x20820
abbrev u_49:=0xfffffffffffffffffffffffff
abbrev u_50:=68702699520
abbrev u_51:=0xffffffffffffffffffff
abbrev u_52:=0x20820820820820820
abbrev u_53:=21480079360
abbrev u_54:=340787200
abbrev u_55:=56720621568
abbrev u_56:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev u_57:=19102171136
abbrev u_58:=49617043456
abbrev u_59:=57811402752
abbrev u_60:=596520960
abbrev u_61:=29451093696
abbrev u_62:=238551936
abbrev u_63:=23997186048
abbrev u_64:=61218229824
abbrev u_65:=0x820820820820820820820820820820
abbrev u_66:=19101133440
abbrev u_67:=0x820820820820820820
abbrev u_68:=19068616704
abbrev u_69:=23628177408
abbrev u_70:=323825664
abbrev u_71:=18028175360
abbrev u_72:=40891011072
abbrev u_73:=374867328
abbrev u_74:=72057594037927935
abbrev u_75:=19101125248
abbrev u_76:=1005567680
abbrev u_77:=45255201856
abbrev u_78:=33814218688
abbrev u_79:=18028178048
abbrev u_80:=51118080
abbrev u_81:=647651328
abbrev u_82:=25088061440
abbrev u_83:=374956032
abbrev u_84:=62174531136
abbrev u_85:=45254968384
abbrev u_86:=55630049280
abbrev u_87:=29444014080
abbrev u_88:=29451204288
abbrev u_89:=13962052416
abbrev u_90:=67628687360
abbrev u_91:=54539059200
abbrev u_92:=323749056
abbrev u_93:=54774205632
abbrev u_94:=38177341440
abbrev u_95:=55629840384
abbrev u_96:=102236160
abbrev u_97:=44034165312
abbrev u_98:=988524160
abbrev u_99:=0x20820820820820820820
abbrev u_100:=51266911168
abbrev u_101:=49600513280
abbrev u_102:=67628437376
abbrev u_103:=0x20820820820820820820820
abbrev u_104:=52626197568
abbrev u_105:=53448281152
abbrev u_106:=42540625920
abbrev u_107:=0x7ffffffffffffffffffffff
abbrev u_108:=17994615296
abbrev u_109:=1152921504606846975
abbrev u_110:=0x820820820820820
abbrev u_111:=49085156160
abbrev u_112:=57996214272
abbrev u_113:=37590284480
abbrev u_114:=0x820820820820820820820820
abbrev u_115:=20719862976
abbrev u_116:=32723437440
abbrev u_117:=19327426560
abbrev u_118:=60144225792
abbrev u_119:=53448278016
abbrev u_120:=37590141120
abbrev u_121:=19092471808
abbrev u_122:=40874229760
abbrev u_123:=34905131008
abbrev u_124:=48330181440
abbrev u_125:=31632656192
abbrev u_126:=23997276160
abbrev u_127:=36511940608
abbrev u_128:=27269531200
abbrev u_129:=37590282240
abbrev u_130:=62159588928
abbrev u_131:=35987128320
abbrev u_132:=53435436096
abbrev u_133:=0x820820820820820820820820820
abbrev u_134:=0x20820820820820
abbrev u_135:=0x20820820820820820820820820820820
abbrev u_136:=0x20820820820820820820820820
set_option maxHeartbeats 0 in
lemma s10:SF 16256896 4085 14:=pS 9439872 6817024 33554431 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s11:SF 16519104 4085 14:=pS 9702016 6817088 u_21 0x20 0x1f [(16256896,15)] (I s10 a3)
set_option maxHeartbeats 0 in
lemma s12:SF 67662254016 4085 14:=pS 18263313024 49398940992 u_51 0x20 0x1f [(16519104,15)] (I s11 a3)
set_option maxHeartbeats 0 in
lemma s13:SF u_17 4085 14:=pS u_42 u_43 u_44 0x20 0x1f [(67662254016,15)] (I s12 a3)
set_option maxHeartbeats 0 in
lemma s14:SF u_0 4085 14:=pS u_8 u_11 u_3 0x20 0x1f [(u_17,15)] (I s13 a3)
set_option maxHeartbeats 0 in
lemma s15:SF 16506880 4083 14:=pS 9445376 7061504 2097151 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s16:SF 16773120 4083 14:=pS 9707520 7065600 4294967295 0x20 0x1f [(16506880,15)] (I s15 a3)
set_option maxHeartbeats 0 in
lemma s17:SF 67662508032 4083 14:=pS 18263318528 49399189504 0xffffffffffffffffff 0x20 0x1f [(16773120,15)] (I s16 a3)
set_option maxHeartbeats 0 in
lemma s18:SF u_15 4083 14:=pS u_18 u_35 u_36 0x20 0x1f [(67662508032,15)] (I s17 a3)
set_option maxHeartbeats 0 in
lemma s19:SF u_0 4083 14:=pS u_8 u_11 u_3 0x20 0x1f [(u_15,15)] (I s18 a3)
lemma s20:SF 1073479680 4071 14:=tZ (Y 0x6066476886c970a74b1d21932542952162d7556594) s11
set_option maxHeartbeats 0 in
lemma s21:SF u_19 4071 14:=pS u_57 u_58 u_51 0x20 0x1f [(1073479680,15)] (I s20 a3)
set_option maxHeartbeats 0 in
lemma s22:SF u_15 4071 14:=pS u_18 u_35 u_36 0x20 0x1f [(u_19,15)] (I s21 a3)
set_option maxHeartbeats 0 in
lemma s23:SF u_0 4071 14:=pS u_8 u_11 u_3 0x20 0x1f [(u_15,15)] (I s22 a3)
lemma s24:SF 66588246016 4055 14:=tZ (Y 0x7cd80e84f8908d15535933cd40d) s15
set_option maxHeartbeats 0 in
lemma s25:SF 67662249984 4055 14:=pS 18263310336 49398939648 u_12 0x20 0x1f [(66588246016,15)] (I s24 a3)
set_option maxHeartbeats 0 in
lemma s26:SF u_19 4055 14:=pS u_57 u_58 u_51 0x20 0x1f [(67662249984,15)] (I s25 a3)
set_option maxHeartbeats 0 in
lemma s27:SF u_15 4055 14:=pS u_18 u_35 u_36 0x20 0x1f [(u_19,15)] (I s26 a3)
set_option maxHeartbeats 0 in
lemma s28:SF u_0 4055 14:=pS u_8 u_11 u_3 0x20 0x1f [(u_15,15)] (I s27 a3)
set_option maxHeartbeats 0 in
lemma s29:SF u_119 4023 7:=pS 19067568128 34380709888 262143 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s30:SF u_104 4023 6:=pS 18262263808 34363933760 u_25 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s31:SF u_38 4023 3:=pS 268697600 20971520 15 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s32:SF 35442133056 4023 4:=pS 1082394624 34359738432 255 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s33:SF u_105 4023 9:=pS 19067570176 34380710976 u_12 u_39 0x9258a1 [(u_119,8),(u_104,7),(u_38,4),(35442133056,5)] (I s29 (I s30 (I s31 (I s32 a3))))
lemma s34:SF 22554083328 4023 4:=tZ (Y 0x50658b78618b8175cb8cb2e2) s32
set_option maxHeartbeats 0 in
lemma s35:SF u_59 4023 9:=pS u_68 38742786048 u_12 u_48 0x24961 [(u_119,8),(u_38,4),(22554083328,5)] (I s29 (I s31 (I s34 a3)))
set_option maxHeartbeats 0 in
lemma s36:SF u_92 4023 7:=pS 302252160 21496896 u_25 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s37:SF u_93 4023 8:=pS 18262263936 36511941696 u_21 0x20 0x21 [(u_104,7)] (I s30 a3)
set_option maxHeartbeats 0 in
lemma s38:SF u_40 4023 6:=pS 18523357184 4383047680 u_25 0 0 [] a3
lemma s39:SF u_94 4023 6:=tZ (Y 0x6134d45d679659471965a75a89a69f7e08e0) s38
lemma s40:SF u_120 4023 6:=tZ (Y 0x58670788b6131941d47972d34da5d469f7e08e0) s38
set_option maxHeartbeats 0 in
lemma s41:SF 24702092736 4023 7:=pS 18254921856 6447170880 u_12 0 0 [] a3
lemma s42:SF u_80 4023 3:=tZ (Y 0x593719) s31
lemma s43:SF 786624 4023 3:=tZ (Y 0x6067075931931d3) s31
set_option maxHeartbeats 0 in
lemma s44:SF 59992968640 4023 12:=pS 19102173312 40890795328 u_49 u_52 0x27a289259658e48a2 [(u_105,10),(u_59,10),(u_92,8),(u_93,9),(u_40,7),(u_94,7),(u_120,7),(24702092736,8),(u_80,4),(786624,4),(22554083328,5)] (I s33 (I s35 (I s36 (I s37 (I s38 (I s39 (I s40 (I s41 (I s42 (I s43 (I s34 a3)))))))))))
set_option maxHeartbeats 0 in
lemma s45:SF u_4 3519 13:=pS 18253611008 49392123904 255 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s46:SF u_50 3519 13:=pS u_121 49610227712 u_12 0x20 0x1f [(u_4,14)] (I s45 a3)
set_option maxHeartbeats 0 in
lemma s47:SF u_19 3511 13:=pS u_57 u_58 u_51 0x20 0x1f [(u_50,14)] (I (sM 3511 s46) a3)
set_option maxHeartbeats 0 in
lemma s48:SF u_17 3511 13:=pS u_42 u_43 u_44 0x20 0x1f [(u_19,14)] (I s47 a3)
set_option maxHeartbeats 0 in
lemma q49:RF u_17 4023 13 [u_6]:=pR u_42 u_43 u_44 0x20 0x20 [(59992968640,13)] (I s44 a3)
lemma s50:SF u_17 4023 13:=sSp u_6 3511 s48 q49
set_option maxHeartbeats 0 in
lemma q51:RF u_0 4023 14 [u_2]:=pR u_8 u_11 u_3 0x20 0x20 [(u_17,14)] (I s50 a3)
lemma s52:SF u_0 4023 14:=sSp u_2 4019 (sM 4019 s19) q51
set_option maxHeartbeats 0 in
lemma s53:SF u_81 3959 7:=pS 579870720 67780608 u_25 0 0 [] a3
lemma s54:SF u_60 3959 7:=tZ (Y 0x38c512698) s53
set_option maxHeartbeats 0 in
lemma s55:SF 7518056448 3959 6:=pS 1075060736 6442995712 u_25 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s56:SF u_106 3959 10:=pS 1653874688 40886751232 u_9 u_48 0x238a2 [(u_81,8),(u_60,8),(7518056448,7)] (I s53 (I s54 (I s55 a3)))
set_option maxHeartbeats 0 in
lemma s57:SF u_69 3959 7:=pS 17180925952 6447251456 262143 0 0 [] a3
lemma s58:SF u_70 3959 6:=tZ (Y 0x38c50d40c80c3525927d231849979c61c) s55
lemma s59:SF 7635468288 3959 6:=tZ (Y 0x60c64d68e) s55
set_option maxHeartbeats 0 in
lemma s60:SF u_82 3959 10:=pS 18556919808 6531141632 u_9 u_48 0x238e2 [(u_69,8),(u_70,7),(7635468288,7)] (I s57 (I s58 (I s59 a3)))
lemma s61:SF 53700403200 3959 7:=tZ (Y 0x44e5d48e0) s57
set_option maxHeartbeats 0 in
lemma s62:SF u_28 3959 10:=pS u_71 u_122 u_9 u_48 0x228a2 [(u_69,8),(u_81,8),(53700403200,8)] (I s57 (I s53 (I s61 a3)))
set_option maxHeartbeats 0 in
lemma s63:SF 42540466176 3959 8:=pS 1653866496 40886599680 u_21 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s64:SF 20406153216 3959 6:=pS 18253881344 2152271872 u_25 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s65:SF u_95 3959 7:=pS 19101122560 36528717824 u_12 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s66:SF u_96 3959 3:=pS 34603008 67633152 15 0 0 [] a3
lemma s67:SF u_80 3959 3:=tZ (Y 0x512698) s66
lemma s68:SF u_45 3959 3:=tZ (Y 0x64d691354517457) s66
set_option maxHeartbeats 0 in
lemma s69:SF u_22 3959 12:=pS u_18 u_72 u_1 u_46 0xa28a24965963924921861 [(u_106,11),(u_82,11),(u_28,11),(u_60,8),(u_69,8),(53700403200,8),(42540466176,9),(7518056448,7),(20406153216,7),(u_70,7),(u_95,8),(u_96,4),(u_80,4),(u_45,4)] (I s56 (I s60 (I s62 (I s54 (I s57 (I s61 (I s63 (I s55 (I s64 (I s58 (I s65 (I s66 (I s67 (I s68 a3))))))))))))))
set_option maxHeartbeats 0 in
lemma s70:SF u_5 3455 13:=pS 838860800 218103808 511 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s71:SF u_50 3455 13:=pS u_121 49610227712 u_12 0x20 0x1f [(u_5,14)] (I s70 a3)
set_option maxHeartbeats 0 in
lemma s72:SF u_19 3447 13:=pS u_57 u_58 u_51 0x20 0x1f [(u_50,14)] (I (sM 3447 s71) a3)
set_option maxHeartbeats 0 in
lemma s73:SF u_15 3447 13:=pS u_18 u_35 u_36 0x20 0x1f [(u_19,14)] (I s72 a3)
set_option maxHeartbeats 0 in
lemma q74:RF u_15 3959 13 [u_6]:=pR u_18 u_35 u_36 0x20 0x20 [(u_22,13)] (I s69 a3)
lemma s75:SF u_15 3959 13:=sSp u_6 3447 s73 q74
set_option maxHeartbeats 0 in
lemma q76:RF u_0 3959 14 [4032]:=pR u_8 u_11 u_3 0x20 0x20 [(u_15,14)] (I s75 a3)
lemma s77:SF u_0 3959 14:=sSp 4032 3957 (sM 3957 s14) q76
set_option maxHeartbeats 0 in
lemma s78:SF u_29 3319 14:=pS 9699328 6815744 511 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s79:SF 67662249984 3319 14:=pS 18263310336 49398939648 u_12 0x20 0x1f [(u_29,15)] (I s78 a3)
set_option maxHeartbeats 0 in
lemma s80:SF u_19 3319 14:=pS u_57 u_58 u_51 0x20 0x1f [(67662249984,15)] (I s79 a3)
set_option maxHeartbeats 0 in
lemma s81:SF u_15 3319 14:=pS u_18 u_35 u_36 0x20 0x1f [(u_19,15)] (I s80 a3)
set_option maxHeartbeats 0 in
lemma s82:SF u_0 3319 14:=pS u_8 u_11 u_3 0x20 0x1f [(u_15,15)] (I s81 a3)
set_option maxHeartbeats 0 in
lemma s83:SF u_4 2815 14:=pS 18253611008 49392123904 255 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s84:SF u_50 2815 14:=pS u_121 49610227712 u_12 0x20 0x1f [(u_4,15)] (I s83 a3)
set_option maxHeartbeats 0 in
lemma s85:SF u_19 2807 14:=pS u_57 u_58 u_51 0x20 0x1f [(u_50,15)] (I (sM 2807 s84) a3)
set_option maxHeartbeats 0 in
lemma s86:SF u_15 2807 14:=pS u_18 u_35 u_36 0x20 0x1f [(u_19,15)] (I s85 a3)
set_option maxHeartbeats 0 in
lemma s87:SF u_0 2807 14:=pS u_8 u_11 u_3 0x20 0x1f [(u_15,15)] (I s86 a3)
lemma s88:SF u_5 1791 14:=tZ (Y 0x6126536946d57167574d25545945d4) s78
set_option maxHeartbeats 0 in
lemma s89:SF u_50 1791 14:=pS u_121 49610227712 u_12 0x20 0x1f [(u_5,15)] (I s88 a3)
set_option maxHeartbeats 0 in
lemma s90:SF u_19 1783 14:=pS u_57 u_58 u_51 0x20 0x1f [(u_50,15)] (I (sM 1783 s89) a3)
set_option maxHeartbeats 0 in
lemma s91:SF u_15 1783 14:=pS u_18 u_35 u_36 0x20 0x1f [(u_19,15)] (I s90 a3)
set_option maxHeartbeats 0 in
lemma s92:SF u_0 1783 14:=pS u_8 u_11 u_3 0x20 0x1f [(u_15,15)] (I s91 a3)
lemma s93:SF u_73 3831 7:=tZ (Y 0x206512698) s36
lemma s94:SF u_83 3831 7:=tZ (Y 0x34638740a1c6512698) s36
set_option maxHeartbeats 0 in
lemma s95:SF 10119552 3831 6:=pS 9447552 672000 u_25 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s96:SF 886263040 3831 7:=pS 814745600 71517440 u_12 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s97:SF 920350080 3831 10:=pS 848308352 72041728 u_26 u_39 0x8a38a2 [(u_73,8),(u_83,8),(10119552,7),(886263040,8)] (I s93 (I s94 (I s95 (I s96 a3))))
lemma s98:SF 784001920 3831 10:=tZ (Y 0x64768870924a74b40f59529b) s97
lemma s99:SF u_62 3831 7:=tZ (Y 0x20664760670924a51259568629b) s36
lemma s100:SF 3728256 3831 7:=tZ (Y 0x20664760670924a1cd18e28f3524945953953d5) s36
lemma s101:SF 1573248 3831 3:=tZ (Y 0x7076081d2593494213) s31
lemma s102:SF u_33 3831 3:=tZ (Y 0x608709212494595255) s31
lemma s103:SF 1597440 3831 3:=tZ (Y 0x70d60e352593494393) s31
set_option maxHeartbeats 0 in
lemma s104:SF 32723560320 3831 11:=pS 17482916480 15240643840 u_107 u_34 0x279e78e38e3 [(u_83,8),(u_73,8),(u_62,8),(3728256,8),(1573248,4),(u_33,4),(1597440,4)] (I s94 (I s93 (I s99 (I s100 (I s101 (I s102 (I s103 a3)))))))
set_option maxHeartbeats 0 in
lemma s105:SF 56720624896 3831 8:=pS 17994614784 38726010112 u_21 0 0 [] a3
lemma s106:SF u_40 3831 6:=tZ (Y 0x48758860b68d70e7915c78134c888744b38d) s95
set_option maxHeartbeats 0 in
lemma s107:SF u_59 3831 8:=pS u_68 38742786048 u_12 0x20 0x21 [(u_40,7)] (I s106 a3)
lemma s108:SF 47994374912 3831 7:=tZ (Y 0x68870924a74b54e6d081158e84e2908d0391411) s96
lemma s109:SF u_53 3831 3:=tZ (Y 0x51281889c) s31
lemma s110:SF u_54 3831 3:=tZ (Y 0x512698) s31
set_option maxHeartbeats 0 in
lemma s111:SF u_10 3831 11:=pS u_24 u_37 u_1 u_34 0x279e78e48a2 [(56720624896,9),(u_59,9),(u_40,7),(47994374912,8),(u_33,4),(u_53,4),(u_54,4)] (I s105 (I s107 (I s106 (I s108 (I s102 (I s109 (I s110 a3)))))))
lemma s112:SF u_63 3831 7:=tZ (Y 0x5066877ca812593486898719607) s36
abbrev L113:List (ℕ×ℕ):=[(920350080,11),(784001920,11),(32723560320,12),(u_10,12),(u_63,8),(u_62,8),(3728256,8)]
def I113:List J:=[⟨4032,0x1fffffffff00000000000001ffff,0x600c00e00600700380300300e0000000000204008000410070e7,0x1fffffffff000000000000018f18,0x600c00e00600700380300300ffffffffff020400800041018f18,0x600c00e00600700380300300e000000000020400800041000000,16777216,0,16777216,0x1040041041⟩,⟨u_2,0xffe000000000000000000000fe0000,0x780f00f00780f803c03c03c00000f01e01f0408210020823e8100,0xffe000000000000000000000c00000,0x780f00f00780f803c03c03cffe00f01e01f040821002082c08100,0x780f00f00780f803c03c03c00000f01e01f040821002082008100,0x41040000,0,0x41040000,0x1000001041⟩,⟨u_5,0x3fffffffff0000000000000000000000003fffc0000000000,0xe018000000000001c00c00c01c03801803800011dc380820000400,0x3fffffffff000000000000000000000000223c40000000000,0xe01803fffffffff1c00c00c01c0380180380001223c40820000400,0xe018000000000001c00c00c01c0380180380001000000820000400,0x1000000000,0,0x1000000000,0x41041041⟩,⟨u_4,0xfffffc000000000000000000000000000000fffc00000000000000,0x3801e01c00e00700f00e01c00e01c00f1e200421000810810,0xfffffc0000000000000000000000000000000e1c00000000000000,0xffffff801e01c00e00700f00e01c00e01c000e1e00421000810810,0x3801e01c00e00700f00e01c00e01c00000200421000810810,0x1040000041,0,0x1040000041,17043456⟩,⟨1090785344,0x1ffc000000000000000fff00000000000001fc0000003f000000,0x20a00001200a009044845000042081082081001c44080023021021,0x1ffc000000000000000fff00000000000001e00000001c000000,0x20bffc01200a009044845fff04208108208101e04408001c021021,0x20a00001200a009044845000042081082081000044080000021021,0x1041001041,0,0x1041001041,262144⟩,⟨2181570688,0x1fff000000000ffe000001fff0000007c0000fe001f,0x80100900280000200100100000410220000102000444104c00018,0x1fff000000000ffe000001fff0000003800003e0007,0x80100900281fff200100100ffe410221fff1020003841043e0007,0x80100900280000200100100000410220000102000004104000000,262144,0,262144,0x1041001041⟩,⟨8726282752,0xffe000000000000000000fe0,0x921222240920920910288488511224000a24408110208208080f00,0xffe0000000000000000000e0,0x921222240920920910288488511224ffea244081102082080800e0,0x921222240920920910288488511224000a24408110208208080000,16777217,0,16777217,0x1040041040⟩,⟨17452565504,0xffe000001ffe000000000000000000000000fe001f800000000000,0x4484880002440220120120280480480480e0003810410104084,0xffe000001ffe000000000000000000000000f0001c000000000000,0xffe448489ffe244022012012028048048048f0001c010410104084,0x448488000244022012012028048048048000000010410104084,0x1040000040,0,0x1040000040,17043457⟩,⟨u_123,0x3ffe000000fff800000001fff0000000003e003e00001f000,0x40080001041080000420820800000811010810220022000218000,0x3ffe000000fff800000001fff0000000001c001c000007000,0x40083fff041080fffc20820801fff8110108101c001c000207000,0x40080001041080000420820800000811010810000000000200000,0x1041001000,0,0x1041001000,262209⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hI113:I113=j4 u_0 u_8 L113 (B 3831):=by rfl
abbrev f113 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_0 u_8 u_11 u_3 u_34 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r113:List h7:=r5 u_3 u_34 0x269a68a28e3 14 [u_13,u_20,u_6,u_7,u_14,u_4,u_5,u_2,4032] u_0 I113
lemma c113:d0 u_0 u_8 u_11 u_3 u_34 0x269a68a28e3 14 L113=true:=by decide +kernel
abbrev o113k:List (Bool×h7):=(r113).flatMap (fun s=>p0 u_0 u_3 u_34 13 (true,s))
abbrev o113k2:List (Bool×h7):=(o113k).flatMap (p0 u_0 u_3 u_34 12)
set_option maxHeartbeats 0 in
lemma o113s2_0:((o113k2).take 8).all (f113 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o113s2_1:(((o113k2).drop 8).take 11).all (f113 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o113s2_2:(((o113k2).drop 19).take 6).all (f113 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o113s2_3:(((o113k2).drop 25).take 7).all (f113 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o113s2_4:(((o113k2).drop 32).take 5).all (f113 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o113s2_5:(((o113k2).drop 37).take 4).all (f113 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o113s2_6:(((o113k2).drop 41).take 3).all (f113 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o113s2_7:(((o113k2).drop 44).take 2).all (f113 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o113s2_8:(((o113k2).drop 46).take 7).all (f113 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o113s2_9:(((o113k2).drop 53).take 3).all (f113 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o113s2_10:(((o113k2).drop 56).take 6).all (f113 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o113s2_11:(((o113k2).drop 62).take 1).all (f113 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o113s2_12:(((o113k2).drop 63).take 3).all (f113 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o113s2_13:(((o113k2).drop 66).take 5).all (f113 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o113s2_14:(((o113k2).drop 71).take 6).all (f113 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o113s2_15:(((o113k2).drop 77).take 2).all (f113 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o113s2_16:(((o113k2).drop 79).take 2).all (f113 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o113s2_17:(((o113k2).drop 81).take 3).all (f113 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o113s2_18:(((o113k2).drop 84).take 2).all (f113 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o113s2_19:(((o113k2).drop 86).take 2).all (f113 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o113s2_20:(((o113k2).drop 88).take 13).all (f113 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o113s2_21:(((o113k2).drop 101).take 4).all (f113 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o113s2_22:(((o113k2).drop 105).take 8).all (f113 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o113s2_23:(((o113k2).drop 113).take 1).all (f113 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o113s2_24:(((o113k2).drop 114).take 5).all (f113 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o113s2_25:(((o113k2).drop 119).take 6).all (f113 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o113s2_26:(((o113k2).drop 125).take 6).all (f113 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o113s2_27:(((o113k2).drop 131).take 6).all (f113 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o113s2_28:(((o113k2).drop 137).take 1).all (f113 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o113s2_d29:((o113k2).drop 138).all (f113 12)=true:=by decide +kernel
lemma o113s2:(o113k2).all (f113 12)=true:=I9 o113s2_0 (n7 o113s2_1 (n7 o113s2_2 (n7 o113s2_3 (n7 o113s2_4 (n7 o113s2_5 (n7 o113s2_6 (n7 o113s2_7 (n7 o113s2_8 (n7 o113s2_9 (n7 o113s2_10 (n7 o113s2_11 (n7 o113s2_12 (n7 o113s2_13 (n7 o113s2_14 (n7 o113s2_15 (n7 o113s2_16 (n7 o113s2_17 (n7 o113s2_18 (n7 o113s2_19 (n7 o113s2_20 (n7 o113s2_21 (n7 o113s2_22 (n7 o113s2_23 (n7 o113s2_24 (n7 o113s2_25 (n7 o113s2_26 (n7 o113s2_27 (n7 o113s2_28 o113s2_d29))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o113s:(o113k).all (f113 13)=true:=X6 u_0 u_8 u_11 u_3 u_34 10 o113k (by decide +kernel) o113s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o113:(r113).all (fun s=>!j8 u_0 u_8 u_11 u_3 u_34 14 true s.ls s.pz s.ws)=true:=P9 u_0 u_8 u_11 u_3 u_34 11 r113 (by decide +kernel) o113s
lemma q113:RF u_0 3831 14 [u_13,u_20,u_6,u_7,u_14,u_4,u_5,u_2,4032]:=pRL hI113 c113 (I s97 (I s98 (I s104 (I s111 (I s112 (I s99 (I s100 a3))))))) o113
lemma q114:RF u_0 3831 14 [u_20,u_6,u_7,u_14,u_4,u_5,u_2,4032]:=rSp u_13 1783 s92 q113
lemma q115:RF u_0 3831 14 [u_6,u_7,u_14,u_4,u_5,u_2,4032]:=rSp u_20 2807 s87 q114
lemma q116:RF u_0 3831 14 [u_7,u_14,u_4,u_5,u_2,4032]:=rSp u_6 3319 s82 q115
lemma q117:RF u_0 3831 14 [u_14,u_4,u_5,u_2,4032]:=rSp u_7 3703 (sM 3703 s77) q116
lemma q118:RF u_0 3831 14 [u_4,u_5,u_2,4032]:=rSp u_14 3767 (sM 3767 s52) q117
lemma q119:RF u_0 3831 14 [u_5,u_2,4032]:=rSp u_4 3799 (sM 3799 s28) q118
lemma q120:RF u_0 3831 14 [u_2,4032]:=rSp u_5 3815 (sM 3815 s23) q119
lemma q121:RF u_0 3831 14 [4032]:=rSp u_2 3827 (sM 3827 s19) q120
lemma q122:RF u_0 3831 14 []:=rSp 4032 3829 (sM 3829 s14) q121
lemma s123:SF u_0 3831 14:=g6 q122
lemma s124:SF 30072112896 3575 7:=tZ (Y 0x38834940a20955385f) s57
set_option maxHeartbeats 0 in
lemma s125:SF u_64 3575 8:=pS 18262264320 42955965504 u_21 0 0 [] a3
lemma s126:SF u_124 3575 8:=tZ (Y 0x60668864974b1934d52152d585f) s63
set_option maxHeartbeats 0 in
lemma s127:SF 65514245952 3575 10:=pS 18263312896 47250933056 u_74 u_48 0x21862 [(30072112896,8),(u_64,9),(u_124,9)] (I s124 (I s125 (I s126 a3)))
lemma s128:SF 425985600 3575 7:=tZ (Y 0x38634940a1895124935538187db89c61b) s57
set_option maxHeartbeats 0 in
lemma s129:SF 62174527488 3575 8:=pS 19067568128 43106959360 u_21 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s130:SF u_84 3575 10:=pS 19067570688 43106960448 u_26 u_48 0x21862 [(425985600,8),(u_64,9),(62174527488,9)] (I s128 (I s125 (I s129 a3)))
lemma s131:SF 477103872 3575 7:=tZ (Y 0x38834940a20955381a7db89c69b) s57
set_option maxHeartbeats 0 in
lemma s132:SF 65446871040 3575 7:=pS 17994612736 47452258304 u_12 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s133:SF u_47 3575 10:=pS u_108 47452259584 u_9 u_48 0x228a2 [(30072112896,8),(477103872,8),(65446871040,8)] (I s124 (I s131 (I s132 a3)))
set_option maxHeartbeats 0 in
lemma s134:SF u_125 3575 10:=pS 18523357696 13109298496 u_109 0x820 0x8a2 [(425985600,8),(30072112896,8)] (I s128 (I s124 a3))
lemma s135:SF 31632654336 3575 7:=tZ (Y 0x5d28d881a85b89c61d75e) s132
lemma s136:SF u_33 3575 3:=tZ (Y 0x6886492134d5) s66
lemma s137:SF 2359872 3575 3:=tZ (Y 0x6866495121932524d5) s66
set_option maxHeartbeats 0 in
lemma s138:SF u_10 3575 12:=pS u_24 u_37 u_1 u_110 0xa289238e4861861 [(65514245952,11),(u_84,11),(u_47,11),(u_125,11),(425985600,8),(u_124,9),(62174527488,9),(31632654336,8),(u_33,4),(2359872,4)] (I s127 (I s130 (I s133 (I s134 (I s128 (I s126 (I s129 (I s135 (I s136 (I s137 a3))))))))))
set_option maxHeartbeats 0 in
lemma s139:SF u_17 3447 13:=pS u_42 u_43 u_44 0x20 0x1f [(u_19,14)] (I s72 a3)
set_option maxHeartbeats 0 in
lemma q140:RF u_17 3575 13 [u_7]:=pR u_42 u_43 u_44 0x20 0x20 [(u_10,13)] (I s138 a3)
lemma s141:SF u_17 3575 13:=sSp u_7 3447 s139 q140
set_option maxHeartbeats 0 in
lemma q142:RF u_0 3575 14 [u_2]:=pR u_8 u_11 u_3 0x20 0x20 [(u_17,14)] (I s141 a3)
lemma s143:SF u_0 3575 14:=sSp u_2 3571 (sM 3571 s19) q142
lemma s144:SF u_40 3063 7:=tZ (Y 0x48d58e6115cd7134ce78d81939a35a89d75a699) s53
lemma s145:SF u_69 3063 7:=tZ (Y 0x88d8ce7d03915935d4460) s61
lemma s146:SF 20724920320 3063 8:=tZ (Y 0x30634940a4cb28688958625284b61554665779749c2d78df717) s125
set_option maxHeartbeats 0 in
lemma s147:SF u_82 3063 10:=pS 18556919808 6531141632 u_9 u_48 0x218a2 [(u_40,8),(u_69,8),(20724920320,9)] (I s144 (I s145 (I s146 a3)))
lemma s148:SF u_55 3063 7:=tZ (Y 0x58d70e8118934cd8d964e391) s53
lemma s149:SF 53700403200 3063 7:=tZ (Y 0x88d44e7d080e5935d48ce) s57
lemma s150:SF u_70 3063 6:=tZ (Y 0x40c88d58c3527d34cc31879949c619) s64
lemma s151:SF u_38 3063 3:=tZ (Y 0x512493593698619719) s66
lemma s152:SF u_53 3063 3:=tZ (Y 0x59381989a699) s66
lemma s153:SF u_41 3063 3:=tZ (Y 0x5935d48998da) s66
lemma s154:SF u_54 3063 3:=tZ (Y 0x593719) s66
abbrev L155:List (ℕ×ℕ):=[(u_82,11),(u_55,8),(u_40,8),(53700403200,8),(u_69,8),(u_70,7),(u_38,4),(u_53,4),(u_41,4),(u_54,4)]
def I155:List J:=[⟨225280,0x3e000000003f,0xe3870e3c38e1c0108880844f,0x3e0000000030,0xe3870e3c38e1fe1088808470,0xe3870e3c38e1c01088808440,0x41041000001040,0,0x41041000001040,0x41040001⟩,⟨922746880,0x7ffffc000000007ff80000,0x610000000c1020c0136302200,0x7ffffc0000000049c80000,0x6107ffffcc1020c0149c82200,0x610000000c1020c0100002200,0x1040001040000,0,0x1040001040000,0x40001040001041⟩,⟨59055800320,0x7ff800000000001ff80000000,0x60e183061c31ce40444020,0x7ff8000000000003180000000,0x7ffe0e183061c3031c0444020,0x60e183061c300040444020,0x40001040000000,0,0x40001040000000,0x1040001041041⟩,⟨1090785280,0x1f800000001fc00f800003c0,0x2200102044920040192100241,0x1f800000001fc00e00000180,0x23f810204493fc40e12100181,0x2200102044920040012100001,0x41040001040040,0,0x41040001040040,0x1040001001⟩,⟨2181570560,0x1fc00003e000078003f,0x10428300102040042004908b0,0x1fc00003e000030000f,0x1042831fd02043e420031088f,0x1042830010204004200010880,0x41041000001040,0,0x41041000001040,0x41040001⟩,⟨4363141120,0x7e0000000007c00,0x450c2448a900a588424206402,0x7e0000000001800,0x450c2448a97ea588424201802,0x450c2448a900a588424200002,0x1001040040000,0,0x1001040040000,0x40040001001041⟩,⟨34905128960,0x7f0003f800000078078000,0x820089200491210848048008,0x7f0003f800000030030000,0x827f8923fc91210830030008,0x820089200491210800000008,0x40041041001001,0,0x40041041001001,0x1000000040040⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hI155:I155=j4 u_22 u_18 L155 (B 3063):=by rfl
abbrev f155 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_22 u_18 u_72 u_1 u_110 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r155:List h7:=r5 u_1 u_110 0xa28a28964924921 12 [] u_22 I155
lemma c155:d0 u_22 u_18 u_72 u_1 u_110 0xa28a28964924921 12 L155=true:=by decide +kernel
abbrev o155k:List (Bool×h7):=(r155).flatMap (fun s=>p0 u_22 u_1 u_110 11 (true,s))
set_option maxHeartbeats 0 in
lemma o155s_0:((o155k).take 2).all (f155 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o155s_1:(((o155k).drop 2).take 5).all (f155 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o155s_2:(((o155k).drop 7).take 6).all (f155 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o155s_3:(((o155k).drop 13).take 2).all (f155 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o155s_4:(((o155k).drop 15).take 12).all (f155 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o155s_d5:((o155k).drop 27).all (f155 11)=true:=by decide +kernel
lemma o155s:(o155k).all (f155 11)=true:=I9 o155s_0 (n7 o155s_1 (n7 o155s_2 (n7 o155s_3 (n7 o155s_4 o155s_d5))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o155:(r155).all (fun s=>!j8 u_22 u_18 u_72 u_1 u_110 12 true s.ls s.pz s.ws)=true:=P9 u_22 u_18 u_72 u_1 u_110 9 r155 (by decide +kernel) o155s
lemma s155:SF u_22 3063 12:=pSL hI155 c155 (I s147 (I s148 (I s144 (I s149 (I s145 (I s150 (I s151 (I s152 (I s153 (I s154 a3)))))))))) o155
set_option maxHeartbeats 0 in
lemma s156:SF u_4 2559 13:=pS 18253611008 49392123904 255 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s157:SF u_50 2559 13:=pS u_121 49610227712 u_12 0x20 0x1f [(u_4,14)] (I s156 a3)
set_option maxHeartbeats 0 in
lemma s158:SF u_19 2551 13:=pS u_57 u_58 u_51 0x20 0x1f [(u_50,14)] (I (sM 2551 s157) a3)
set_option maxHeartbeats 0 in
lemma s159:SF u_15 2551 13:=pS u_18 u_35 u_36 0x20 0x1f [(u_19,14)] (I s158 a3)
set_option maxHeartbeats 0 in
lemma q160:RF u_15 3063 13 [u_6]:=pR u_18 u_35 u_36 0x20 0x20 [(u_22,13)] (I s155 a3)
lemma s161:SF u_15 3063 13:=sSp u_6 2551 s159 q160
set_option maxHeartbeats 0 in
lemma q162:RF u_0 3063 14 [4032]:=pR u_8 u_11 u_3 0x20 0x20 [(u_15,14)] (I s161 a3)
lemma s163:SF u_0 3063 14:=sSp 4032 3061 (sM 3061 s14) q162
lemma s164:SF u_105 2039 9:=tZ (Y 0x80668a50b79218b6164978d675c5dc89c) s35
lemma s165:SF u_95 2039 9:=tZ (Y 0x4c664a7cb7926164978d62ca75c5dc89c) s33
lemma s166:SF 9177280 2039 4:=tZ (Y 0x8c62c75c7792193487) s32
set_option maxHeartbeats 0 in
lemma s167:SF 732695232 2039 8:=pS 579078784 153616448 u_12 0x20 0x23 [(9177280,5)] (I s166 a3)
set_option maxHeartbeats 0 in
lemma s168:SF 971247168 2039 8:=pS 813959680 157287488 u_21 0 0 [] a3
lemma s169:SF 869010624 2039 8:=tZ (Y 0x6066472896c974b595709) s167
set_option maxHeartbeats 0 in
lemma s170:SF 988286592 2039 7:=pS 847252096 141034496 u_12 0 0 [] a3
lemma s171:SF 10750528 2039 4:=tZ (Y 0x8c62c95c9792195489) s32
lemma s172:SF 834928640 2039 4:=tZ (Y 0x58660b7924978cb2dc5dd71d) s32
set_option maxHeartbeats 0 in
lemma s173:SF 1005326016 2039 10:=pS 847514240 157811776 u_74 0x820820820 0x9658a1861 [(732695232,9),(971247168,9),(869010624,9),(988286592,8),(10750528,5),(834928640,5)] (I s167 (I s168 (I s169 (I s170 (I s171 (I s172 a3))))))
lemma s174:SF u_120 2039 6:=tZ (Y 0x8c68871ca78b5d259329f) s30
lemma s175:SF u_94 2039 6:=tZ (Y 0x4c660a64b5d25867468ca88b7862c629f7c6) s30
lemma s176:SF u_97 2039 6:=tZ (Y 0x8c688924a78b5d25952a1) s30
lemma s177:SF 596377600 2039 4:=tZ (Y 0x4c660b7924978cb2d95dd65d) s32
set_option maxHeartbeats 0 in
lemma s178:SF 46903593664 2039 10:=pS 1652820608 45250773056 u_26 0x20820820 0x258e38e1 [(732695232,9),(u_120,7),(u_94,7),(u_97,7),(596377600,5)] (I s167 (I s174 (I s175 (I s176 (I s177 a3)))))
lemma s179:SF u_64 2039 8:=tZ (Y 0x8c62478877ca78b5d255359384a) s37
lemma s180:SF u_41 2039 3:=tZ (Y 0x5d28988dc718) s31
set_option maxHeartbeats 0 in
lemma s181:SF 63265312384 2039 9:=pS 18027121280 45238191104 u_26 0x820 0x961 [(988286592,8),(u_41,4)] (I s170 (I s180 a3))
set_option maxHeartbeats 0 in
lemma s182:SF u_27 2039 12:=pS u_75 u_85 u_49 u_110 0xa258a38e38618a2 [(u_105,10),(u_95,10),(1005326016,11),(46903593664,11),(869010624,9),(u_64,9),(971247168,9),(63265312384,10),(u_97,7),(u_41,4)] (I s164 (I s165 (I s173 (I s178 (I s169 (I s179 (I s168 (I s181 (I s176 (I s180 a3))))))))))
set_option maxHeartbeats 0 in
lemma s183:SF u_17 1783 13:=pS u_42 u_43 u_44 0x20 0x1f [(u_19,14)] (I (sW 1783 s90) a3)
set_option maxHeartbeats 0 in
lemma q184:RF u_17 2039 13 [u_16]:=pR u_42 u_43 u_44 0x20 0x20 [(u_27,13)] (I s182 a3)
lemma s185:SF u_17 2039 13:=sSp u_16 1783 s183 q184
set_option maxHeartbeats 0 in
lemma q186:RF u_0 2039 14 [u_2]:=pR u_8 u_11 u_3 0x20 0x20 [(u_17,14)] (I s185 a3)
lemma s187:SF u_0 2039 14:=sSp u_2 2035 (sM 2035 s19) q186
set_option maxHeartbeats 0 in
lemma s188:SF u_55 4087 6:=pS 17994612736 38726008832 u_25 0 0 [] a3
lemma s189:SF u_40 4087 6:=tZ (Y 0x5d28d881a89c61d75e) s188
set_option maxHeartbeats 0 in
lemma s190:SF u_38 4087 3:=pS 268697600 20971520 15 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s191:SF u_59 4087 8:=pS u_68 38742786048 u_12 u_48 0x24861 [(u_55,7),(u_40,7),(u_38,4)] (I s188 (I s189 (I s190 a3)))
set_option maxHeartbeats 0 in
lemma s192:SF 15728640 3319 8:=pS 9437184 6291456 15 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s193:SF 11796480 3255 8:=pS 9699328 2097152 7 0 0 [] a3
lemma s194:SF 7602176 2231 8:=tZ (Y 0x5125d2) s192
set_option maxHeartbeats 0 in
lemma s195:SF 15990784 183 9:=pS 9699328 6291456 63 0 0 [] a3
set_option maxHeartbeats 0 in
lemma q196:RF 15990784 2231 9 [u_13]:=pR 9699328 6291456 63 0x20 0x20 [(7602176,9)] (I s194 a3)
lemma s197:SF 15990784 2231 9:=sSp u_13 183 s195 q196
set_option maxHeartbeats 0 in
lemma q198:RF 15990784 3255 9 [u_20]:=pR 9699328 6291456 63 0x20 0x20 [(11796480,9)] (I s193 a3)
lemma s199:SF 15990784 3255 9:=sSp u_20 2231 s197 q198
set_option maxHeartbeats 0 in
lemma q200:RF 15990784 3319 9 [u_14]:=pR 9699328 6291456 63 0x20 0x20 [(15728640,9)] (I s192 a3)
lemma s201:SF 15990784 3319 9:=sSp u_14 3255 s199 q200
set_option maxHeartbeats 0 in
lemma s202:SF 65514242048 3319 9:=pS 18263310336 47250931712 33554431 0x20 0x1f [(15990784,10)] (I s201 a3)
set_option maxHeartbeats 0 in
lemma s203:SF 66537652224 3319 9:=pS u_68 47469035520 u_74 0x20 0x1f [(65514242048,10)] (I s202 a3)
set_option maxHeartbeats 0 in
lemma q204:RF 66537652224 3575 9 [u_16]:=pR u_68 47469035520 u_74 0x20 0x20 [(62174527488,9)] (I s129 a3)
lemma s205:SF 66537652224 3575 9:=sSp u_16 3319 s203 q204
set_option maxHeartbeats 0 in
lemma q206:RF 66537652224 4087 9 [u_6]:=pR u_68 47469035520 u_74 0x20 0x20 [(u_59,9)] (I s191 a3)
lemma s207:SF 66537652224 4087 9:=sSp u_6 3575 s205 q206
set_option maxHeartbeats 0 in
lemma s208:SF u_64 4087 7:=pS 18262264320 42955965504 u_21 0 0 [] a3
lemma s209:SF 2359872 4087 3:=tZ (Y 0x606709595195255) s190
lemma s210:SF u_41 4087 3:=tZ (Y 0x5d28988dc718) s190
set_option maxHeartbeats 0 in
lemma s211:SF u_84 4087 9:=pS 19067570688 43106960448 u_26 u_39 0x965961 [(u_64,8),(2359872,4),(u_41,4),(u_38,4)] (I s208 (I s209 (I s210 (I s190 a3))))
set_option maxHeartbeats 0 in
lemma q212:RF 65446871040 4087 7 [u_6]:=pR 17994612736 47452258304 u_12 0x20 0x20 [(u_55,7)] (I s188 a3)
lemma s213:SF 65446871040 4087 7:=sSp u_6 3575 s132 q212
lemma s214:SF u_54 4087 3:=tZ (Y 0x512698) s190
lemma s215:SF u_33 4087 3:=tZ (Y 0x608709212494595255) s190
set_option maxHeartbeats 0 in
lemma s216:SF u_47 4087 9:=pS u_108 47452259584 u_9 0x20820820 0x25965862 [(u_55,7),(65446871040,8),(u_54,4),(u_41,4),(u_33,4)] (I s188 (I s213 (I s214 (I s210 (I s215 a3)))))
lemma s217:SF 31632654336 4087 7:=tZ (Y 0x5d28d881a85b89c61d75e) s213
set_option maxHeartbeats 0 in
lemma s218:SF u_111 4087 8:=pS 1620314624 47464841536 u_9 0x20 0x24 [(u_33,4)] (I s215 a3)
lemma s219:SF u_53 4087 3:=tZ (Y 0x51281889c) s190
lemma s220:SF 11537152 2039 4:=tZ (Y 0x2068c62c95c9252794195) s32
set_option maxHeartbeats 0 in
lemma q221:RF 11537152 4087 4 [u_13]:=pR 9439744 2097408 255 0x20 0x20 [(u_33,4)] (I s215 a3)
lemma s222:SF 11537152 4087 4:=sSp u_13 2039 s220 q221
lemma s223:SF 886046720 4087 4:=tZ (Y 0x58868970b75554820924b) s222
lemma s224:SF 22554083328 4087 4:=tZ (Y 0x48858978b5c8815549888209) s222
set_option maxHeartbeats 0 in
lemma s225:SF 40358903808 4087 5:=pS 1620312064 38738591744 u_25 0 0 [] a3
abbrev L226:List (ℕ×ℕ):=[(u_59,9),(66537652224,10),(u_84,10),(u_47,10),(u_40,7),(31632654336,8),(u_64,8),(u_111,9),(u_33,4),(u_53,4),(u_41,4),(u_54,4),(u_38,4),(2359872,4),(11537152,5),(886046720,5),(22554083328,5),(40358903808,6)]
def I226:List J:=[⟨3904,0x1ffe00000003ff,0x61870c1c30600010804045c7,0x1ffe0000000238,0x61870c1c307ffe1080404638,0x61870c1c3060001080404400,0x41040001041040000041000041,0,0x41040001041040000041000041,0x1040000001041000041000⟩,⟨1023410176,0x7ffc00000000007fc00000,0x7180000e0c1870c013f022010,0x7ffc000000000040c00000,0x7187ffce0c1870c0140c22010,0x7180000e0c1870c0100022010,0x1001040001041001000000000,0,0x1001040001041001000000000,0x40040001040000040041041041⟩,⟨65498251264,0x7ff800000000001ff80000000,0x60e3030e1831ce40240220,0x7ff8000000000003180000000,0x7ffe0e3030e183031c0240220,0x60e3030e18300040240220,0x41041040001000000000000,0,0x41041040001000000000000,0x41000000001040041041041041⟩,⟨1090781248,0x1f8000000fe0000f80003c00,0x1200104245001040189002441,0x1f8000000fe0000e00001800,0x13f8104245fe1040e09001841,0x1200104245001040009000041,0x41000041041000000040000,0,0x41000041041000000040000,0x41000041000000041041001041⟩,⟨4363124992,0x3f00000000007c000,0x248a2294802aa184212064082,0x3f000000000018000,0x248a2294bf2aa184212018082,0x248a2294802aa184212000082,0x41001000001000001000,0,0x41001000001000001000,0x41041000040041040041040041⟩,⟨8726249984,0x3e000000003f,0x4924852818514408424088838,0x3e0000000007,0x49248528185147e8424088807,0x4924852818514408424088800,0x41040001041040000001000001,0,0x41040001041040000001000001,0x1040000001041040041040⟩,⟨17452499968,0x7e000fc00000001f007c00000,0x51400102040823000d11104,0x7e000fc00000001c007000000,0x7e514fc10204083c007111104,0x51400102040820000111104,0x40001040000001040000000000,0,0x40001040000001040000000000,0x1040001041040001041041041⟩,⟨34904999936,0x7f03fc001fc000783803c0,0x80020800210840200200,0x7f03fc001fc000381801c0,0x7f83fe081fe108381801c0,0x80020800210800000000,0x1000041040041000041000000,0,0x1000041040041000041000000,0x40041000001000041000041041⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hI226:I226=j4 u_10 u_24 L226 (B 4087):=by rfl
abbrev f226 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_10 u_24 u_37 u_1 u_133 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r226:List h7:=r5 u_1 u_133 0x9669a69e79e79e78a38e4861862 11 [] u_10 I226
lemma c226:d0 u_10 u_24 u_37 u_1 u_133 0x9669a69e79e79e78a38e4861862 11 L226=true:=by decide +kernel
abbrev o226k:List (Bool×h7):=(r226).flatMap (fun s=>p0 u_10 u_1 u_133 10 (true,s))
set_option maxHeartbeats 0 in
lemma o226s_0:((o226k).take 26).all (f226 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o226s_1:(((o226k).drop 26).take 13).all (f226 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o226s_2:(((o226k).drop 39).take 68).all (f226 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o226s_3:(((o226k).drop 107).take 9).all (f226 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o226s_4:(((o226k).drop 116).take 25).all (f226 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o226s_d5:((o226k).drop 141).all (f226 10)=true:=by decide +kernel
lemma o226s:(o226k).all (f226 10)=true:=I9 o226s_0 (n7 o226s_1 (n7 o226s_2 (n7 o226s_3 (n7 o226s_4 o226s_d5))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o226:(r226).all (fun s=>!j8 u_10 u_24 u_37 u_1 u_133 11 true s.ls s.pz s.ws)=true:=P9 u_10 u_24 u_37 u_1 u_133 8 r226 (by decide +kernel) o226s
lemma s226:SF u_10 4087 11:=pSL hI226 c226 (I s191 (I s207 (I s211 (I s216 (I s189 (I s217 (I s208 (I s218 (I s215 (I s219 (I s210 (I s214 (I s190 (I s209 (I s222 (I s223 (I s224 (I s225 a3)))))))))))))))))) o226
set_option maxHeartbeats 0 in
lemma s227:SF u_92 4087 6:=pS 302252160 21496896 u_25 0 0 [] a3
lemma s228:SF 187433664 4087 6:=tZ (Y 0x60664770924a59529b) s227
lemma s229:SF u_80 4087 3:=tZ (Y 0x593719) s190
set_option maxHeartbeats 0 in
lemma s230:SF 460064448 4087 8:=pS 302252672 157811776 u_12 u_48 0x24861 [(u_92,7),(187433664,7),(u_80,4)] (I s227 (I s228 (I s229 a3)))
set_option maxHeartbeats 0 in
lemma q231:RF 1005326016 4087 9 [u_13]:=pR 847514240 157811776 u_74 0x20 0x20 [(460064448,9)] (I s230 a3)
lemma s232:SF 1005326016 4087 9:=sSp u_13 2039 (sW 2039 s173) q231
lemma s233:SF 9320640 4087 6:=tZ (Y 0x68670774b80c88d8d15125931921d32d2313352453) s188
lemma s234:SF u_60 4087 6:=tZ (Y 0x80c88d8d15125933123536987194584994d9619) s188
lemma s235:SF u_70 4087 6:=tZ (Y 0x30634740a) s227
set_option maxHeartbeats 0 in
lemma s236:SF 869219520 4087 9:=pS 847521920 21697600 u_26 u_39 0x8a28a2 [(9320640,7),(u_92,7),(u_60,7),(u_70,7)] (I s233 (I s227 (I s234 (I s235 a3))))
lemma s237:SF 732871360 4087 9:=tZ (Y 0x60664770924a74b40f59529b) s236
lemma s238:SF 2929344 4087 6:=tZ (Y 0x60664770924a18c1cd28f5953153553d5) s227
set_option maxHeartbeats 0 in
lemma q239:RF 869010624 4087 7 [u_13]:=pR 847513728 21496896 u_12 0x20 0x20 [(u_92,7)] (I s227 a3)
lemma s240:SF 869010624 4087 7:=sSp u_13 2039 (sW 2039 s169) q239
lemma s241:SF 13581504 4087 7:=tZ (Y 0x6867076ca74b80c88d8508d15125931921d55532922d2313352413453) s213
lemma s242:SF 732868608 4087 7:=tZ (Y 0x80c88d84f8d15125933123536987193d84594d8) s213
set_option maxHeartbeats 0 in
lemma s243:SF 971480640 4087 8:=pS 813959680 157520960 u_109 0x20 0x24 [(u_38,4)] (I s190 a3)
lemma s244:SF u_45 4087 3:=tZ (Y 0x70d611352593453497) s190
set_option maxHeartbeats 0 in
lemma s245:SF u_98 4087 8:=pS 847260288 141263872 u_26 0x20 0x24 [(u_45,4)] (I s244 a3)
lemma s246:SF 786624 4087 3:=tZ (Y 0x6067075931931d3) s190
lemma s247:SF 798720 4087 3:=tZ (Y 0x60c70d593313353) s190
lemma s248:SF 10750528 4087 4:=tZ (Y 0x206512) s222
abbrev L249:List (ℕ×ℕ):=[(460064448,9),(1005326016,10),(869219520,10),(732871360,10),(u_70,7),(187433664,7),(2929344,7),(u_60,7),(869010624,8),(13581504,8),(732868608,8),(971480640,9),(u_98,9),(u_45,4),(786624,4),(2359872,4),(u_38,4),(u_80,4),(798720,4),(10750528,5)]
def I249:List J:=[⟨3776,0x7ffffe0000007ff,0x182060c2180000002001031b,0x7ffffe0000004e4,0x182060c21fffffe0200104e4,0x182060c21800000020010000,0x1041000040001000040001000000,0,0x1041000040001000040001000000,0x40000041001040041001040041041⟩,⟨241664,0x1f80000000000f800,0xe1c7871c0038e1e440427c20,0x1f800000000008000,0xe1c7871df838e1e440428420,0xe1c7871c0038e1e440420420,0x40041041000000001000040000041,0,0x40041041000000001000040000041,0x1000000041041040041001041000⟩,⟨989855744,0x7ffffe0000000001ffc000000,0x18218604181b18200080,0x7ffffe00000000004e4000000,0x7fffff82186041804e4200080,0x18218604180000200080,0x41000041040000040001000000000,0,0x41000041040000040001000000000,0x41000001041001040041041041⟩,⟨17043520,0x3e00000000003f0000,0x2860a9408a0c282908230909,0x3e00000000001c0000,0x2860a97e8a0c2829081c0909,0x2860a9408a0c282908000909,0x41000000000000000000,0,0x41000000000000000000,0x41041041000041041041041041041⟩,⟨34087040,0x1fe001f8001fe01c00f807,0x1020000000041000004848004,0x1fe001f8001fe018007803,0x1021fe001f8411fe018847803,0x1020000000041000000840000,0x40001040000040000000000000000,0,0x40001040000040000000000000000,0x1040001041001041041041041041⟩,⟨136348160,0x7e000000000f8,0x24489122524901252110810e0,0x7e00000000018,0x2448912252497f25211081018,0x2448912252490125211081000,0x1041001040000041040001001000,0,0x1041001040000041040001001000,0x40000040001041000001040040041⟩,⟨272696320,0x7e0000000000003e0000000,0x49012448a51224480e2102212,0x7e000000000000300000000,0x497f2448a5122448302102212,0x49012448a5122448002102212,0x41040041040001000041040040000,0,0x41040041040001000041040040000,0x1000001040041000001001041⟩,⟨545392640,0x7f8001fc007f8001c03c00700,0x10400100000810400404400,0x7f8001fc007f8001803800300,0x7f9041fd007f8811803804300,0x10400100000810000004000,0x1041041000000000001041000001,0,0x1041041000000000001041000001,0x40000000041041041040000041040⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hI249:I249=j4 u_76 847522432 L249 (B 4087):=by rfl
abbrev f249 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_76 847522432 158045248 u_1 u_65 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r249:List h7:=r5 u_1 u_65 0x9a79e79e79e28a38e3924924861862 11 [] u_76 I249
lemma c249:d0 u_76 847522432 158045248 u_1 u_65 0x9a79e79e79e28a38e3924924861862 11 L249=true:=by decide +kernel
abbrev o249k:List (Bool×h7):=(r249).flatMap (fun s=>p0 u_76 u_1 u_65 10 (true,s))
set_option maxHeartbeats 0 in
lemma o249s_0:((o249k).take 42).all (f249 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o249s_1:(((o249k).drop 42).take 19).all (f249 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o249s_2:(((o249k).drop 61).take 19).all (f249 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o249s_3:(((o249k).drop 80).take 22).all (f249 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o249s_4:(((o249k).drop 102).take 25).all (f249 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o249s_d5:((o249k).drop 127).all (f249 10)=true:=by decide +kernel
lemma o249s:(o249k).all (f249 10)=true:=I9 o249s_0 (n7 o249s_1 (n7 o249s_2 (n7 o249s_3 (n7 o249s_4 o249s_d5))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o249:(r249).all (fun s=>!j8 u_76 847522432 158045248 u_1 u_65 11 true s.ls s.pz s.ws)=true:=P9 u_76 847522432 158045248 u_1 u_65 8 r249 (by decide +kernel) o249s
lemma s249:SF u_76 4087 11:=pSL hI249 c249 (I s230 (I s232 (I s236 (I s237 (I s235 (I s228 (I s238 (I s234 (I s240 (I s241 (I s242 (I s243 (I s245 (I s244 (I s246 (I s209 (I s190 (I s229 (I s247 (I s248 a3)))))))))))))))))))) o249
lemma s250:SF 1056698240 4087 11:=tZ (Y 0x20638c512698) s249
lemma s251:SF u_63 4087 6:=tZ (Y 0x5066877ca812593486898719607) s227
lemma s252:SF 1597440 4087 3:=tZ (Y 0x70d60e352593494393) s190
set_option maxHeartbeats 0 in
lemma s253:SF u_126 4087 8:=pS 17482915840 6514360320 u_12 0x820 0x921 [(u_63,7),(1597440,4)] (I s251 (I s252 a3))
lemma s254:SF 23997187456 4087 8:=tZ (Y 0x34738840a) s253
lemma s255:SF 647495680 2039 4:=tZ (Y 0x4c650b65278b4972d78da5dd69d) s32
set_option maxHeartbeats 0 in
lemma s256:SF 58902183936 2039 8:=pS 18028167168 40874016768 u_21 0x20 0x23 [(647495680,5)] (I s255 a3)
set_option maxHeartbeats 0 in
lemma s257:SF 13634816 2037 8:=pS 9439232 4195584 511 0 0 [] a3
lemma s258:SF 13110400 1909 8:=tZ (Y 0x5071c858a5cb213) s257
set_option maxHeartbeats 0 in
lemma s259:SF 9963904 1653 8:=pS 9439360 524544 255 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s260:SF 14159232 629 9:=pS 9439360 4719872 65535 0 0 [] a3
set_option maxHeartbeats 0 in
lemma q261:RF 14159232 1653 9 [u_20]:=pR 9439360 4719872 65535 0x20 0x20 [(9963904,9)] (I s259 a3)
lemma s262:SF 14159232 1653 9:=sSp u_20 629 s260 q261
set_option maxHeartbeats 0 in
lemma q263:RF 14159232 1909 9 [u_16]:=pR 9439360 4719872 65535 0x20 0x20 [(13110400,9)] (I s258 a3)
lemma s264:SF 14159232 1909 9:=sSp u_16 1653 s262 q263
set_option maxHeartbeats 0 in
lemma q265:RF 14159232 2037 9 [u_7]:=pR 9439360 4719872 65535 0x20 0x20 [(13634816,9)] (I s257 a3)
lemma s266:SF 14159232 2037 9:=sSp u_7 1909 s264 q265
set_option maxHeartbeats 0 in
lemma s267:SF 57996217728 2037 9:=pS 17189308544 40806909184 u_12 0x20 0x1f [(14159232,10)] (I s266 a3)
set_option maxHeartbeats 0 in
lemma s268:SF 58902187392 2037 9:=pS 18028169344 40874018048 u_26 0x20 0x1f [(57996217728,10)] (I s267 a3)
set_option maxHeartbeats 0 in
lemma q269:RF 58902187392 2039 9 [4032]:=pR 18028169344 40874018048 u_26 0x20 0x20 [(58902183936,9)] (I s256 a3)
lemma s270:SF 58902187392 2039 9:=sSp 4032 2037 s268 q269
set_option maxHeartbeats 0 in
lemma q271:RF 58902187392 4087 9 [u_13]:=pR 18028169344 40874018048 u_26 0x20 0x20 [(23997187456,9)] (I s254 a3)
lemma s272:SF 58902187392 4087 9:=sSp u_13 2039 s270 q271
lemma s273:SF 920350080 4087 9:=tZ (Y 0x20638c512698) s236
lemma s274:SF 920346624 2039 8:=tZ (Y 0x88d80e7d08d1593719350) s256
set_option maxHeartbeats 0 in
lemma s275:SF 55848206336 2007 8:=pS 17189306368 38658899968 511 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s276:SF 53700198400 1879 8:=pS 17188257792 u_127 255 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s277:SF 40812150784 1623 8:=pS 9437184 40802713600 255 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s278:SF u_112 599 9:=pS 17189306368 40806907904 32767 0 0 [] a3
set_option maxHeartbeats 0 in
lemma q279:RF u_112 1623 9 [u_20]:=pR 17189306368 40806907904 32767 0x20 0x20 [(40812150784,9)] (I s277 a3)
lemma s280:SF u_112 1623 9:=sSp u_20 599 s278 q279
set_option maxHeartbeats 0 in
lemma q281:RF u_112 1879 9 [u_16]:=pR 17189306368 40806907904 32767 0x20 0x20 [(53700198400,9)] (I s276 a3)
lemma s282:SF u_112 1879 9:=sSp u_16 1623 s280 q281
set_option maxHeartbeats 0 in
lemma q283:RF u_112 2007 9 [u_7]:=pR 17189306368 40806907904 32767 0x20 0x20 [(55848206336,9)] (I s275 a3)
lemma s284:SF u_112 2007 9:=sSp u_7 1879 s282 q283
set_option maxHeartbeats 0 in
lemma s285:SF 58902183936 2007 9:=pS 18028167168 40874016768 u_21 0x20 0x1f [(u_112,10)] (I s284 a3)
set_option maxHeartbeats 0 in
lemma s286:SF u_28 2007 9:=pS u_71 u_122 u_9 0x20 0x1f [(58902183936,10)] (I s285 a3)
set_option maxHeartbeats 0 in
lemma q287:RF u_28 2039 9 [u_4]:=pR u_71 u_122 u_9 0x20 0x20 [(920346624,9)] (I s274 a3)
lemma s288:SF u_28 2039 9:=sSp u_4 2007 s286 q287
set_option maxHeartbeats 0 in
lemma q289:RF u_28 4087 9 [u_13]:=pR u_71 u_122 u_9 0x20 0x20 [(u_126,9)] (I s253 a3)
lemma s290:SF u_28 4087 9:=sSp u_13 2039 s288 q289
lemma s291:SF 10119552 4087 6:=tZ (Y 0x70768874b88d80e8d15931d32d3353453) s188
lemma s292:SF u_81 4087 6:=tZ (Y 0x88d80e8d1593353719399459) s188
lemma s293:SF u_96 4087 3:=tZ (Y 0x4d259249465871861a) s190
set_option maxHeartbeats 0 in
lemma s294:SF 58902408576 4087 11:=pS 18028177536 40874231040 u_1 u_99 0x279e79e79e4924861862 [(u_126,9),(58902187392,10),(920350080,10),(u_28,10),(10119552,7),(u_55,7),(u_81,7),(u_45,4),(1597440,4),(u_53,4),(u_54,4),(u_96,4),(u_41,4)] (I s253 (I s272 (I s273 (I s290 (I s291 (I s188 (I s292 (I s244 (I s252 (I s219 (I s214 (I s293 (I s210 a3)))))))))))))
lemma s295:SF 511182720 4087 8:=tZ (Y 0x206512698) s230
lemma s296:SF 3728256 4087 6:=tZ (Y 0x20664760670924a1cd18e28f3524945953953d5) s227
set_option maxHeartbeats 0 in
lemma s297:SF 32220243840 4087 9:=pS 17180926592 15039317248 36028797018963967 u_39 0x965962 [(3728256,7),(u_33,4),(u_53,4),(1597440,4)] (I s296 (I s215 (I s219 (I s252 a3))))
lemma s298:SF u_83 4087 6:=tZ (Y 0x34638740a1c6512698) s227
lemma s299:SF u_73 4087 6:=tZ (Y 0x206512698) s227
lemma s300:SF u_62 4087 6:=tZ (Y 0x20664760670924a51259568629b) s227
lemma s301:SF 1573248 4087 3:=tZ (Y 0x7076081d2593494213) s190
set_option maxHeartbeats 0 in
lemma s302:SF 32723560320 4087 11:=pS 17482916480 15240643840 u_107 u_52 0x279e79249248628a2 [(u_126,9),(511182720,9),(23997187456,9),(32220243840,10),(u_83,7),(u_63,7),(u_73,7),(u_62,7),(u_96,4),(u_33,4),(1573248,4)] (I s253 (I s295 (I s254 (I s297 (I s298 (I s251 (I s299 (I s300 (I s293 (I s215 (I s301 a3)))))))))))
lemma s303:SF 784001920 4087 9:=tZ (Y 0x20664760670924a74b38c40f51259568629b) s236
lemma s304:SF 2929344 4023 7:=tZ (Y 0x60664770924a18c1cd28f5953153553d5) s36
set_option maxHeartbeats 0 in
lemma s305:SF 3994560 4023 7:=pS 1319552 2675008 u_12 0x20 0x1f [(2929344,8)] (I s304 a3)
set_option maxHeartbeats 0 in
lemma q306:RF 3994560 4087 7 [u_14]:=pR 1319552 2675008 u_12 0x20 0x20 [(3728256,7)] (I s296 a3)
lemma s307:SF 3994560 4087 7:=sSp u_14 4023 s305 q306
set_option maxHeartbeats 0 in
lemma s308:SF 16110121920 4087 9:=pS 1075061376 15035060544 u_109 u_34 0x259659618a2 [(3728256,7),(2929344,7),(3994560,8),(1573248,4),(2359872,4),(u_33,4),(798720,4)] (I s296 (I s238 (I s307 (I s301 (I s209 (I s215 (I s247 a3)))))))
lemma s309:SF 11451072 2039 8:=tZ (Y 0x68670764974b80c88d7cf8d15125931924d51d52d2315352455) s256
lemma s310:SF u_113 2039 8:=tZ (Y 0x8c62c730a5c77ca1cd4d1792191356496896456) s37
set_option maxHeartbeats 0 in
lemma s311:SF 46182349504 2039 10:=pS 1082403456 45099946048 u_9 0x20820820 0x268e3861 [(11451072,9),(u_113,9),(u_97,7),(u_120,7),(u_45,4)] (I s309 (I s310 (I s176 (I s174 (I (sM 2039 s244) a3)))))
set_option maxHeartbeats 0 in
lemma s312:SF 50478382016 2039 10:=pS 1083452032 49394929984 u_30 0x20 0x1f [(46182349504,11)] (I s311 a3)
set_option maxHeartbeats 0 in
lemma q313:RF 50478382016 4087 10 [u_13]:=pR 1083452032 49394929984 u_30 0x20 0x20 [(16110121920,10)] (I s308 a3)
lemma s314:SF 50478382016 4087 10:=sSp u_13 2039 s312 q313
lemma s315:SF 16361718720 4087 9:=tZ (Y 0x60c64d68e6cf) s308
set_option maxHeartbeats 0 in
lemma s316:SF 51266718656 2039 10:=pS 1653869184 49612849472 u_1 0x20 0x1f [(46903593664,11)] (I s178 a3)
set_option maxHeartbeats 0 in
lemma q317:RF 51266718656 4087 10 [u_13]:=pR 1653869184 49612849472 u_1 0x20 0x20 [(16361718720,10)] (I s315 a3)
lemma s318:SF 51266718656 4087 10:=sSp u_13 2039 s316 q317
lemma s319:SF 783998976 4087 7:=tZ (Y 0x88d80e84f8d15933537193993d9459) s213
abbrev L320:List (ℕ×ℕ):=[(732871360,10),(784001920,10),(16110121920,10),(50478382016,11),(51266718656,11),(u_60,7),(u_81,7),(10119552,7),(783998976,8)]
def I320:List J:=[⟨3008,0x7fffffff0000000003fff,0x40300c018040101800000000200002100c33,0x7fffffff00000000033cc,0x40300c018040101ffffffff02000021033cc,0x40300c018040101800000000200002100000,0x1001040000000,0,0x1001040000000,0x40001041041⟩,⟨192512,0xff8000000000000000fc000,0x381c0f00e0380e000070380f041008423d040,0xff8000000000000000c0000,0x381c0f00e0380eff8070380f04100842c1040,0x381c0f00e0380e000070380f0410084201040,16777216,0,16777216,0x1041040041041⟩,⟨788529152,0x3ffffc0000000000000000001ff800000000,0x30000000700c0301c0e0180e008e7021000100,0x3ffffc000000000000000000118800000000,0x303ffffc700c0301c0e0180e00918821000100,0x30000000700c0301c0e0180e00800021000100,0x40000041000,0,0x40000041000,0x1001041000041⟩,⟨50465865728,0x3fc0000000000000000000000fe00000000000,0x380e0380703c0e0700e0700f108440082208,0x3fc00000000000000000000000e00000000000,0x3ff80e0380703c0e0700e07000f08440082208,0x380e0380703c0e0700e07000108440082208,0x1041040000041,0,0x1041040000041,17043456⟩,⟨1090785344,0x3fc0000000003ff0000000000fe00001f00000,0x50141284c0004821088210e21001304411,0x3fc0000000003ff0000000000f000000c00000,0x3fc050141284fff0482108821f021000c04411,0x50141284c0004821088210021000004411,0x1041000000040,0,0x1041000000040,0x41041001⟩,⟨2181570688,0xffc0000000ff800007ff000f8000fc00f,0x40a00008010040001082400010089084c000c,0xffc0000000ff800007ff000700003c003,0x40a0ffc8010040ff908247ff100710843c003,0x40a0000801004000108240001000108400000,0,0,0,0x1041041041041⟩,⟨4363141376,0x7fc000000000000000007e000000,0x10d0a229250009329242511422042066008822,0x7fc0000000000000000018000000,0x10d0a229257fc9329242511422042018008822,0x10d0a229250009329242511422042000008822,0x40000001,0,0x40000001,0x1041001041040⟩,⟨8726282752,0xff80000000000003f0,0x292505424829124524940029440842108103c0,0xff8000000000000030,0x29250542482912452494ffa944084210810030,0x29250542482912452494002944084210810000,0x41040000000,0,0x41040000000,0x1000001041041⟩,⟨u_123,0x3ff003ff80000007ff0000001f0780003c00,0x2000880004220880000824088110480023000,0x3ff003ff80000007ff0000000e0300000c00,0x23ff883ffc2208807ff8240880e0300020c00,0x2000880004220880000824088000000020000,4096,0,4096,0x1041041040041⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hI320:I320=j4 u_100 1653877376 L320 (B 4087):=by rfl
abbrev f320 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_100 1653877376 49613033792 u_31 u_134 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r320:List h7:=r5 u_31 u_134 0x249659618628a2 12 [] u_100 I320
lemma c320:d0 u_100 1653877376 49613033792 u_31 u_134 0x249659618628a2 12 L320=true:=by decide +kernel
abbrev o320k:List (Bool×h7):=(r320).flatMap (fun s=>p0 u_100 u_31 u_134 11 (true,s))
set_option maxHeartbeats 0 in
lemma o320s_0:((o320k).take 7).all (f320 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o320s_1:(((o320k).drop 7).take 26).all (f320 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o320s_2:(((o320k).drop 33).take 12).all (f320 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o320s_3:(((o320k).drop 45).take 20).all (f320 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o320s_4:(((o320k).drop 65).take 19).all (f320 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o320s_5:(((o320k).drop 84).take 10).all (f320 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o320s_6:(((o320k).drop 94).take 12).all (f320 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o320s_d7:((o320k).drop 106).all (f320 11)=true:=by decide +kernel
lemma o320s:(o320k).all (f320 11)=true:=I9 o320s_0 (n7 o320s_1 (n7 o320s_2 (n7 o320s_3 (n7 o320s_4 (n7 o320s_5 (n7 o320s_6 o320s_d7))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o320:(r320).all (fun s=>!j8 u_100 1653877376 49613033792 u_31 u_134 12 true s.ls s.pz s.ws)=true:=P9 u_100 1653877376 49613033792 u_31 u_134 9 r320 (by decide +kernel) o320s
lemma s320:SF u_100 4087 12:=pSL hI320 c320 (I s237 (I s303 (I s308 (I s314 (I s318 (I s234 (I s292 (I s291 (I s319 a3))))))))) o320
set_option maxHeartbeats 0 in
lemma s321:SF u_86 4087 9:=pS 19101130752 36528918528 u_26 u_39 0x9658a2 [(u_60,7),(u_70,7),(u_41,4),(u_45,4)] (I s234 (I s235 (I s210 (I s244 a3))))
lemma s322:SF u_93 4087 7:=tZ (Y 0x24755385f) s208
set_option maxHeartbeats 0 in
lemma s323:SF 55629843648 4087 9:=pS 19101124736 36528718912 u_9 u_39 0x965862 [(u_92,7),(u_93,8),(u_41,4),(u_80,4)] (I s227 (I s322 (I s210 (I s229 a3))))
set_option maxHeartbeats 0 in
lemma s324:SF 54774414528 4087 9:=pS 18262272128 36512142400 u_9 0x20820820 0x25961862 [(9320640,7),(u_93,8),(13581504,8),(798720,4),(u_41,4)] (I s233 (I s322 (I s241 (I s247 (I s210 a3)))))
abbrev L325:List (ℕ×ℕ):=[(u_10,12),(u_76,12),(1056698240,12),(58902408576,12),(32723560320,12),(u_100,13),(u_59,9),(u_126,9),(23997187456,9),(16361718720,10),(u_86,10),(55629843648,10),(54774414528,10),(16110121920,10),(920350080,10),(32220243840,10)]
def I325:List J:=[⟨4032,0x1fffffffff00000000000001ffff,0x600c00e00600700380300300e0000000000204008000410070e7,0x1fffffffff000000000000018f18,0x600c00e00600700380300300ffffffffff020400800041018f18,0x600c00e00600700380300300e000000000020400800041000000,0x1000041000000000,0,0x1000041000000000,0x41041040041000041041041⟩,⟨u_2,0xffe000000000000000000000fe0000,0x780f00f00780f803c03c03c00000f01e01f0408210020823e8100,0xffe000000000000000000000c00000,0x780f00f00780f803c03c03cffe00f01e01f040821002082c08100,0x780f00f00780f803c03c03c00000f01e01f040821002082008100,0x40041001000000001,0,0x40041001000000001,0x41041001000040041041040⟩,⟨u_5,0x3fffffffff0000000000000000000000003fffc0000000000,0xe018000000000001c00c00c01c03801803800011dc380820000400,0x3fffffffff000000000000000000000000223c40000000000,0xe01803fffffffff1c00c00c01c0380180380001223c40820000400,0xe018000000000001c00c00c01c0380180380001000000820000400,0x40041000000000000000000,0,0x40041000000000000000000,0x1000041041041041041041⟩,⟨u_4,0xfffffc000000000000000000000000000000fffc00000000000000,0x3801e01c00e00700f00e01c00e01c00f1e200421000810810,0xfffffc0000000000000000000000000000000e1c00000000000000,0xffffff801e01c00e00700f00e01c00e01c000e1e00421000810810,0x3801e01c00e00700f00e01c00e01c00000200421000810810,0x1000000000000000001040,0,0x1000000000000000001040,0x40041041041041041040001⟩,⟨1090785344,0x1ffc000000000000000fff00000000000001fc0000003f000000,0x20a00001200a009044845000042081082081001c44080023021021,0x1ffc000000000000000fff00000000000001e00000001c000000,0x20bffc01200a009044845fff04208108208101e04408001c021021,0x20a00001200a009044845000042081082081000044080000021021,0x41000000001040001041000,0,0x41000000001040001041000,0x41041040001040000041⟩,⟨2181570688,0x1fff000000000ffe000001fff0000007c0000fe001f,0x80100900280000200100100000410220000102000444104c00018,0x1fff000000000ffe000001fff0000003800003e0007,0x80100900281fff200100100ffe410221fff1020003841043e0007,0x80100900280000200100100000410220000102000004104000000,0x1000000001,0,0x1000000001,0x41041041041040041041040⟩,⟨4363141376,0x7ff000000000000000000000001fc0000000,0x4148150244144124890002452849025045022040881018c0042042,0x7ff000000000000000000000000700000000,0x4148150244144124897ff245284902504502204088100700042042,0x414815024414412489000245284902504502204088100000042042,0x1041000000000000040,0,0x1041000000000000040,0x41040000041041041041001⟩,⟨8726282752,0xffe000000000000000000fe0,0x921222240920920910288488511224000a24408110208208080f00,0xffe0000000000000000000e0,0x921222240920920910288488511224ffea244081102082080800e0,0x921222240920920910288488511224000a24408110208208080000,0x1001041001041000040000,0,0x1001041001041000040000,0x40040000040000041001041⟩,⟨17452565504,0xffe000001ffe000000000000000000000000fe001f800000000000,0x4484880002440220120120280480480480e0003810410104084,0xffe000001ffe000000000000000000000000f0001c000000000000,0xffe448489ffe244022012012028048048048f0001c010410104084,0x448488000244022012012028048048048000000010410104084,0x40000040000040000000,0,0x40000040000040000000,0x41001041001041001041041⟩,⟨u_123,0x3ffe000000fff800000001fff0000000003e003e00001f000,0x40080001041080000420820800000811010810220022000218000,0x3ffe000000fff800000001fff0000000001c001c000007000,0x40083fff041080fffc20820801fff8110108101c001c000207000,0x40080001041080000420820800000811010810000000000200000,0x40040000041040001000000,0,0x40040000041040001000000,0x1001041000001040041041⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hI325:I325=j4 u_0 u_8 L325 (B 4087):=by rfl
abbrev f325 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_0 u_8 u_11 u_3 u_114 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r325:List h7:=r5 u_3 u_114 0x9249249249259658628a28a2 14 [u_13,u_20,u_6,u_16,u_7,u_14,u_4,u_5,u_2,4032] u_0 I325
lemma c325:d0 u_0 u_8 u_11 u_3 u_114 0x9249249249259658628a28a2 14 L325=true:=by decide +kernel
abbrev o325k:List (Bool×h7):=(r325).flatMap (fun s=>p0 u_0 u_3 u_114 13 (true,s))
abbrev o325k2:List (Bool×h7):=(o325k).flatMap (p0 u_0 u_3 u_114 12)
set_option maxHeartbeats 0 in
lemma o325s2_0:((o325k2).take 11).all (f325 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o325s2_1:(((o325k2).drop 11).take 22).all (f325 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o325s2_2:(((o325k2).drop 33).take 15).all (f325 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o325s2_3:(((o325k2).drop 48).take 11).all (f325 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o325s2_4:(((o325k2).drop 59).take 13).all (f325 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o325s2_5:(((o325k2).drop 72).take 14).all (f325 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o325s2_6:(((o325k2).drop 86).take 8).all (f325 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o325s2_7:(((o325k2).drop 94).take 23).all (f325 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o325s2_8:(((o325k2).drop 117).take 26).all (f325 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o325s2_9:(((o325k2).drop 143).take 26).all (f325 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o325s2_10:(((o325k2).drop 169).take 3).all (f325 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o325s2_11:(((o325k2).drop 172).take 5).all (f325 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o325s2_12:(((o325k2).drop 177).take 9).all (f325 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o325s2_13:(((o325k2).drop 186).take 20).all (f325 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o325s2_14:(((o325k2).drop 206).take 7).all (f325 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o325s2_15:(((o325k2).drop 213).take 6).all (f325 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o325s2_16:(((o325k2).drop 219).take 8).all (f325 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o325s2_17:(((o325k2).drop 227).take 20).all (f325 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o325s2_18:(((o325k2).drop 247).take 8).all (f325 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o325s2_19:(((o325k2).drop 255).take 2).all (f325 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o325s2_20:(((o325k2).drop 257).take 30).all (f325 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o325s2_21:(((o325k2).drop 287).take 18).all (f325 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o325s2_22:(((o325k2).drop 305).take 5).all (f325 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o325s2_23:(((o325k2).drop 310).take 13).all (f325 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o325s2_24:(((o325k2).drop 323).take 22).all (f325 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o325s2_25:(((o325k2).drop 345).take 42).all (f325 12)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o325s2_d26:((o325k2).drop 387).all (f325 12)=true:=by decide +kernel
lemma o325s2:(o325k2).all (f325 12)=true:=I9 o325s2_0 (n7 o325s2_1 (n7 o325s2_2 (n7 o325s2_3 (n7 o325s2_4 (n7 o325s2_5 (n7 o325s2_6 (n7 o325s2_7 (n7 o325s2_8 (n7 o325s2_9 (n7 o325s2_10 (n7 o325s2_11 (n7 o325s2_12 (n7 o325s2_13 (n7 o325s2_14 (n7 o325s2_15 (n7 o325s2_16 (n7 o325s2_17 (n7 o325s2_18 (n7 o325s2_19 (n7 o325s2_20 (n7 o325s2_21 (n7 o325s2_22 (n7 o325s2_23 (n7 o325s2_24 (n7 o325s2_25 o325s2_d26)))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o325s:(o325k).all (f325 13)=true:=X6 u_0 u_8 u_11 u_3 u_114 10 o325k (by decide +kernel) o325s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o325:(r325).all (fun s=>!j8 u_0 u_8 u_11 u_3 u_114 14 true s.ls s.pz s.ws)=true:=P9 u_0 u_8 u_11 u_3 u_114 11 r325 (by decide +kernel) o325s
lemma q325:RF u_0 4087 14 [u_13,u_20,u_6,u_16,u_7,u_14,u_4,u_5,u_2,4032]:=pRL hI325 c325 (I s226 (I s249 (I s250 (I s294 (I s302 (I s320 (I s191 (I s253 (I s254 (I s315 (I s321 (I s323 (I s324 (I s308 (I s273 (I s297 a3)))))))))))))))) o325
lemma q326:RF u_0 4087 14 [u_20,u_6,u_16,u_7,u_14,u_4,u_5,u_2,4032]:=rSp u_13 2039 s187 q325
lemma q327:RF u_0 4087 14 [u_6,u_16,u_7,u_14,u_4,u_5,u_2,4032]:=rSp u_20 3063 s163 q326
lemma q328:RF u_0 4087 14 [u_16,u_7,u_14,u_4,u_5,u_2,4032]:=rSp u_6 3575 s143 q327
lemma q329:RF u_0 4087 14 [u_7,u_14,u_4,u_5,u_2,4032]:=rSp u_16 3831 s123 q328
lemma q330:RF u_0 4087 14 [u_14,u_4,u_5,u_2,4032]:=rSp u_7 3959 s77 q329
lemma q331:RF u_0 4087 14 [u_4,u_5,u_2,4032]:=rSp u_14 4023 s52 q330
lemma q332:RF u_0 4087 14 [u_5,u_2,4032]:=rSp u_4 4055 s28 q331
lemma q333:RF u_0 4087 14 [u_2,4032]:=rSp u_5 4071 s23 q332
lemma q334:RF u_0 4087 14 [4032]:=rSp u_2 4083 s19 q333
lemma q335:RF u_0 4087 14 []:=rSp 4032 4085 s14 q334
lemma s336:SF u_0 4087 14:=g6 q335
lemma s337:SF u_128 4093 8:=tZ (Y 0x4c650958a18d24e29035254e7d86196da81a89c65e85a) s253
lemma s338:SF 28998219456 4093 9:=tZ (Y 0x4c64872885095487cc78d40e80f84e3473065893883c9889) s308
lemma s339:SF 28353496704 4093 6:=tZ (Y 0x5c750958a1c924a75965a69b8df7e0821) s188
lemma s340:SF 27262977600 4093 6:=tZ (Y 0x5862474874ca6c778a8462988991871dc718) s227
lemma s341:SF 19327353984 4093 3:=tZ (Y 0x48758a7d889c) s190
lemma s342:SF 9663676992 4093 3:=tZ (Y 0x58648918979885c718) s190
set_option maxHeartbeats 0 in
lemma s343:SF 29444126400 4093 9:=pS 18555609728 10888516672 u_9 u_39 0x9658a2 [(28353496704,7),(27262977600,7),(19327353984,4),(9663676992,4)] (I s339 (I s340 (I s341 (I s342 a3))))
lemma s344:SF 20406076608 3965 7:=tZ (Y 0x4c648758a7987d989c658) s36
lemma s345:SF 318768320 3949 8:=tZ (Y 0x2862c71886146567175945d4) s257
set_option maxHeartbeats 0 in
lemma s346:SF u_115 3949 8:=pS 18555601024 2164261952 u_25 0x20 0x1f [(318768320,9)] (I s345 a3)
set_option maxHeartbeats 0 in
lemma s347:SF 20724843712 3949 8:=pS 18555863168 2168980544 u_21 0x20 0x1f [(u_115,9)] (I s346 a3)
set_option maxHeartbeats 0 in
lemma q348:RF 20724843712 3965 8 [u_5]:=pR 18555863168 2168980544 u_21 0x20 0x20 [(20406076608,8)] (I s344 a3)
lemma s349:SF 20724843712 3965 8:=sSp u_5 3949 s347 q348
lemma s350:SF 452984832 3455 8:=tZ (Y 0x6146556d6717594515) s192
set_option maxHeartbeats 0 in
lemma s351:SF 28353495040 3423 8:=pS 17481859072 10871635968 511 0 0 [] a3
lemma s352:SF 28991029248 3359 8:=tZ (Y 0x7947d5856897) s192
lemma s353:SF 11995709440 3343 8:=tZ (Y 0x6136566d75935d389e8df7e1) s276
lemma s354:SF u_87 2319 9:=tZ (Y 0x6076486ca70b7937d4856897207513) s260
set_option maxHeartbeats 0 in
lemma q355:RF u_87 3343 9 [u_20]:=pR 18555600896 10888413184 65535 0x20 0x20 [(11995709440,9)] (I s353 a3)
lemma s356:SF u_87 3343 9:=sSp u_20 2319 s354 q355
set_option maxHeartbeats 0 in
lemma q357:RF u_87 3359 9 [u_5]:=pR 18555600896 10888413184 65535 0x20 0x20 [(28991029248,9)] (I s352 a3)
lemma s358:SF u_87 3359 9:=sSp u_5 3343 s356 q357
set_option maxHeartbeats 0 in
lemma q359:RF u_87 3423 9 [u_14]:=pR 18555600896 10888413184 65535 0x20 0x20 [(28353495040,9)] (I s351 a3)
lemma s360:SF u_87 3423 9:=sSp u_14 3359 s358 q359
set_option maxHeartbeats 0 in
lemma q361:RF u_87 3455 9 [u_4]:=pR 18555600896 10888413184 65535 0x20 0x20 [(452984832,9)] (I s350 a3)
lemma s362:SF u_87 3455 9:=sSp u_4 3423 s360 q361
set_option maxHeartbeats 0 in
lemma s363:SF 29451091968 3455 9:=pS 18555863040 10895228928 u_12 0x20 0x1f [(u_87,10)] (I s362 a3)
set_option maxHeartbeats 0 in
lemma s364:SF u_61 3453 9:=pS 18555863680 10895230016 u_9 0x20 0x1f [(29451091968,10)] (I (sM 3453 s363) a3)
set_option maxHeartbeats 0 in
lemma q365:RF u_61 3965 9 [u_6]:=pR 18555863680 10895230016 u_9 0x20 0x20 [(20724843712,9)] (I s349 a3)
lemma s366:SF u_61 3965 9:=sSp u_6 3453 s364 q365
set_option maxHeartbeats 0 in
lemma q367:RF u_61 4093 9 [u_7]:=pR 18555863680 10895230016 u_9 0x20 0x20 [(u_128,9)] (I s337 a3)
lemma s368:SF u_61 4093 9:=sSp u_7 3965 s366 q367
lemma s369:SF 26850100800 4093 6:=tZ (Y 0x4c624748758a54679885989c658) s227
lemma s370:SF 20406076608 4093 6:=tZ (Y 0x4c648758a7987d989c658) s227
lemma s371:SF 402654720 4093 3:=tZ (Y 0x48958a6d8) s190
set_option maxHeartbeats 0 in
lemma s372:SF 460175040 4093 8:=pS 302260864 157914176 u_109 0x20 0x24 [(402654720,4)] (I s371 a3)
lemma s373:SF 25769805312 4093 3:=tZ (Y 0x48958a85889c) s190
lemma s374:SF 786624 4093 3:=tZ (Y 0x5864877076131d3) s190
lemma s375:SF 2359872 4093 3:=tZ (Y 0x586489709615255) s190
abbrev L376:List (ℕ×ℕ):=[(u_128,9),(28998219456,10),(29444126400,10),(u_61,10),(26850100800,7),(20406076608,7),(28353496704,7),(460175040,9),(25769805312,4),(786624,4),(2359872,4),(19327353984,4),(9663676992,4),(402654720,4)]
abbrev I376:List J:=j4 u_88 18555871872 L376 (B 4093)
lemma hI376:I376=j4 u_88 18555871872 L376 (B 4093):=rfl
abbrev f376 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_88 18555871872 10895332416 u_30 u_46 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r376:List h7:=r5 u_30 u_46 0x9e79e79e78a4924861862 11 [] u_88 I376
lemma c376:d0 u_88 18555871872 10895332416 u_30 u_46 0x9e79e79e78a4924861862 11 L376=true:=by decide +kernel
abbrev o376k:List (Bool×h7):=(r376).flatMap (fun s=>p0 u_88 u_30 u_46 10 (true,s))
set_option maxHeartbeats 0 in
lemma o376s_0:((o376k).take 37).all (f376 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o376s_1:(((o376k).drop 37).take 34).all (f376 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o376s_2:(((o376k).drop 71).take 10).all (f376 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o376s_d3:((o376k).drop 81).all (f376 10)=true:=by decide +kernel
lemma o376s:(o376k).all (f376 10)=true:=I9 o376s_0 (n7 o376s_1 (n7 o376s_2 o376s_d3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o376:(r376).all (fun s=>!j8 u_88 18555871872 10895332416 u_30 u_46 11 true s.ls s.pz s.ws)=true:=P9 u_88 18555871872 10895332416 u_30 u_46 8 r376 (by decide +kernel) o376s
lemma s376:SF u_88 4093 11:=pSL hI376 c376 (I s337 (I s338 (I s343 (I s368 (I s369 (I s370 (I s339 (I s372 (I s373 (I s374 (I s375 (I s341 (I s342 (I s371 a3)))))))))))))) o376
lemma s377:SF u_105 2045 8:=tZ (Y 0x80668a50b79218b6164978d675c5dc89c) s107
set_option maxHeartbeats 0 in
lemma s378:SF 971247168 2045 8:=pS 813959680 157287488 u_21 0 0 [] a3
lemma s379:SF 61069069824 2045 6:=tZ (Y 0x50958a48b24b28b6d875a81889c79a85a8d8) s38
lemma s380:SF u_97 2045 6:=tZ (Y 0x58650948b88b1898157972d855a5dc85a8d8) s38
set_option maxHeartbeats 0 in
lemma s381:SF u_84 2045 10:=pS 19067570688 43106960448 u_26 u_39 0x8e3861 [(u_105,9),(971247168,9),(61069069824,7),(u_97,7)] (I s377 (I s378 (I s379 (I s380 a3))))
set_option maxHeartbeats 0 in
lemma s382:SF 15466496 1919 11:=pS 8650752 6815744 63 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s383:SF 63366234112 1919 11:=pS 18262261760 45103972352 16777215 0x20 0x1f [(15466496,12)] (I s382 a3)
set_option maxHeartbeats 0 in
lemma s384:SF 64356089856 1919 11:=pS 19101122560 45254967296 u_74 0x20 0x1f [(63366234112,12)] (I s383 a3)
set_option maxHeartbeats 0 in
lemma s385:SF u_27 1917 11:=pS u_75 u_85 u_49 0x20 0x1f [(64356089856,12)] (I (sM 1917 s384) a3)
set_option maxHeartbeats 0 in
lemma q386:RF u_27 2045 11 [u_7]:=pR u_75 u_85 u_49 0x20 0x20 [(u_84,11)] (I s381 a3)
lemma s387:SF u_27 2045 11:=sSp u_7 1917 s385 q386
set_option maxHeartbeats 0 in
lemma s388:SF 241280 2041 11:=pS 10880 230400 65535 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s389:SF 237120 1977 11:=pS 2560 234560 4095 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s390:SF 212160 1849 11:=pS 10368 201792 32767 0 0 [] a3
lemma s391:SF 178880 1337 11:=tZ (Y 0x28640c) s388
set_option maxHeartbeats 0 in
lemma s392:SF 245440 313 12:=pS 10880 234560 16777215 0 0 [] a3
set_option maxHeartbeats 0 in
lemma q393:RF 245440 1337 12 [u_20]:=pR 10880 234560 16777215 0x20 0x20 [(178880,12)] (I s391 a3)
lemma s394:SF 245440 1337 12:=sSp u_20 313 s392 q393
set_option maxHeartbeats 0 in
lemma q395:RF 245440 1849 12 [u_6]:=pR 10880 234560 16777215 0x20 0x20 [(212160,12)] (I s390 a3)
lemma s396:SF 245440 1849 12:=sSp u_6 1337 s394 q395
set_option maxHeartbeats 0 in
lemma q397:RF 245440 1977 12 [u_7]:=pR 10880 234560 16777215 0x20 0x20 [(237120,12)] (I s389 a3)
lemma s398:SF 245440 1977 12:=sSp u_7 1849 s396 q397
set_option maxHeartbeats 0 in
lemma q399:RF 245440 2041 12 [u_14]:=pR 10880 234560 16777215 0x20 0x20 [(241280,12)] (I s388 a3)
lemma s400:SF 245440 2041 12:=sSp u_14 1977 s398 q399
set_option maxHeartbeats 0 in
lemma s401:SF 63351013056 2041 12:=pS 18253621888 45097391168 18014398509481983 0x20 0x1f [(245440,13)] (I s400 a3)
set_option maxHeartbeats 0 in
lemma s402:SF 64340868800 2041 12:=pS 19092482688 45248386112 u_1 0x20 0x1f [(63351013056,13)] (I s401 a3)
set_option maxHeartbeats 0 in
lemma s403:SF u_23 2041 12:=pS u_66 u_77 u_56 0x20 0x1f [(64340868800,13)] (I s402 a3)
set_option maxHeartbeats 0 in
lemma q404:RF u_23 2045 12 [u_2]:=pR u_66 u_77 u_56 0x20 0x20 [(u_27,12)] (I s387 a3)
lemma s405:SF u_23 2045 12:=sSp u_2 2041 s403 q404
set_option maxHeartbeats 0 in
lemma q406:RF u_23 4093 12 [u_13]:=pR u_66 u_77 u_56 0x20 0x20 [(u_88,12)] (I s376 a3)
lemma s407:SF u_23 4093 12:=sSp u_13 2045 s405 q406
lemma s408:SF 30072112896 3837 7:=tZ (Y 0x4c850958a20d24e29054d34e85f7e0) s57
lemma s409:SF 477103872 3837 7:=tZ (Y 0x4c850958a20d24e29054d34e7da81b89c) s57
lemma s410:SF u_89 3837 6:=tZ (Y 0x7c64c834918c209250792510490315556890816421) s64
set_option maxHeartbeats 0 in
lemma s411:SF u_125 3837 10:=pS 18523357696 13109298496 u_109 u_48 0x238a2 [(30072112896,8),(477103872,8),(u_89,7)] (I s408 (I s409 (I s410 a3)))
lemma s412:SF 23628088704 3837 7:=tZ (Y 0x5074c858a1cd20e29081f) s57
lemma s413:SF u_73 3837 6:=tZ (Y 0x4874c858a1cc20d29050c30d7997da89c) s64
lemma s414:SF 7518028224 3837 6:=tZ (Y 0x7c63474c818c2107923104945168965a0) s64
lemma s415:SF 1573248 3837 3:=tZ (Y 0x5074c8688647) s66
set_option maxHeartbeats 0 in
lemma s416:SF 25087968704 3837 10:=pS 18556911744 6531056960 u_9 u_39 0x9a38e2 [(23628088704,8),(u_73,7),(7518028224,7),(1573248,4)] (I s412 (I s413 (I s414 (I s415 a3))))
lemma s417:SF u_116 3837 10:=tZ (Y 0x1c648654850958a4c665879885a81b89c7d8) s134
lemma s418:SF 16361718720 3837 9:=tZ (Y 0x4c648754850960c64d68e6cf7cc78d84e80f) s308
lemma s419:SF u_62 3837 6:=tZ (Y 0x4874c85091cc20d24e54c30d34e7997da81b) s55
lemma s420:SF 32715573120 3837 7:=tZ (Y 0x5c754850958a1c924a7596da8df860) s132
lemma s421:SF u_33 3837 3:=tZ (Y 0x4c8509649695) s66
abbrev L422:List (ℕ×ℕ):=[(u_125,11),(25087968704,11),(u_116,11),(477103872,8),(23628088704,8),(16361718720,10),(7518028224,7),(u_89,7),(u_62,7),(32715573120,8),(u_33,4),(1573248,4)]
def I422:List J:=[⟨8126464,0xfff800000003ff800,0x1870618000060c40104e7108,0xfff80000000318800,0x1870618fff860c4010718908,0x1870618000060c4010400108,0x40000000000000,0,0x40000000000000,0x41001041041041041⟩,⟨520093696,0x3fff000000000ffc00000,0xe180000306187002e3908200,0x3fff0000000001c400000,0xe183fff3061870021c508200,0xe18000030618700200108200,0x41000041001000000,0,0x41000041001000000,0x41000040041041⟩,⟨33285996544,0xfffc0000000003ff00000000,0x3860c3861839c04200410,0xfffc00000000006300000000,0xffff860c3861806304200410,0x3860c3861800004200410,0x41001000000040000,0,0x41001000000040000,0x40041041001041⟩,⟨1090781248,0x1fc00003f80001f0000f800,0x220008114008100320808821,0x1fc00003f80001c00007000,0x23fc08117f88101c20807021,0x220008114008100020800021,0x41041000001041000,0,0x41041000001041000,0x41040000041⟩,⟨2181562496,0x7f00001fc0007c0001f,0x810a0040822008404421018,0x7f00001fc0003800007,0x810a7f40823fc8403821007,0x810a0040822008400021000,0x1000040000040001,0,0x1000040000040001,0x40041001041001040⟩,⟨8726249984,0x7e0000000007e0,0x9122448a2401461082042700,0x7e0000000000e0,0x9122448a247f4610820420e0,0x9122448a2401461082042000,0x40000001001000040,0,0x40000001001000040,0x1041040040041001⟩,⟨17452499968,0xfe03f800000003e0f8000000,0x4801408104086018084084,0xfe03f80000000380e0000000,0xfe4bf94081040b80e0084084,0x4801408104080000084084,0x41001041040000000,0,0x41001041040000000,0x40000001041041⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hI422:I422=j4 u_78 18556912256 L422 (B 3837):=by rfl
abbrev f422 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_78 18556912256 15257306432 u_30 u_67 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r422:List h7:=r5 u_30 u_67 0xa289259658a4921861 12 [] u_78 I422
lemma c422:d0 u_78 18556912256 15257306432 u_30 u_67 0xa289259658a4921861 12 L422=true:=by decide +kernel
abbrev o422k:List (Bool×h7):=(r422).flatMap (fun s=>p0 u_78 u_30 u_67 11 (true,s))
set_option maxHeartbeats 0 in
lemma o422s_0:((o422k).take 2).all (f422 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o422s_1:(((o422k).drop 2).take 4).all (f422 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o422s_2:(((o422k).drop 6).take 1).all (f422 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o422s_3:(((o422k).drop 7).take 5).all (f422 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o422s_4:(((o422k).drop 12).take 3).all (f422 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o422s_d5:((o422k).drop 15).all (f422 11)=true:=by decide +kernel
lemma o422s:(o422k).all (f422 11)=true:=I9 o422s_0 (n7 o422s_1 (n7 o422s_2 (n7 o422s_3 (n7 o422s_4 o422s_d5))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o422:(r422).all (fun s=>!j8 u_78 18556912256 15257306432 u_30 u_67 12 true s.ls s.pz s.ws)=true:=P9 u_78 18556912256 15257306432 u_30 u_67 9 r422 (by decide +kernel) o422s
lemma s422:SF u_78 3837 12:=pSL hI422 c422 (I s411 (I s416 (I s417 (I s409 (I s412 (I s418 (I s414 (I s410 (I s419 (I s420 (I s421 (I s415 a3)))))))))))) o422
set_option maxHeartbeats 0 in
lemma s423:SF u_19 1791 13:=pS u_57 u_58 u_51 0x20 0x1f [(u_50,14)] (I (sW 1791 s89) a3)
set_option maxHeartbeats 0 in
lemma s424:SF u_17 1789 13:=pS u_42 u_43 u_44 0x20 0x1f [(u_19,14)] (I (sM 1789 s423) a3)
set_option maxHeartbeats 0 in
lemma q425:RF u_17 3837 13 [u_13]:=pR u_42 u_43 u_44 0x20 0x20 [(u_78,13)] (I s422 a3)
lemma s426:SF u_17 3837 13:=sSp u_13 1789 s424 q425
set_option maxHeartbeats 0 in
lemma s427:SF u_0 3837 13:=pS u_8 u_11 u_3 0x20 0x1f [(u_17,14)] (I s426 a3)
set_option maxHeartbeats 0 in
lemma q428:RF u_0 4093 13 [u_16]:=pR u_8 u_11 u_3 0x20 0x20 [(u_23,13)] (I s407 a3)
lemma s429:SF u_0 4093 13:=sSp u_16 3837 s427 q428
lemma s430:SF 54774411264 4091 8:=tZ (Y 0x30634740944a4c648758954a5ca2897987d989b8dc65871b) s230
set_option maxHeartbeats 0 in
lemma s431:SF 208000 4089 8:=pS 10368 197632 511 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s432:SF 203840 4025 8:=pS 2048 201792 31 0 0 [] a3
lemma s433:SF 145600 3897 8:=tZ (Y 0x5865c71881ca50b28c2cd21130d351) s257
set_option maxHeartbeats 0 in
lemma s434:SF 79040 2873 8:=pS 8320 70720 255 0 0 [] a3
set_option maxHeartbeats 0 in
lemma q435:RF 212160 2873 9 [u_13]:=pR 10368 201792 32767 0x20 0x20 [(79040,9)] (I s434 a3)
lemma s436:SF 212160 2873 9:=sSp u_13 825 (sW 825 s390) q435
set_option maxHeartbeats 0 in
lemma q437:RF 212160 3897 9 [u_20]:=pR 10368 201792 32767 0x20 0x20 [(145600,9)] (I s433 a3)
lemma s438:SF 212160 3897 9:=sSp u_20 2873 s436 q437
set_option maxHeartbeats 0 in
lemma q439:RF 212160 4025 9 [u_7]:=pR 10368 201792 32767 0x20 0x20 [(203840,9)] (I s432 a3)
lemma s440:SF 212160 4025 9:=sSp u_7 3897 s438 q439
set_option maxHeartbeats 0 in
lemma q441:RF 212160 4089 9 [u_14]:=pR 10368 201792 32767 0x20 0x20 [(208000,9)] (I s431 a3)
lemma s442:SF 212160 4089 9:=sSp u_14 4025 s440 q441
set_option maxHeartbeats 0 in
lemma s443:SF 54761045184 4089 9:=pS 18253621376 36507423808 u_12 0x20 0x1f [(212160,10)] (I s442 a3)
set_option maxHeartbeats 0 in
lemma s444:SF 54774414528 4089 9:=pS 18262272128 36512142400 u_9 0x20 0x1f [(54761045184,10)] (I s443 a3)
set_option maxHeartbeats 0 in
lemma q445:RF 54774414528 4091 9 [4032]:=pR 18262272128 36512142400 u_9 0x20 0x20 [(54774411264,9)] (I s430 a3)
lemma s446:SF 54774414528 4091 9:=sSp 4032 4089 s444 q445
set_option maxHeartbeats 0 in
lemma s447:SF 27917395584 3579 5:=pS 17179878016 10737517568 u_25 0 0 [] a3
lemma s448:SF 2929344 3579 5:=tZ (Y 0x28640c8927d38554934d5) s447
set_option maxHeartbeats 0 in
lemma s449:SF 28998219456 3579 9:=pS 18253881984 10744337472 u_109 0x820 0x8e3 [(27917395584,6),(2929344,6)] (I s447 (I s448 a3))
set_option maxHeartbeats 0 in
lemma s450:SF 15466496 1535 10:=pS 8650752 6815744 63 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s451:SF 63366234112 1535 10:=pS 18262261760 45103972352 16777215 0x20 0x1f [(15466496,11)] (I s450 a3)
set_option maxHeartbeats 0 in
lemma s452:SF 63366475776 1531 10:=pS 18262269952 45104205824 1125899906842623 0x20 0x1f [(63366234112,11)] (I (sM 1531 s451) a3)
set_option maxHeartbeats 0 in
lemma s453:SF 63366479552 1531 10:=pS 18262272640 45104206912 u_30 0x20 0x1f [(63366475776,11)] (I s452 a3)
set_option maxHeartbeats 0 in
lemma q454:RF 63366479552 3579 10 [u_13]:=pR 18262272640 45104206912 u_30 0x20 0x20 [(28998219456,10)] (I s449 a3)
lemma s455:SF 63366479552 3579 10:=sSp u_13 1531 s453 q454
set_option maxHeartbeats 0 in
lemma q456:RF 63366479552 4091 10 [u_6]:=pR 18262272640 45104206912 u_30 0x20 0x20 [(54774414528,10)] (I s446 a3)
lemma s457:SF 63366479552 4091 10:=sSp u_6 3579 s455 q456
lemma s458:SF u_45 4091 3:=tZ (Y 0x48d591613717) s190
set_option maxHeartbeats 0 in
lemma s459:SF 63265546240 4091 8:=pS 18027126784 45238419456 u_109 0x20 0x24 [(u_45,4)] (I s458 a3)
set_option maxHeartbeats 0 in
lemma s460:SF u_98 4091 8:=pS 847260288 141263872 u_26 0x20 0x24 [(u_45,4)] (I s458 a3)
lemma s461:SF u_117 4091 3:=tZ (Y 0x48d5907d889c) s190
set_option maxHeartbeats 0 in
lemma s462:SF 53687299200 4091 5:=pS 17179879552 36507419648 u_25 0 0 [] a3
lemma s463:SF 27917395584 4091 5:=tZ (Y 0x2c944f8e1) s462
set_option maxHeartbeats 0 in
lemma s464:SF 63265549952 4091 10:=pS 18027129472 45238420480 u_1 0x820820820 0x9249a6861 [(63265546240,9),(u_98,9),(u_117,4),(u_45,4),(53687299200,6),(27917395584,6)] (I s459 (I s460 (I s461 (I s458 (I s462 (I s463 a3))))))
set_option maxHeartbeats 0 in
lemma s465:SF 869219520 4091 8:=pS 847521920 21697600 u_26 0 0 [] a3
lemma s466:SF 732871360 4091 8:=tZ (Y 0x60664770924a74b40f59529b) s465
lemma s467:SF 798720 4091 3:=tZ (Y 0x58c48d70d613353) s190
lemma s468:SF 2929344 4091 5:=tZ (Y 0x2862c940c44f8927d38d5493) s462
set_option maxHeartbeats 0 in
lemma s469:SF 954437120 4091 6:=pS 813697536 140739584 u_12 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s470:SF 939757056 4091 4:=pS 805308928 134448128 u_25 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s471:SF u_76 4091 10:=pS 847522432 158045248 u_1 0x820820820820 0x9639269a1861 [(u_98,9),(869219520,9),(732871360,9),(798720,4),(u_45,4),(2929344,6),(954437120,7),(939757056,5)] (I s460 (I s465 (I s466 (I s467 (I s458 (I s468 (I s469 (I s470 a3))))))))
lemma s472:SF 20406153216 4091 6:=tZ (Y 0x30634740a4c648758a7987d989c658) s227
lemma s473:SF u_129 4091 6:=tZ (Y 0x30634744a4c648758a6476065ca70a7867c78ca1c6) s227
lemma s474:SF 145600 4089 7:=tZ (Y 0x28640c) (sW 4089 s431)
set_option maxHeartbeats 0 in
lemma s475:SF 37581109440 4089 7:=pS 1073752192 36507357248 u_25 0x20 0x1f [(145600,8)] (I s474 a3)
set_option maxHeartbeats 0 in
lemma s476:SF u_113 4089 7:=pS 1082402944 36507881536 u_21 0x20 0x1f [(37581109440,8)] (I s475 a3)
set_option maxHeartbeats 0 in
lemma q477:RF u_113 4091 7 [4032]:=pR 1082402944 36507881536 u_21 0x20 0x20 [(u_129,7)] (I s473 a3)
lemma s478:SF u_113 4091 7:=sSp 4032 4089 s476 q477
set_option maxHeartbeats 0 in
lemma s479:SF 46182349504 3579 8:=pS 1082403456 45099946048 u_9 0 0 [] a3
set_option maxHeartbeats 0 in
lemma q480:RF 46182349504 4091 8 [u_6]:=pR 1082403456 45099946048 u_9 0x20 0x20 [(u_113,8)] (I s478 a3)
lemma s481:SF 46182349504 4091 8:=sSp u_6 3579 s479 q480
set_option maxHeartbeats 0 in
lemma s482:SF 29444126400 4091 8:=pS 18555609728 10888516672 u_9 0x20 0x24 [(u_117,4)] (I s461 a3)
set_option maxHeartbeats 0 in
lemma s483:SF 55616683200 4091 8:=pS 19092482176 36524201024 u_26 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s484:SF u_118 4095 5:=pS 17188260352 42955965440 u_25 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s485:SF u_104 4095 5:=pS 18262263808 34363933760 u_25 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s486:SF u_64 4095 7:=pS 18262264320 42955965504 u_21 0x820 0x861 [(u_118,6),(u_104,6)] (I s484 (I s485 a3))
set_option maxHeartbeats 0 in
lemma s487:SF 44034333248 4091 6:=pS 1082395136 42951938112 u_12 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s488:SF 53448478720 4091 6:=pS 19067568128 34380910592 u_21 0 0 [] a3
lemma s489:SF 835132480 4091 6:=tZ (Y 0x54618958a5cb3cc2526d8) s469
lemma s490:SF u_130 4095 7:=tZ (Y 0x2866126d571675759289e) s486
set_option maxHeartbeats 0 in
lemma s491:SF 62174764608 4091 9:=pS 19067570688 43107193920 u_30 0x820820820 0x8628a28a1 [(u_64,8),(44034333248,7),(954437120,7),(53448478720,7),(835132480,7),(u_130,8)] (I (sM 4091 s486) (I s487 (I s469 (I s488 (I s489 (I (sM 4091 s490) a3))))))
lemma s492:SF 3221237760 4091 3:=tZ (Y 0x58c48d30d7987dc718) s190
abbrev L493:List (ℕ×ℕ):=[(54774411264,9),(63366479552,11),(63265549952,11),(u_76,11),(20406153216,7),(u_129,7),(46182349504,9),(29444126400,9),(55616683200,9),(869219520,9),(62174764608,10),(u_45,4),(3221237760,4),(u_117,4)]
def I493:List J:=[⟨3776,0xfffffff00000000003fff,0x4040300806030103000000004100800100c33,0xfffffff000000000033cc,0x4040300806030103fffffff041008001033cc,0x4040300806030103000000004100800100000,0x41040000000041000001,0,0x41040000000041000001,0x1041041000041040⟩,⟨15466496,0x1ffff0000000000000007ff00000,0xc1c0e01818000000c0e06030100020b9c40084,0x1ffff00000000000000046300000,0xc1c0e018181ffff0c0e06030100020c6340084,0xc1c0e01818000000c0e0603010002080040084,0x41000001040000000000,0,0x41000001040000000000,0x41040001041041041⟩,⟨989855744,0x3ffffffe0000000000000000fff80000000,0x30200000000060103030080c00046c302000100,0x3ffffffe000000000000000093c80000000,0x30203ffffffe60103030080c000493c82000100,0x30200000000060103030080c000400002000100,0x41040000001041000041,0,0x41040000001041000041,0x1041040000041000⟩,⟨63350767616,0x3fffc00000000000000000000fff00000000000,0x300e060180e0c0c030300e3880440082208,0x3fffc000000000000000000001c700000000000,0x3ffff00e060180e0c0c0303001c780440082208,0x300e060180e0c0c03030000080440082208,0x40040000000040000,0,0x40040000000040000,0x41001001041041001041⟩,⟨1090785344,0x3fc000000000ff00000000003f00003f00000,0x10c00050180a250011104844100724102304411,0x3fc000000000ff00000000003800001c00000,0x10ffc050180a25ff11104844103824101c04411,0x10c00050180a250011104844100024100004411,0x40040000000000001000,0,0x40040000000000001000,0x1001041041041040041⟩,⟨2181570688,0x7fe0000ff00003ff000007800fc00f,0x404120280008020004212000208004884c000c,0x7fe0000ff00003ff0000030003c003,0x404120287fe8020ff42123ff2080030843c003,0x40412028000802000421200020800008400000,0x1000000000000000,0,0x1000000000000000,0x41040041041041041041⟩,⟨8726282752,0x3fc00000000000003f0,0x2928a4852291485264a480192410482108083c0,0x3fc0000000000000030,0x2928a4852291485264a4bfd9241048210808030,0x2928a4852291485264a48019241048210808000,0x41040041000041000001,0,0x41040041000041000001,0x1000041000041040⟩,⟨17452565504,0x3fc0000ff8000000000000000fc00f800000000,0x114920012412050a09048241c003821010822,0x3fc0000ff8000000000000000e000c000000000,0x3fd1492ff92412050a0904824e000c021010822,0x114920012412050a090482400000021010822,0x1040000001040000000,0,0x1040000001040000000,0x40001041040001041041⟩,⟨u_123,0x3ff00001ff0000ffc0000000f007c003c00,0x20200084440008880002120882090044023000,0x3ff00001ff0000ffc000000060038000c00,0x2023ff84441ff8880ffe120882060038020c00,0x20200084440008880002120882000000020000,0x41000000040001000000,0,0x41000000040001000000,0x41041001040041041⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hI493:I493=j4 u_23 u_66 L493 (B 4091):=by rfl
abbrev f493 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_23 u_66 u_77 u_56 u_46 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r493:List h7:=r5 u_56 u_46 0xa28a228e38e3965861863 12 [] u_23 I493
lemma c493:d0 u_23 u_66 u_77 u_56 u_46 0xa28a228e38e3965861863 12 L493=true:=by decide +kernel
abbrev o493k:List (Bool×h7):=(r493).flatMap (fun s=>p0 u_23 u_56 u_46 11 (true,s))
abbrev o493k2:List (Bool×h7):=(o493k).flatMap (p0 u_23 u_56 u_46 10)
set_option maxHeartbeats 0 in
lemma o493s2_0:((o493k2).take 133).all (f493 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o493s2_1:(((o493k2).drop 133).take 228).all (f493 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o493s2_2:(((o493k2).drop 361).take 135).all (f493 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o493s2_3:(((o493k2).drop 496).take 97).all (f493 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o493s2_4:(((o493k2).drop 593).take 156).all (f493 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o493s2_5:(((o493k2).drop 749).take 86).all (f493 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o493s2_6:(((o493k2).drop 835).take 14).all (f493 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o493s2_7:(((o493k2).drop 849).take 67).all (f493 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o493s2_8:(((o493k2).drop 916).take 224).all (f493 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o493s2_9:(((o493k2).drop 1140).take 179).all (f493 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o493s2_10:(((o493k2).drop 1319).take 161).all (f493 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o493s2_11:(((o493k2).drop 1480).take 83).all (f493 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o493s2_12:(((o493k2).drop 1563).take 122).all (f493 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o493s2_13:(((o493k2).drop 1685).take 145).all (f493 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o493s2_14:(((o493k2).drop 1830).take 92).all (f493 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o493s2_d15:((o493k2).drop 1922).all (f493 10)=true:=by decide +kernel
lemma o493s2:(o493k2).all (f493 10)=true:=I9 o493s2_0 (n7 o493s2_1 (n7 o493s2_2 (n7 o493s2_3 (n7 o493s2_4 (n7 o493s2_5 (n7 o493s2_6 (n7 o493s2_7 (n7 o493s2_8 (n7 o493s2_9 (n7 o493s2_10 (n7 o493s2_11 (n7 o493s2_12 (n7 o493s2_13 (n7 o493s2_14 o493s2_d15))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o493s:(o493k).all (f493 11)=true:=X6 u_23 u_66 u_77 u_56 u_46 8 o493k (by decide +kernel) o493s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o493:(r493).all (fun s=>!j8 u_23 u_66 u_77 u_56 u_46 12 true s.ls s.pz s.ws)=true:=P9 u_23 u_66 u_77 u_56 u_46 9 r493 (by decide +kernel) o493s
lemma s493:SF u_23 4091 12:=pSL hI493 c493 (I s430 (I s457 (I s464 (I s471 (I s472 (I s473 (I s481 (I s482 (I s483 (I s465 (I s491 (I s458 (I s492 (I s461 a3)))))))))))))) o493
lemma s494:SF u_69 3835 7:=tZ (Y 0x5cd4ce5903913548df7e0) s61
lemma s495:SF u_83 3835 6:=tZ (Y 0x38c48d4cc59050d7997da89c) s64
lemma s496:SF 1597440 3835 3:=tZ (Y 0x50d4ce68e64d) s66
set_option maxHeartbeats 0 in
lemma s497:SF u_28 3835 10:=pS u_71 u_122 u_9 u_48 0x268e2 [(u_69,8),(u_83,7),(1597440,4)] (I s494 (I s495 (I s496 a3)))
lemma s498:SF 16252928 3327 11:=tZ (Y 0x5125535d2) s382
set_option maxHeartbeats 0 in
lemma s499:SF 66588246016 3327 11:=pS 17189306368 49398939648 2097151 0x20 0x1f [(16252928,12)] (I s498 a3)
set_option maxHeartbeats 0 in
lemma s500:SF 67628433408 3327 11:=pS 18028167168 49600266240 18014398509481983 0x20 0x1f [(66588246016,12)] (I s499 a3)
set_option maxHeartbeats 0 in
lemma s501:SF u_90 3323 11:=pS u_71 49600512000 u_107 0x20 0x1f [(67628433408,12)] (I (sM 3323 s500) a3)
set_option maxHeartbeats 0 in
lemma q502:RF u_90 3835 11 [u_6]:=pR u_71 49600512000 u_107 0x20 0x20 [(u_28,11)] (I s497 a3)
lemma s503:SF u_90 3835 11:=sSp u_6 3323 s501 q502
lemma s504:SF 65498251264 3775 11:=tZ (Y 0x7928138558968d75d2496) s382
lemma s505:SF 59055800320 3647 11:=tZ (Y 0x7927d38158968d75d2496) s382
set_option maxHeartbeats 0 in
lemma q506:RF u_4 3647 12 [u_6]:=pR 18253611008 49392123904 255 0x20 0x20 [(59055800320,12)] (I s505 a3)
lemma s507:SF u_4 3647 12:=sSp u_6 3135 (sW 3135 s45) q506
set_option maxHeartbeats 0 in
lemma q508:RF u_4 3775 12 [u_7]:=pR 18253611008 49392123904 255 0x20 0x20 [(65498251264,12)] (I s504 a3)
lemma s509:SF u_4 3775 12:=sSp u_7 3647 s507 q508
set_option maxHeartbeats 0 in
lemma s510:SF u_50 3775 12:=pS u_121 49610227712 u_12 0x20 0x1f [(u_4,13)] (I s509 a3)
set_option maxHeartbeats 0 in
lemma s511:SF u_19 3775 12:=pS u_57 u_58 u_51 0x20 0x1f [(u_50,13)] (I s510 a3)
set_option maxHeartbeats 0 in
lemma s512:SF u_15 3771 12:=pS u_18 u_35 u_36 0x20 0x1f [(u_19,13)] (I (sM 3771 s511) a3)
set_option maxHeartbeats 0 in
lemma q513:RF u_15 3835 12 [u_14]:=pR u_18 u_35 u_36 0x20 0x20 [(u_90,12)] (I s503 a3)
lemma s514:SF u_15 3835 12:=sSp u_14 3771 s512 q513
set_option maxHeartbeats 0 in
lemma q515:RF u_0 3835 13 [4032]:=pR u_8 u_11 u_3 0x20 0x20 [(u_15,13)] (I s514 a3)
lemma s516:SF u_0 3835 13:=sSp 4032 3833 (sM 3833 s427) q515
set_option maxHeartbeats 0 in
lemma q517:RF u_0 4091 13 [u_16]:=pR u_8 u_11 u_3 0x20 0x20 [(u_23,13)] (I s493 a3)
lemma s518:SF u_0 4091 13:=sSp u_16 3835 s516 q517
lemma s519:SF u_95 4079 8:=tZ (Y 0x7126934d461675751989e81f) s191
lemma s520:SF 64356089856 4079 9:=tZ (Y 0x7126934d46d561675751989e81f) s207
lemma s521:SF u_131 4079 3:=tZ (Y 0x7527965988dc718) s190
lemma s522:SF 402654720 4079 3:=tZ (Y 0x70960a2522966d6) s190
lemma s523:SF u_38 4079 3:=tZ (Y 0x586609252715552) s209
set_option maxHeartbeats 0 in
lemma s524:SF u_84 4079 9:=pS 19067570688 43106960448 u_26 u_39 0x965961 [(u_130,8),(u_131,4),(402654720,4),(u_38,4)] (I (sM 4079 s490) (I s521 (I s522 (I s523 a3))))
lemma s525:SF u_61 4079 9:=tZ (Y 0x7c67878898ca24b54c60d6506d13523134134567174d22a1) s324
lemma s526:SF u_94 4079 6:=tZ (Y 0x7126934944d675759851989e81f79f) s188
lemma s527:SF 29444015808 4079 7:=tZ (Y 0x2862c76126556d67175925d555289e8df) s208
set_option maxHeartbeats 0 in
lemma s528:SF 54539062400 4079 7:=pS 18027120768 36511941632 u_12 0 0 [] a3
lemma s529:SF 29451091968 4079 7:=tZ (Y 0x8928134948558d64d759851961a55b5dc65d71e69f) s213
lemma s530:SF 46903590912 4079 7:=tZ (Y 0x7126934946d54d675759851989e81f79f) s213
lemma s531:SF 63265312384 3567 8:=tZ (Y 0x2463464ca64b54c6c67d085189240c7178d844618c) s465
set_option maxHeartbeats 0 in
lemma q532:RF 63265312384 4079 8 [u_6]:=pR 18027121280 45238191104 u_26 0x20 0x20 [(54539062400,8)] (I s528 a3)
lemma s533:SF 63265312384 4079 8:=sSp u_6 3567 s531 q532
lemma s534:SF u_80 4079 3:=tZ (Y 0x7126134d6499) s190
lemma s535:SF 3271557120 4079 3:=tZ (Y 0x6527965987dc718) s190
lemma s536:SF 596377600 4079 4:=tZ (Y 0x4884c960b2486547552d7557) s222
lemma s537:SF 834928640 4079 4:=tZ (Y 0x48858960b2487147552d7557) s222
lemma s538:SF 436209280 4079 4:=tZ (Y 0x2c71c820a6546d57175d4) s222
lemma s539:SF 20719861760 4079 4:=tZ (Y 0x60864970b7947d58975485095cb) s222
lemma s540:SF 939527680 4079 4:=tZ (Y 0x2886d4715757554) s222
abbrev L541:List (ℕ×ℕ):=[(u_95,9),(64356089856,10),(u_84,10),(u_61,10),(u_94,7),(29444015808,8),(54539062400,8),(29451091968,8),(46903590912,8),(u_130,8),(63265312384,9),(402654720,4),(u_38,4),(u_80,4),(u_131,4),(3271557120,4),(596377600,5),(834928640,5),(436209280,5),(20719861760,5),(939527680,5)]
def I541:List J:=[⟨3776,0xffffc0000000fff,0x841821861000002102001633,0xffffc00000009cc,0x841821861ffffc21020019cc,0x841821861000002102001000,0x40041041041000001040001000041,0,0x40041041041000001040001000041,0x1001000000000041040001040041000⟩,⟨15466496,0x7ff0000000001ff000,0x338e0c60000e30c40042ee044,0x7ff000000000111000,0x338e0c67ff0e30c4004311044,0x338e0c60000e30c4004200044,0x1041000041000040040000040000000,0,0x1041000041000040040000040000000,0x41000041001001041001041041⟩,⟨63350767616,0xffc000000000003ff00000000,0x3071861cc18c39c81100908,0xffc0000000000006300000000,0xfff071861cc18c06381100908,0x3071861cc18c00081100908,0x1001041000041040000000000000000,0,0x1001041000041040000000000000000,0x40000041000001041041041041041⟩,⟨1090781248,0x7c000001f000001f0001f000,0x48008208a0104100328411211,0x7c000001f000001c0000e000,0x4fc08208bf104101c2840e211,0x48008208a0104100028400211,0x1001000000000041000001000000000,0,0x1001000000000041000001000000000,0x40041041041000041040041041041⟩,⟨2181562496,0x1f800000fc0001e0000f,0x109214020442900840122200c,0x1f800000fc0000c00003,0x109215fa04429fc8400c22003,0x1092140204429008400022000,0x1000040001001040040000000001000,0,0x1000040001001040040000000001000,0x41001040040001001041041040041⟩,⟨8726249984,0x1f0000000001f0,0xa52428a50aa406508508441c0,0x1f000000000030,0xa52428a50aa5f650850844030,0xa52428a50aa40650850844000,0x40041041041000000001001000001,0,0x40041041041000000001001000001,0x1001000000000041041040040041040⟩,⟨17452499968,0xf8007e000000003e01e000000,0x249005041082086006088422,0xf8007e0000000038018000000,0xfa497e50410820b8018088422,0x249005041082080000088422,0x1041040000001000001000000,0,0x1041040000001000001000000,0x1041040000001041040041040041041⟩,⟨34904999936,0x3f8007e0fe00000e01e0e00,0x410010010821080100800,0x3f8007e0fe00000600e0600,0x3fc107f0ff08210600e0600,0x410010010821000000000,0x41000040041040000040040040000,0,0x41000040041040000040040040000,0x1000041001000001041001001001041⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hI541:I541=j4 u_27 u_75 L541 (B 4079):=by rfl
abbrev f541 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_27 u_75 u_85 u_49 u_135 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r541:List h7:=r5 u_49 u_135 0x269a69a69e79e79e28e38e38e4861862 11 [] u_27 I541
lemma c541:d0 u_27 u_75 u_85 u_49 u_135 0x269a69a69e79e79e28e38e38e4861862 11 L541=true:=by decide +kernel
abbrev o541k:List (Bool×h7):=(r541).flatMap (fun s=>p0 u_27 u_49 u_135 10 (true,s))
set_option maxHeartbeats 0 in
lemma o541s_0:((o541k).take 24).all (f541 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o541s_1:(((o541k).drop 24).take 19).all (f541 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o541s_2:(((o541k).drop 43).take 16).all (f541 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o541s_3:(((o541k).drop 59).take 28).all (f541 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o541s_4:(((o541k).drop 87).take 19).all (f541 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o541s_5:(((o541k).drop 106).take 14).all (f541 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o541s_d6:((o541k).drop 120).all (f541 10)=true:=by decide +kernel
lemma o541s:(o541k).all (f541 10)=true:=I9 o541s_0 (n7 o541s_1 (n7 o541s_2 (n7 o541s_3 (n7 o541s_4 (n7 o541s_5 o541s_d6)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o541:(r541).all (fun s=>!j8 u_27 u_75 u_85 u_49 u_135 11 true s.ls s.pz s.ws)=true:=P9 u_27 u_75 u_85 u_49 u_135 8 r541 (by decide +kernel) o541s
lemma s541:SF u_27 4079 11:=pSL hI541 c541 (I s519 (I s520 (I s524 (I s525 (I s526 (I s527 (I s528 (I s529 (I s530 (I (sM 4079 s490) (I s533 (I s522 (I s523 (I s534 (I s521 (I s535 (I s536 (I s537 (I s538 (I s539 (I s540 a3))))))))))))))))))))) o541
set_option maxHeartbeats 0 in
lemma q542:RF u_23 4079 12 [u_2]:=pR u_66 u_77 u_56 0x20 0x20 [(u_27,12)] (I s541 a3)
lemma s543:SF u_23 4079 12:=sSp u_2 4075 (sM 4075 s493) q542
lemma s544:SF u_126 3823 8:=tZ (Y 0x34638740950a2465476c669219348a7c76168161d94ca88a65c29c) s230
lemma s545:SF 58902183936 3823 8:=tZ (Y 0x59269365461275771289e81f) s63
lemma s546:SF 920346624 3823 8:=tZ (Y 0x78d7ce8108d13526136546967573934944d651c41c45659c) s63
set_option maxHeartbeats 0 in
lemma s547:SF 58888249344 3823 7:=pS 18018738176 40869511168 u_12 0 0 [] a3
lemma s548:SF u_54 3823 3:=tZ (Y 0x593654693714) s66
set_option maxHeartbeats 0 in
lemma s549:SF u_28 3823 10:=pS u_71 u_122 u_9 0x20820820 0x268a1861 [(u_126,9),(58902183936,9),(920346624,9),(58888249344,8),(u_54,4)] (I s544 (I s545 (I s546 (I s547 (I s548 a3)))))
set_option maxHeartbeats 0 in
lemma s550:SF u_90 3311 11:=pS u_71 49600512000 u_107 0x20 0x1f [(67628433408,12)] (I (sM 3311 s500) a3)
set_option maxHeartbeats 0 in
lemma q551:RF u_90 3823 11 [u_6]:=pR u_71 49600512000 u_107 0x20 0x20 [(u_28,11)] (I s549 a3)
lemma s552:SF u_90 3823 11:=sSp u_6 3311 s550 q551
set_option maxHeartbeats 0 in
lemma s553:SF u_15 3759 12:=pS u_18 u_35 u_36 0x20 0x1f [(u_19,13)] (I (sM 3759 s511) a3)
set_option maxHeartbeats 0 in
lemma q554:RF u_15 3823 12 [u_14]:=pR u_18 u_35 u_36 0x20 0x20 [(u_90,12)] (I s552 a3)
lemma s555:SF u_15 3823 12:=sSp u_14 3759 s553 q554
set_option maxHeartbeats 0 in
lemma q556:RF u_0 3823 13 [4032]:=pR u_8 u_11 u_3 0x20 0x20 [(u_15,13)] (I s555 a3)
lemma s557:SF u_0 3823 13:=sSp 4032 3821 (sM 3821 s427) q556
set_option maxHeartbeats 0 in
lemma q558:RF u_0 4079 13 [u_16]:=pR u_8 u_11 u_3 0x20 0x20 [(u_23,13)] (I s543 a3)
lemma s559:SF u_0 4079 13:=sSp u_16 3823 s557 q558
lemma s560:SF 38168309760 4063 6:=tZ (Y 0x30634744a7527937d68dc7124934d6) s227
lemma s561:SF 20719939584 4063 6:=tZ (Y 0x80c88d8d031435641769871975951e59f5df) s188
lemma s562:SF u_132 4063 6:=tZ (Y 0x8068ca88b1942962d769875c51e) s188
lemma s563:SF u_115 4063 6:=tZ (Y 0x8068878ca1941d629769871975951e59f5df) s188
lemma s564:SF 53687299200 4063 6:=tZ (Y 0x2c664760a7061cd1902913524134567d68928d34d6) s227
lemma s565:SF 37581109440 4063 6:=tZ (Y 0x6066472ca70a18c1cd2913123534567927d38d6) s227
lemma s566:SF u_115 3935 7:=tZ (Y 0x38634744a1876137147976937d3754894517) s53
set_option maxHeartbeats 0 in
lemma s567:SF 55616474304 3935 7:=pS 19092473984 36524000320 u_12 0x20 0x1f [(u_115,8)] (I s566 a3)
set_option maxHeartbeats 0 in
lemma q568:RF 55616474304 4063 7 [u_7]:=pR 19092473984 36524000320 u_12 0x20 0x20 [(u_132,7)] (I s562 a3)
lemma s569:SF 55616474304 4063 7:=sSp u_7 3935 s567 q568
lemma s570:SF 54761045184 4063 7:=tZ (Y 0x2882c940e44f7927d38948d5) s307
lemma s571:SF 35433482304 4063 3:=tZ (Y 0x60670b1922d67928d6) s190
lemma s572:SF u_131 4063 3:=tZ (Y 0x7527968dc712496) s190
lemma s573:SF 3271557120 4063 3:=tZ (Y 0x6527967127d2496) s190
lemma s574:SF u_117 4063 3:=tZ (Y 0x70d6103524167d6892) s190
lemma s575:SF 51539610624 4063 3:=tZ (Y 0x60a70b2922d68928d6) s190
lemma s576:SF 3221225664 4063 3:=tZ (Y 0x6067071921d67927d6) s190
set_option maxHeartbeats 0 in
lemma s577:SF 55616683200 4063 10:=pS 19092482176 36524201024 u_26 u_46 0x9a69a69a68a28e38e38e3 [(38168309760,7),(20719939584,7),(u_132,7),(u_115,7),(53687299200,7),(37581109440,7),(55616474304,8),(54761045184,8),(35433482304,4),(u_131,4),(3271557120,4),(u_117,4),(51539610624,4),(3221225664,4)] (I s560 (I s561 (I s562 (I s563 (I s564 (I s565 (I s569 (I s570 (I s571 (I s572 (I s573 (I s574 (I s575 (I s576 a3))))))))))))))
set_option maxHeartbeats 0 in
lemma s578:SF 54774202368 4055 11:=pS 18262261760 u_127 65535 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s579:SF u_95 4055 11:=pS 19101122560 36528717824 u_12 0x20 0x1f [(54774202368,12)] (I s578 a3)
set_option maxHeartbeats 0 in
lemma s580:SF u_86 4055 11:=pS 19101130752 36528918528 u_26 0x20 0x1f [(u_95,12)] (I s579 a3)
set_option maxHeartbeats 0 in
lemma s581:SF 55630052544 4055 11:=pS 19101132928 36528919616 u_49 0x20 0x1f [(u_86,12)] (I s580 a3)
set_option maxHeartbeats 0 in
lemma q582:RF 55630052544 4063 11 [u_29]:=pR 19101132928 36528919616 u_49 0x20 0x20 [(55616683200,11)] (I s577 a3)
lemma s583:SF 55630052544 4063 11:=sSp u_29 4055 s581 q582
lemma s584:SF u_128 3551 8:=tZ (Y 0x78748960a8536d6899) s230
set_option maxHeartbeats 0 in
lemma s585:SF 62174527488 3551 8:=pS 19067568128 43106959360 u_21 0 0 [] a3
lemma s586:SF 44711283264 3551 6:=tZ (Y 0x30648978b24d2d060d6d375640d59389385f4df8df) s64
lemma s587:SF u_118 3551 6:=tZ (Y 0x48930a78b24a28d2d054d5d358d40d89384d8df4cd) s64
set_option maxHeartbeats 0 in
lemma s588:SF u_84 3551 10:=pS 19067570688 43106960448 u_26 u_39 0x8e3861 [(u_128,9),(62174527488,9),(44711283264,7),(u_118,7)] (I s584 (I s585 (I s586 (I s587 a3))))
set_option maxHeartbeats 0 in
lemma s589:SF 989855744 3455 11:=pS 838860800 150994944 63 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s590:SF 64340623360 3423 11:=pS u_121 45248151552 33554431 0x20 0x1f [(989855744,12)] (I (sM 3423 s589) a3)
set_option maxHeartbeats 0 in
lemma s591:SF 64356089856 3423 11:=pS 19101122560 45254967296 u_74 0x20 0x1f [(64340623360,12)] (I s590 a3)
set_option maxHeartbeats 0 in
lemma s592:SF u_27 3423 11:=pS u_75 u_85 u_49 0x20 0x1f [(64356089856,12)] (I s591 a3)
set_option maxHeartbeats 0 in
lemma q593:RF u_27 3551 11 [u_7]:=pR u_75 u_85 u_49 0x20 0x20 [(u_84,11)] (I s588 a3)
lemma s594:SF u_27 3551 11:=sSp u_7 3423 s592 q593
set_option maxHeartbeats 0 in
lemma q595:RF u_23 3551 12 [u_2]:=pR u_66 u_77 u_56 0x20 0x20 [(u_27,12)] (I s594 a3)
lemma s596:SF u_23 3551 12:=sSp u_2 3547 (sM 3547 s493) q595
set_option maxHeartbeats 0 in
lemma q597:RF u_23 4063 12 [u_6]:=pR u_66 u_77 u_56 0x20 0x20 [(55630052544,12)] (I s583 a3)
lemma s598:SF u_23 4063 12:=sSp u_6 3551 s596 q597
lemma s599:SF u_69 3807 7:=tZ (Y 0x88d7ce8d03914133544565174e0) s61
lemma s600:SF u_63 3807 6:=tZ (Y 0x50c64d69071241334c3168967d37928125934d2) s64
lemma s601:SF u_53 3807 3:=tZ (Y 0x5936546938148934d4) s66
set_option maxHeartbeats 0 in
lemma s602:SF u_28 3807 10:=pS u_71 u_122 u_9 u_48 0x268e2 [(u_69,8),(u_63,7),(u_53,4)] (I s599 (I s600 (I s601 a3)))
lemma s603:SF 57996438912 3807 10:=tZ (Y 0x1c68868082c984a78970d68e6d06113525933955534974114537c92898c9246) s411
lemma s604:SF u_116 3807 10:=tZ (Y 0x1c68862887095884d28522546d554865879819a6084947c8808694) s411
lemma s605:SF u_47 3807 10:=tZ (Y 0x40888958a70b20d24e28d2d15533547d34d46576d745a8d75da8543a0814) s497
lemma s606:SF 23628088704 3807 7:=tZ (Y 0x8877c880a1cd20e290413354396) s57
set_option maxHeartbeats 0 in
lemma s607:SF 50175937408 3807 8:=pS 579865216 49596072192 u_9 0 0 [] a3
lemma s608:SF 3728256 3839 6:=tZ (Y 0x2066474c61c924a70d58e28f3526064941953d5515) s227
lemma s609:SF 41449840640 3807 6:=tZ (Y 0x3463894cb50c78684964f8d169218b24c7552d748f54f5cf7cf30f3e0) s487
lemma s610:SF 47994374912 3807 6:=tZ (Y 0x28850f69081170f6d58567575908cf4113d1) s469
set_option maxHeartbeats 0 in
lemma s611:SF 50176125824 3807 10:=pS 579873408 49596252416 u_30 u_39 0x8e38e1 [(50175937408,9),(3728256,7),(41449840640,7),(47994374912,7)] (I s607 (I (sM 3807 s608) (I s609 (I s610 a3))))
lemma s612:SF 67612438400 3807 10:=tZ (Y 0x7c83494ca64b84e5506d14147148978da5d4) s611
abbrev L613:List (ℕ×ℕ):=[(u_28,11),(57996438912,11),(u_116,11),(u_47,11),(23628088704,8),(50176125824,11),(67612438400,11)]
def I613:List J:=[⟨3968,0x7fffffff0000000003fff,0x40180200c030101800000000201000100c33,0x7fffffff00000000033cc,0x40180200c030101ffffffff02010001033cc,0x40180200c030101800000000201000100000,1,0,1,0x1041041040⟩,⟨253952,0xff8000000000000000fc000,0x380e01c0f01c0e000070380f042200823d040,0xff8000000000000000c0000,0x380e01c0f01c0eff8070380f04220082c1040,0x380e01c0f01c0e000070380f0422008201040,17043456,0,17043456,0x1040000041⟩,⟨16252928,0x3ffff000000000000000fff00000,0xc0700603000000060380c0300804171c40084,0x3ffff0000000000000008e300000,0xc070060303ffff060380c030080418e340084,0xc0700603000000060380c0300804100040084,0x1000000000,0,0x1000000000,0x41041041⟩,⟨1040187392,0x3fffffffc0000000000000001fff00000000,0x300000000006010180c0100c000d8602000100,0x3fffffffc000000000000000127900000000,0x303fffffffc6010180c0100c00127902000100,0x300000000006010180c0100c00000002000100,16777280,0,16777280,0x1040041001⟩,⟨2181570688,0x1ffc0000ff800007ff0000f000fc00f,0x40900a00008020001082400010009104c000c,0x1ffc0000ff800007ff000060003c003,0x40900a1ffc8020ff908247ff100061043c003,0x40900a0000802000108240001000010400000,262144,0,262144,0x1041001041⟩,⟨8726282752,0xff80000000000003f0,0x292242489224852524920029240904208083c0,0xff8000000000000030,0x29224248922485252492ffa924090420808030,0x29224248922485252492002924090420808000,16777281,0,16777281,0x1040041000⟩,⟨17452565504,0x3fc007fe00000000000000000fe1f000000000,0x49000248120505024090240e07041010822,0x3fc007fe00000000000000000f018000000000,0x3fc497fe24812050502409024f018041010822,0x49000248120505024090240000041010822,0x40000000,0,0x40000000,0x1001041041⟩,⟨u_123,0x3ff800003ff00007ff0000001e00f8003c00,0x2000411080008880000824088120088023000,0x3ff800003ff00007ff0000000c0070000c00,0x23ffc11083ff88807ff8240880c0070020c00,0x2000411080008880000824088000000020000,16781312,0,16781312,0x1040040041⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hI613:I613=j4 u_32 u_79 L613 (B 3807):=by rfl
abbrev f613 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_32 u_79 u_101 u_31 u_34 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r613:List h7:=r5 u_31 u_34 0x228a58a28a2 13 [] u_32 I613
lemma c613:d0 u_32 u_79 u_101 u_31 u_34 0x228a58a28a2 13 L613=true:=by decide +kernel
abbrev o613k:List (Bool×h7):=(r613).flatMap (fun s=>p0 u_32 u_31 u_34 12 (true,s))
abbrev o613k2:List (Bool×h7):=(o613k).flatMap (p0 u_32 u_31 u_34 11)
set_option maxHeartbeats 0 in
lemma o613s2_0:((o613k2).take 5).all (f613 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o613s2_1:(((o613k2).drop 5).take 6).all (f613 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o613s2_2:(((o613k2).drop 11).take 10).all (f613 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o613s2_3:(((o613k2).drop 21).take 6).all (f613 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o613s2_4:(((o613k2).drop 27).take 19).all (f613 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o613s2_5:(((o613k2).drop 46).take 34).all (f613 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o613s2_d6:((o613k2).drop 80).all (f613 11)=true:=by decide +kernel
lemma o613s2:(o613k2).all (f613 11)=true:=I9 o613s2_0 (n7 o613s2_1 (n7 o613s2_2 (n7 o613s2_3 (n7 o613s2_4 (n7 o613s2_5 o613s2_d6)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o613s:(o613k).all (f613 12)=true:=X6 u_32 u_79 u_101 u_31 u_34 9 o613k (by decide +kernel) o613s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o613:(r613).all (fun s=>!j8 u_32 u_79 u_101 u_31 u_34 13 true s.ls s.pz s.ws)=true:=P9 u_32 u_79 u_101 u_31 u_34 10 r613 (by decide +kernel) o613s
lemma s613:SF u_32 3807 13:=pSL hI613 c613 (I s602 (I s603 (I s604 (I s605 (I s606 (I s611 (I s612 a3))))))) o613
set_option maxHeartbeats 0 in
lemma s614:SF u_0 3807 13:=pS u_8 u_11 u_3 0x20 0x1f [(u_32,14)] (I s613 a3)
set_option maxHeartbeats 0 in
lemma q615:RF u_0 4063 13 [u_16]:=pR u_8 u_11 u_3 0x20 0x20 [(u_23,13)] (I s598 a3)
lemma s616:SF u_0 4063 13:=sSp u_16 3807 s614 q615
lemma s617:SF u_27 4031 11:=tZ (Y 0x7c63494ca64b24c54c6d085189240c7178d844c) s583
set_option maxHeartbeats 0 in
lemma s618:SF u_17 3775 12:=pS u_42 u_43 u_44 0x20 0x1f [(u_19,13)] (I s511 a3)
set_option maxHeartbeats 0 in
lemma q619:RF u_17 4031 12 [u_16]:=pR u_42 u_43 u_44 0x20 0x20 [(u_27,12)] (I s617 a3)
lemma s620:SF u_17 4031 12:=sSp u_16 3775 s618 q619
set_option maxHeartbeats 0 in
lemma q621:RF u_0 4031 13 [u_2]:=pR u_8 u_11 u_3 0x20 0x20 [(u_17,13)] (I s620 a3)
lemma s622:SF u_0 4031 13:=sSp u_2 4027 (sM 4027 s518) q621
lemma s623:SF 24702185472 3967 8:=tZ (Y 0x68c50d8106527d631279c) s253
lemma s624:SF 54774411264 3967 8:=tZ (Y 0x68c50d30e81039165244d7d635779c8d0) s253
lemma s625:SF u_86 3951 9:=tZ (Y 0x30634940a44b8466ca54b7921934cb6164978d62d964a75c5dc89c29f) (sW 2045 s381)
set_option maxHeartbeats 0 in
lemma q626:RF u_86 3967 9 [u_5]:=pR 19101130752 36528918528 u_26 0x20 0x20 [(54774411264,9)] (I s624 a3)
lemma s627:SF u_86 3967 9:=sSp u_5 3951 s625 q626
lemma s628:SF 7635468288 3967 6:=tZ (Y 0x50668778a6521c67d681c70a) s227
lemma s629:SF u_60 3967 6:=tZ (Y 0x80c50d69189259330d3537178d85d9499619) s188
lemma s630:SF 7518056448 3967 6:=tZ (Y 0x30634738a60648718a6471d451678a7d681c70a) s227
lemma s631:SF u_81 3967 6:=tZ (Y 0x50d80e69159388d3537175d98d1399459) s188
set_option maxHeartbeats 0 in
lemma s632:SF u_106 3967 9:=pS 1653874688 40886751232 u_9 u_39 0x8a28a2 [(7635468288,7),(u_60,7),(7518056448,7),(u_81,7)] (I s628 (I s629 (I s630 (I s631 a3))))
lemma s633:SF u_28 3967 9:=tZ (Y 0x34838940a44b50880920a68b59388a4d52957175d98cb65b2db55f8497c9) s216
lemma s634:SF u_82 3967 9:=tZ (Y 0x30634738940a8462475476ca7921934945076167d61d94da68a65c89c2965a0) s368
lemma s635:SF u_129 3967 6:=tZ (Y 0x30634744a60648718a6475d61d678a7d68dc70a) s227
lemma s636:SF 20719939584 3967 6:=tZ (Y 0x80c50d69030d3564178d85d961975c65c89e59f79f71f) s188
lemma s637:SF 3271557120 3967 3:=tZ (Y 0x6527967dc716) s190
lemma s638:SF 3221237760 3967 3:=tZ (Y 0x60c48d30d3567967dc716) s190
lemma s639:SF 1597440 3967 3:=tZ (Y 0x48d60e593714393) s190
lemma s640:SF u_96 3967 3:=tZ (Y 0x4d259271451265849861a) s190
set_option maxHeartbeats 0 in
lemma s641:SF u_22 3967 11:=pS u_18 u_72 u_1 u_99 0x279e79e4924921861862 [(24702185472,9),(u_86,10),(u_106,10),(u_28,10),(u_82,10),(u_129,7),(u_60,7),(20719939584,7),(7635468288,7),(3271557120,4),(3221237760,4),(1597440,4),(u_96,4)] (I s623 (I s627 (I s632 (I s633 (I s634 (I s635 (I s629 (I s636 (I s628 (I s637 (I s638 (I s639 (I s640 a3)))))))))))))
set_option maxHeartbeats 0 in
lemma s642:SF u_19 3455 12:=pS u_57 u_58 u_51 0x20 0x1f [(u_50,13)] (I (sW 3455 s71) a3)
set_option maxHeartbeats 0 in
lemma s643:SF u_15 3455 12:=pS u_18 u_35 u_36 0x20 0x1f [(u_19,13)] (I s642 a3)
set_option maxHeartbeats 0 in
lemma q644:RF u_15 3967 12 [u_6]:=pR u_18 u_35 u_36 0x20 0x20 [(u_22,12)] (I s641 a3)
lemma s645:SF u_15 3967 12:=sSp u_6 3455 s643 q644
set_option maxHeartbeats 0 in
lemma q646:RF u_0 3967 13 [4032]:=pR u_8 u_11 u_3 0x20 0x20 [(u_15,13)] (I s645 a3)
lemma s647:SF u_0 3967 13:=sSp 4032 3965 (sM 3965 s429) q646
lemma s648:SF 23997187456 3839 8:=tZ (Y 0x2062475465076ca6921934877d36168161d94d988a65c29c) s230
lemma s649:SF 511182720 3839 8:=tZ (Y 0x6474c83497ca1c920e25068e39581671059541b89b) s253
lemma s650:SF u_73 3839 6:=tZ (Y 0x206707586512613693) s227
lemma s651:SF u_62 3839 6:=tZ (Y 0x2066474c61c924a51260619555669670a29b) s227
lemma s652:SF u_63 3839 6:=tZ (Y 0x5066877ca8121934936168961d94d965c59c) s227
lemma s653:SF 783813504 1791 7:=tZ (Y 0x2c78c85c920a7472938945952557151d97da4db51555a) s528
set_option maxHeartbeats 0 in
lemma q654:RF 783813504 3839 7 [u_13]:=pR 579865216 203948288 u_12 0x20 0x20 [(u_62,7)] (I s651 a3)
lemma s655:SF 783813504 3839 7:=sSp u_13 1791 s653 q654
set_option maxHeartbeats 0 in
lemma q656:RF 50175937408 3839 8 [u_4]:=pR 579865216 49596072192 u_9 0x20 0x20 [(783813504,8)] (I s655 a3)
lemma s657:SF 50175937408 3839 8:=sSp u_4 3807 s607 q656
set_option maxHeartbeats 0 in
lemma s658:SF u_47 3839 8:=pS u_108 47452259584 u_9 0 0 [] a3
lemma s659:SF u_33 3839 3:=tZ (Y 0x588709212494615254515) s190
lemma s660:SF u_54 3839 3:=tZ (Y 0x512616696) s190
lemma s661:SF u_96 3839 3:=tZ (Y 0x4d261249451665671659a) s190
lemma s662:SF u_53 3839 3:=tZ (Y 0x51261681689c) s190
abbrev L663:List (ℕ×ℕ):=[(23997187456,9),(511182720,9),(u_73,7),(u_62,7),(u_63,7),(50175937408,9),(u_47,9),(u_33,4),(u_54,4),(u_96,4),(u_53,4)]
def I663:List J:=[⟨3968,0xfffff8000000fff,0x40c083061000000204001633,0xfffff80000009cc,0x40c083061fffff82040019cc,0x40c083061000000204001000,0x1041000001000000,0,0x1041000001000000,0x41040041041⟩,⟨16252928,0xfff0000000003ff000,0x187030c000070c184085ce044,0xfff000000000231000,0x187030cfff070c18408631044,0x187030c000070c18408400044,0,0,0,0x1041041041041041⟩,⟨1040187392,0x3fffff0000000001ffc00000,0x60000001821810600f1810080,0x3fffff00000000010e400000,0x63fffff18218106010e410080,0x6000000182181060000010080,0x1000040000000000,0,0x1000040000000000,0x41001041041041⟩,⟨66571993088,0x7c00000000000007e00000000,0x383c70e1ce0e387902220908,0x7c00000000000000600000000,0x7f83c70e1ce0e380702220908,0x383c70e1ce0e380102220908,0x41040000041040,0,0x41040000041040,0x1000001041000001⟩,⟨2181562496,0x7f0000003f8003c0000f,0x89050020421240080244200c,0x7f0000003f8001800003,0x89057f2042127f8801842003,0x890500204212400800042000,0x1001041000000000,0,0x1001041000000000,0x40000041041041⟩,⟨8726249984,0xfc000000001f0,0x522122490a92014a0a10841c0,0xfc00000000030,0x522122490a92fd4a0a1084030,0x522122490a92014a0a1084000,0x1041000001001001,0,0x1041000001001001,0x41040040040⟩,⟨17452499968,0x7c03f80000000007e3c000000,0x4800a04104081060c108422,0x7c03f80000000007830000000,0x7c4bf8a041040817830108422,0x4800a041040810000108422,0x40040040040000,0,0x40040040040000,0x1001001001001041⟩,⟨34904999936,0x3fc000fe0ff00001c03c0e00,0x2040010008204100200800,0x3fc000fe0ff00000c01c0600,0x3fe040ff0ff82040c01c0600,0x2040010008204000000000,0x1041040001041041,0,0x1041040001041041,0x1040000000⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hI663:I663=j4 u_102 18028169856 L663 (B 3839):=by rfl
abbrev f663 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_102 18028169856 49600267520 u_1 u_52 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r663:List h7:=r5 u_1 u_52 0x279e79e28a49248a2 11 [] u_102 I663
lemma c663:d0 u_102 18028169856 49600267520 u_1 u_52 0x279e79e28a49248a2 11 L663=true:=by decide +kernel
abbrev o663k:List (Bool×h7):=(r663).flatMap (fun s=>p0 u_102 u_1 u_52 10 (true,s))
set_option maxHeartbeats 0 in
lemma o663s_0:((o663k).take 32).all (f663 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o663s_1:(((o663k).drop 32).take 26).all (f663 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o663s_2:(((o663k).drop 58).take 19).all (f663 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o663s_3:(((o663k).drop 77).take 21).all (f663 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o663s_4:(((o663k).drop 98).take 15).all (f663 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o663s_5:(((o663k).drop 113).take 17).all (f663 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o663s_d6:((o663k).drop 130).all (f663 10)=true:=by decide +kernel
lemma o663s:(o663k).all (f663 10)=true:=I9 o663s_0 (n7 o663s_1 (n7 o663s_2 (n7 o663s_3 (n7 o663s_4 (n7 o663s_5 o663s_d6)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o663:(r663).all (fun s=>!j8 u_102 18028169856 49600267520 u_1 u_52 11 true s.ls s.pz s.ws)=true:=P9 u_102 18028169856 49600267520 u_1 u_52 8 r663 (by decide +kernel) o663s
lemma s663:SF u_102 3839 11:=pSL hI663 c663 (I s648 (I s649 (I s650 (I s651 (I s652 (I s657 (I s658 (I s659 (I s660 (I s661 (I s662 a3))))))))))) o663
set_option maxHeartbeats 0 in
lemma q664:RF u_17 3839 12 [u_14]:=pR u_42 u_43 u_44 0x20 0x20 [(u_102,12)] (I s663 a3)
lemma s665:SF u_17 3839 12:=sSp u_14 3775 s618 q664
set_option maxHeartbeats 0 in
lemma q666:RF u_0 3839 13 [u_2]:=pR u_8 u_11 u_3 0x20 0x20 [(u_17,13)] (I s665 a3)
lemma s667:SF u_0 3839 13:=sSp u_2 3835 s516 q666
lemma s668:SF 31146116928 3583 8:=tZ (Y 0x68638850980a18d2506522933504d57d655079c856) s253
lemma s669:SF u_128 3583 8:=tZ (Y 0x78748960a8536d6899) s230
lemma s670:SF u_89 3583 6:=tZ (Y 0x60620718748924a64a5131d34d555679680a85c716) s227
lemma s671:SF 27262977600 3583 6:=tZ (Y 0x24748760a6c77938568995871d3) s227
set_option maxHeartbeats 0 in
lemma s672:SF 11796480 1535 7:=pS 9699328 2097152 7 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s673:SF 48330178560 1535 7:=pS 1083441152 47246737408 65535 0x20 0x1f [(11796480,8)] (I s672 a3)
set_option maxHeartbeats 0 in
lemma s674:SF u_124 1535 7:=pS 1083443712 47246737728 u_21 0x20 0x1f [(48330178560,8)] (I s673 a3)
set_option maxHeartbeats 0 in
lemma q675:RF u_124 3583 7 [u_13]:=pR 1083443712 47246737728 u_21 0x20 0x20 [(u_89,7)] (I s670 a3)
lemma s676:SF u_124 3583 7:=sSp u_13 1535 s674 q675
set_option maxHeartbeats 0 in
lemma s677:SF u_111 3567 8:=pS 1620314624 47464841536 u_9 0 0 [] a3
set_option maxHeartbeats 0 in
lemma q678:RF u_111 3583 8 [u_5]:=pR 1620314624 47464841536 u_9 0x20 0x20 [(u_124,8)] (I s676 a3)
lemma s679:SF u_111 3583 8:=sSp u_5 3567 s677 q678
set_option maxHeartbeats 0 in
lemma s680:SF u_47 3583 8:=pS u_108 47452259584 u_9 0 0 [] a3
lemma s681:SF 402654720 3583 3:=tZ (Y 0x48960a2966d6) s190
lemma s682:SF 2359872 3583 3:=tZ (Y 0x606489709595195255) s190
lemma s683:SF u_33 3583 3:=tZ (Y 0x608489209714595255515) s190
lemma s684:SF 9663676992 3583 3:=tZ (Y 0x60648918925679685c716) s190
lemma s685:SF 25769805312 3583 3:=tZ (Y 0x48960a29685689c) s190
abbrev L686:List (ℕ×ℕ):=[(31146116928,9),(u_128,9),(u_89,7),(27262977600,7),(u_111,9),(u_47,9),(402654720,4),(2359872,4),(u_33,4),(9663676992,4),(25769805312,4)]
def I686:List J:=[⟨3904,0x1ffe00000003ff,0x61870c1c30600010804045c7,0x1ffe0000000238,0x61870c1c307ffe1080404638,0x61870c1c3060001080404400,0,0,0,0x1041041041041041⟩,⟨15990784,0x3ffffe00000003ffc00,0x861810000000c22000999808,0x3ffffe0000000266400,0x861813ffffe0c22000a66408,0x861810000000c22000800008,0x1040001000040000,0,0x1040001000040000,0x1040041001041⟩,⟨1023410176,0x7ffc00000000007fc00000,0x7180000e0c1870c013f022010,0x7ffc000000000040c00000,0x7187ffce0c1870c0140c22010,0x7180000e0c1870c0100022010,0x1041040000001001,0,0x1041040000001001,0x1041040040⟩,⟨65498251264,0x7ff800000000001ff80000000,0x60e3030e1831ce40240220,0x7ff8000000000003180000000,0x7ffe0e3030e183031c0240220,0x60e3030e18300040240220,0x1041000000000,0,0x1041000000000,0x1040000041041041⟩,⟨1090781248,0x1f8000000fe0000f80003c00,0x1200104245001040189002441,0x1f8000000fe0000e00001800,0x13f8104245fe1040e09001841,0x1200104245001040009000041,0x1001001040000000,0,0x1001001040000000,0x40040001041041⟩,⟨4363124992,0x3f00000000007c000,0x248a2294802aa184212064082,0x3f000000000018000,0x248a2294bf2aa184212018082,0x248a2294802aa184212000082,0x1040041000040040,0,0x1040041000040040,0x1000041001001⟩,⟨17452499968,0x7e000fc00000001f007c00000,0x51400102040823000d11104,0x7e000fc00000001c007000000,0x7e514fc10204083c007111104,0x51400102040820000111104,0x41040001001000,0,0x41040001001000,0x1000001040040041⟩,⟨34904999936,0x7f03fc001fc000783803c0,0x80020800210840200200,0x7f03fc001fc000381801c0,0x7f83fe081fe108381801c0,0x80020800210800000000,0x1041041000041041,0,0x1041041000041041,0x41000000⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hI686:I686=j4 u_10 u_24 L686 (B 3583):=by rfl
abbrev f686 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_10 u_24 u_37 u_1 u_52 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r686:List h7:=r5 u_1 u_52 0x279e79e78a29248a2 11 [] u_10 I686
lemma c686:d0 u_10 u_24 u_37 u_1 u_52 0x279e79e78a29248a2 11 L686=true:=by decide +kernel
abbrev o686k:List (Bool×h7):=(r686).flatMap (fun s=>p0 u_10 u_1 u_52 10 (true,s))
set_option maxHeartbeats 0 in
lemma o686s_0:((o686k).take 40).all (f686 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o686s_1:(((o686k).drop 40).take 15).all (f686 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o686s_2:(((o686k).drop 55).take 17).all (f686 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o686s_3:(((o686k).drop 72).take 8).all (f686 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o686s_4:(((o686k).drop 80).take 24).all (f686 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o686s_5:(((o686k).drop 104).take 18).all (f686 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o686s_6:(((o686k).drop 122).take 14).all (f686 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o686s_d7:((o686k).drop 136).all (f686 10)=true:=by decide +kernel
lemma o686s:(o686k).all (f686 10)=true:=I9 o686s_0 (n7 o686s_1 (n7 o686s_2 (n7 o686s_3 (n7 o686s_4 (n7 o686s_5 (n7 o686s_6 o686s_d7))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o686:(r686).all (fun s=>!j8 u_10 u_24 u_37 u_1 u_52 11 true s.ls s.pz s.ws)=true:=P9 u_10 u_24 u_37 u_1 u_52 8 r686 (by decide +kernel) o686s
lemma s686:SF u_10 3583 11:=pSL hI686 c686 (I s668 (I s669 (I s670 (I s671 (I s679 (I s680 (I s681 (I s682 (I s683 (I s684 (I s685 a3))))))))))) o686
set_option maxHeartbeats 0 in
lemma s687:SF u_17 3455 12:=pS u_42 u_43 u_44 0x20 0x1f [(u_19,13)] (I s642 a3)
set_option maxHeartbeats 0 in
lemma q688:RF u_17 3583 12 [u_7]:=pR u_42 u_43 u_44 0x20 0x20 [(u_10,12)] (I s686 a3)
lemma s689:SF u_17 3583 12:=sSp u_7 3455 s687 q688
set_option maxHeartbeats 0 in
lemma q690:RF u_0 3583 13 [u_2]:=pR u_8 u_11 u_3 0x20 0x20 [(u_17,13)] (I s689 a3)
lemma s691:SF u_0 3583 13:=sSp u_2 3579 (sM 3579 s518) q690
lemma s692:SF u_55 3071 6:=tZ (Y 0x5d271489275861a49479a8da6a0) s189
lemma s693:SF u_38 3071 3:=tZ (Y 0x586609252715546192) s209
set_option maxHeartbeats 0 in
lemma s694:SF u_59 3071 8:=pS u_68 38742786048 u_12 0x820 0x921 [(u_55,7),(u_38,4)] (I s692 (I s693 a3))
lemma s695:SF 53448478720 3067 8:=tZ (Y 0x6cc55085171231089779d) s129
lemma s696:SF 56908316672 2815 8:=tZ (Y 0x7948158968d75d4516) s192
lemma s697:SF 889192448 2799 8:=tZ (Y 0x614695716757594) s192
lemma s698:SF 57797509120 2767 9:=tZ (Y 0x60768870a74b7938148968d72072872c75135935d3) s266
set_option maxHeartbeats 0 in
lemma q699:RF 57797509120 2799 9 [u_4]:=pR 19058917376 38738591744 65535 0x20 0x20 [(889192448,9)] (I s697 a3)
lemma s700:SF 57797509120 2799 9:=sSp u_4 2767 s698 q699
set_option maxHeartbeats 0 in
lemma q701:RF 57797509120 2815 9 [u_5]:=pR 19058917376 38738591744 65535 0x20 0x20 [(56908316672,9)] (I s696 a3)
lemma s702:SF 57797509120 2815 9:=sSp u_5 2799 s700 q701
set_option maxHeartbeats 0 in
lemma s703:SF u_59 2815 9:=pS u_68 38742786048 u_12 0x20 0x1f [(57797509120,10)] (I s702 a3)
set_option maxHeartbeats 0 in
lemma s704:SF 57811619840 2811 9:=pS u_68 38743003136 u_9 0x20 0x1f [(u_59,10)] (I (sM 2811 s703) a3)
set_option maxHeartbeats 0 in
lemma q705:RF 57811619840 3067 9 [u_16]:=pR u_68 38743003136 u_9 0x20 0x20 [(53448478720,9)] (I s695 a3)
lemma s706:SF 57811619840 3067 9:=sSp u_16 2811 s704 q705
set_option maxHeartbeats 0 in
lemma q707:RF 57811619840 3071 9 [u_2]:=pR u_68 38743003136 u_9 0x20 0x20 [(u_59,9)] (I s694 a3)
lemma s708:SF 57811619840 3071 9:=sSp u_2 3067 s706 q707
lemma s709:SF u_86 3071 9:=tZ (Y 0x30634940a44b84654a6cb8922937178d82d919f) s211
lemma s710:SF u_82 3071 9:=tZ (Y 0x38650760a64b28c88d4065866911d27d33524c671718c78b3114978d1460) s324
lemma s711:SF u_28 3071 9:=tZ (Y 0x34838940a44b24884854a6cb2938947172d98da21f) s216
lemma s712:SF u_40 3071 6:=tZ (Y 0x71289449769881851761d75e8de) s188
lemma s713:SF u_54 3071 3:=tZ (Y 0x512712698) s190
lemma s714:SF u_41 3071 3:=tZ (Y 0x5d27128988d2498) s190
lemma s715:SF u_53 3071 3:=tZ (Y 0x512712818892) s190
lemma s716:SF u_117 3071 3:=tZ (Y 0x70d5903527d8892) s190
lemma s717:SF 18543280128 3071 4:=tZ (Y 0x48858960b24871479554889720b) s222
set_option maxHeartbeats 0 in
lemma s718:SF u_22 3071 11:=pS u_18 u_72 u_1 u_99 0x269e79e79e4921861862 [(u_59,9),(57811619840,10),(u_86,10),(u_82,10),(u_28,10),(u_40,7),(u_55,7),(u_54,4),(u_38,4),(u_41,4),(u_53,4),(u_117,4),(18543280128,5)] (I s694 (I s708 (I s709 (I s710 (I s711 (I s712 (I s692 (I s713 (I s693 (I s714 (I s715 (I s716 (I s717 a3)))))))))))))
set_option maxHeartbeats 0 in
lemma s719:SF u_19 2559 12:=pS u_57 u_58 u_51 0x20 0x1f [(u_50,13)] (I (sW 2559 s157) a3)
set_option maxHeartbeats 0 in
lemma s720:SF u_15 2559 12:=pS u_18 u_35 u_36 0x20 0x1f [(u_19,13)] (I s719 a3)
set_option maxHeartbeats 0 in
lemma q721:RF u_15 3071 12 [u_6]:=pR u_18 u_35 u_36 0x20 0x20 [(u_22,12)] (I s718 a3)
lemma s722:SF u_15 3071 12:=sSp u_6 2559 s720 q721
set_option maxHeartbeats 0 in
lemma q723:RF u_0 3071 13 [4032]:=pR u_8 u_11 u_3 0x20 0x20 [(u_15,13)] (I s722 a3)
lemma s724:SF u_0 3071 13:=sSp 4032 3069 (sM 3069 s429) q723
lemma s725:SF u_105 2047 8:=tZ (Y 0x80668a50b79218b6164978d675c5dc89c) s191
lemma s726:SF u_104 2047 6:=tZ (Y 0x68680a50b75218b8d628b2dc71e) s188
set_option maxHeartbeats 0 in
lemma s727:SF 64440241920 2047 7:=pS 17189308928 47250932992 u_12 0 0 [] a3
lemma s728:SF 35433482304 2047 3:=tZ (Y 0x60648b18b2d67968dc716) s190
set_option maxHeartbeats 0 in
lemma s729:SF 65514245952 2047 9:=pS 18263312896 47250933056 u_74 u_48 0x25862 [(u_104,7),(64440241920,8),(35433482304,4)] (I s726 (I s727 (I s728 a3)))
set_option maxHeartbeats 0 in
lemma s730:SF 1022365440 2047 7:=pS 814746112 207619328 u_21 0 0 [] a3
lemma s731:SF 52344916992 2047 4:=tZ (Y 0x28870950b74b8958d72c95c9255) s222
lemma s732:SF 52357496832 2047 4:=tZ (Y 0x58870974b8948d55172c95c9) s222
set_option maxHeartbeats 0 in
lemma s733:SF u_47 2047 9:=pS u_108 47452259584 u_9 u_39 0x924861 [(1022365440,8),(64440241920,8),(52344916992,5),(52357496832,5)] (I s730 (I s727 (I s731 (I s732 a3))))
lemma s734:SF u_132 2047 6:=tZ (Y 0x80668a50b18b2962d78d861675c5dc89e79c) s188
lemma s735:SF 971247168 2047 7:=tZ (Y 0x206512698) s730
set_option maxHeartbeats 0 in
lemma s736:SF u_111 2047 8:=pS 1620314624 47464841536 u_9 0x20 0x24 [(35433482304,4)] (I s728 a3)
lemma s737:SF 51539610624 2047 3:=tZ (Y 0x60a48b28b2d68968dc716) s190
lemma s738:SF u_41 2047 3:=tZ (Y 0x5d26168968dc716) s190
lemma s739:SF u_131 2047 3:=tZ (Y 0x7527968dc716) s190
lemma s740:SF 35442133056 2047 4:=tZ (Y 0x20648950b2c97898d5) s222
lemma s741:SF 749734656 2047 5:=tZ (Y 0x60878948b20b7548d524b81b55b) s225
abbrev L742:List (ℕ×ℕ):=[(u_105,9),(65514245952,10),(u_47,10),(u_132,7),(971247168,8),(u_111,9),(51539610624,4),(u_41,4),(u_131,4),(35433482304,4),(35442133056,5),(749734656,6)]
abbrev I742:List J:=j4 u_10 u_24 L742 (B 2047)
lemma hI742:I742=j4 u_10 u_24 L742 (B 2047):=rfl
abbrev f742 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_10 u_24 u_37 u_1 u_67 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r742:List h7:=r5 u_1 u_67 0x9669e79e78a3921862 11 [] u_10 I742
lemma c742:d0 u_10 u_24 u_37 u_1 u_67 0x9669e79e78a3921862 11 L742=true:=by decide +kernel
abbrev o742k:List (Bool×h7):=(r742).flatMap (fun s=>p0 u_10 u_1 u_67 10 (true,s))
set_option maxHeartbeats 0 in
lemma o742s_0:((o742k).take 38).all (f742 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o742s_1:(((o742k).drop 38).take 39).all (f742 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o742s_2:(((o742k).drop 77).take 12).all (f742 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o742s_d3:((o742k).drop 89).all (f742 10)=true:=by decide +kernel
lemma o742s:(o742k).all (f742 10)=true:=I9 o742s_0 (n7 o742s_1 (n7 o742s_2 o742s_d3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o742:(r742).all (fun s=>!j8 u_10 u_24 u_37 u_1 u_67 11 true s.ls s.pz s.ws)=true:=P9 u_10 u_24 u_37 u_1 u_67 8 r742 (by decide +kernel) o742s
lemma s742:SF u_10 2047 11:=pSL hI742 c742 (I s725 (I s729 (I s733 (I s734 (I s735 (I s736 (I s737 (I s738 (I s739 (I s728 (I s740 (I s741 a3)))))))))))) o742
lemma s743:SF 67662249984 1919 12:=tZ (Y 0x7126d37546956166574964d751555789e85f8e081f) (sW 3455 s71)
set_option maxHeartbeats 0 in
lemma s744:SF u_19 1919 12:=pS u_57 u_58 u_51 0x20 0x1f [(67662249984,13)] (I s743 a3)
set_option maxHeartbeats 0 in
lemma s745:SF u_17 1919 12:=pS u_42 u_43 u_44 0x20 0x1f [(u_19,13)] (I s744 a3)
set_option maxHeartbeats 0 in
lemma q746:RF u_17 2047 12 [u_7]:=pR u_42 u_43 u_44 0x20 0x20 [(u_10,12)] (I s742 a3)
lemma s747:SF u_17 2047 12:=sSp u_7 1919 s745 q746
set_option maxHeartbeats 0 in
lemma q748:RF u_0 2047 13 [u_2]:=pR u_8 u_11 u_3 0x20 0x20 [(u_17,13)] (I s747 a3)
lemma s749:SF u_0 2047 13:=sSp u_2 2043 (sM 2043 s518) q748
lemma s750:SF u_93 4095 7:=tZ (Y 0x24755385f) s486
lemma s751:SF 29444015808 4095 7:=tZ (Y 0x2862c76126556d67175925d555289e8df) s486
lemma s752:SF u_61 4087 8:=tZ (Y 0x7c67878898ca24b54c60d6506d13523134134567174d22a1) (sW 4091 s446)
set_option maxHeartbeats 0 in
lemma q753:RF u_61 4095 8 [u_29]:=pR 18555863680 10895230016 u_9 0x20 0x20 [(29444015808,8)] (I s751 a3)
lemma s754:SF u_61 4095 8:=sSp u_29 4087 s752 q753
set_option maxHeartbeats 0 in
lemma s755:SF 55629843648 4079 8:=pS 19101124736 36528718912 u_9 0x20 0x1f [(u_95,9)] (I s519 a3)
set_option maxHeartbeats 0 in
lemma q756:RF 55629843648 4095 8 [u_5]:=pR 19101124736 36528718912 u_9 0x20 0x20 [(u_93,8)] (I s750 a3)
lemma s757:SF 55629843648 4095 8:=sSp u_5 4079 s755 q756
lemma s758:SF 44711283264 4095 5:=tZ (Y 0x2866156d675759589e) s484
lemma s759:SF u_97 4095 5:=tZ (Y 0x8c688924a78b5d25952a1) s485
lemma s760:SF u_94 4095 5:=tZ (Y 0x4c660a64b5d25867468ca88b7862c629f7c6) s485
lemma s761:SF 187433664 4095 5:=tZ (Y 0x2862c78928d38554964d75985d955b61b65b) s484
set_option maxHeartbeats 0 in
lemma s762:SF 46903593664 4095 8:=pS 1652820608 45250773056 u_26 u_39 0x8a28a2 [(44711283264,6),(u_97,6),(u_94,6),(187433664,6)] (I s758 (I s759 (I s760 (I s761 a3))))
lemma s763:SF u_92 4095 5:=tZ (Y 0x5865c718954a1cb8928d348a8494cb2982d925c61c65c) s484
lemma s764:SF 28353496704 4095 5:=tZ (Y 0x1c67868898ca24b6526d67177c62a1) s485
lemma s765:SF 20406076608 4095 5:=tZ (Y 0x8c688718984a1cb5d25934955532de29f79f25f) s484
lemma s766:SF u_120 4095 5:=tZ (Y 0x8c68871ca78b5d259329f) s485
lemma s767:SF 53700201600 4095 5:=tZ (Y 0x24755385f) s484
set_option maxHeartbeats 0 in
lemma s768:SF u_119 4095 5:=pS 19067568128 34380709888 262143 0 0 [] a3
lemma s769:SF 11995710144 4095 5:=tZ (Y 0x2862c76156566d75955d589e8df) s484
lemma s770:SF 20724842496 4095 5:=tZ (Y 0x4c660a64b2d22861967178d689279759f) s485
lemma s771:SF u_115 4095 5:=tZ (Y 0x2862c76126567175925d289e8df) s485
lemma s772:SF 61069069824 4095 5:=tZ (Y 0x2468868ca78b6d27167575925d284b28b2c6) s485
set_option maxHeartbeats 0 in
lemma s773:SF u_27 4095 10:=pS u_75 u_85 u_49 0x20820820820820820820820820820 0x249249249249249249218618a28a2 [(u_93,8),(u_64,8),(29444015808,8),(u_130,8),(u_61,9),(55629843648,9),(46903593664,9),(u_92,6),(28353496704,6),(20406076608,6),(u_120,6),(53700201600,6),(u_119,6),(u_118,6),(u_94,6),(11995710144,6),(20724842496,6),(u_115,6),(61069069824,6)] (I s750 (I s486 (I s751 (I s490 (I s754 (I s757 (I s762 (I s763 (I s764 (I s765 (I s766 (I s767 (I s768 (I s484 (I s760 (I s769 (I s770 (I s771 (I s772 a3)))))))))))))))))))
lemma s774:SF u_40 4095 5:=tZ (Y 0x50660a68b7928868d671718a28b2d75a0) s485
lemma s775:SF 27262977600 4095 5:=tZ (Y 0x8468898ca18b6156d671725e28b2de) s484
lemma s776:SF 26850100800 4095 5:=tZ (Y 0x8c688984a18b5d25952de) s484
lemma s777:SF u_89 4095 5:=tZ (Y 0x8c684888918a20b2d22542954965175de560) s484
set_option maxHeartbeats 0 in
lemma s778:SF u_125 4095 8:=pS 18523357696 13109298496 u_109 u_39 0x8a28a2 [(u_40,6),(27262977600,6),(26850100800,6),(u_89,6)] (I s774 (I s775 (I s776 (I s777 a3))))
lemma s779:SF u_55 4095 5:=tZ (Y 0x50668a70b7528868d679758a5cb80b28b2c6) s485
set_option maxHeartbeats 0 in
lemma s780:SF u_47 4095 8:=pS u_108 47452259584 u_9 u_48 0x228a2 [(u_55,6),(61069069824,6),(u_118,6)] (I s779 (I s772 (I s484 a3)))
lemma s781:SF 55848209664 4095 5:=tZ (Y 0x54820958a5cb254860) s484
lemma s782:SF u_132 4095 5:=tZ (Y 0x28661271675759289e) s485
lemma s783:SF 57797512512 3839 6:=tZ (Y 0x8463c820954a24b28c60b69171274c8178cb5d22cc312886486) s487
set_option maxHeartbeats 0 in
lemma q784:RF 57797512512 4095 6 [u_16]:=pR 19058919424 38738593088 u_12 0x20 0x20 [(u_132,6)] (I s782 a3)
lemma s785:SF 57797512512 4095 6:=sSp u_16 3839 s783 q784
abbrev L786:List (ℕ×ℕ):=[(u_64,8),(u_130,8),(u_125,9),(u_47,9),(u_89,6),(u_97,6),(u_104,6),(55848209664,6),(44711283264,6),(u_55,6),(u_119,6),(u_40,6),(57797512512,7)]
abbrev I786:List J:=j4 u_10 u_24 L786 (B 4095)
lemma hI786:I786=j4 u_10 u_24 L786 (B 4095):=rfl
abbrev f786 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_10 u_24 u_37 u_1 u_99 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r786:List h7:=r5 u_1 u_99 0x239249249249248618a2 10 [] u_10 I786
lemma c786:d0 u_10 u_24 u_37 u_1 u_99 0x239249249249248618a2 10 L786=true:=by decide +kernel
abbrev o786k:List (Bool×h7):=(r786).flatMap (fun s=>p0 u_10 u_1 u_99 9 (true,s))
set_option maxHeartbeats 0 in
lemma o786s_0:((o786k).take 205).all (f786 9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o786s_1:(((o786k).drop 205).take 155).all (f786 9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o786s_2:(((o786k).drop 360).take 206).all (f786 9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o786s_d3:((o786k).drop 566).all (f786 9)=true:=by decide +kernel
lemma o786s:(o786k).all (f786 9)=true:=I9 o786s_0 (n7 o786s_1 (n7 o786s_2 o786s_d3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o786:(r786).all (fun s=>!j8 u_10 u_24 u_37 u_1 u_99 10 true s.ls s.pz s.ws)=true:=P9 u_10 u_24 u_37 u_1 u_99 7 r786 (by decide +kernel) o786s
lemma s786:SF u_10 4095 10:=pSL hI786 c786 (I s486 (I s490 (I s778 (I s780 (I s777 (I s759 (I s485 (I s781 (I s758 (I s779 (I s768 (I s774 (I s785 a3))))))))))))) o786
lemma s787:SF 38177484800 4095 7:=tZ (Y 0x30634944a4cb84654a79218b60a6564978ca2d65dd89d29f7567d6) s486
lemma s788:SF 25087967232 4095 7:=tZ (Y 0x4c650960a64b2d22866951967178d689285579759f5607e0) s486
lemma s789:SF 20724920320 4095 7:=tZ (Y 0x30634940a4cb84654a89228b60b6578cb2d75dc19f71f) s486
lemma s790:SF u_28 4095 8:=tZ (Y 0x34838940a44b50880920a68b59388a4d52957175d98cb65b2db55f8497c9) s780
lemma s791:SF u_106 3839 8:=tZ (Y 0x3864474894ca18c78d50f5d06071c97ca34f65028989041a69b75c24f84f3e08db) s482
set_option maxHeartbeats 0 in
lemma q792:RF u_106 4095 8 [u_16]:=pR 1653874688 40886751232 u_9 0x20 0x20 [(38177484800,8)] (I s787 a3)
lemma s793:SF u_106 4095 8:=sSp u_16 3839 s791 q792
lemma s794:SF u_82 4095 8:=tZ (Y 0x30634738940a4c648754958a2547d879985a69b89c6e0) s754
lemma s795:SF u_70 4095 5:=tZ (Y 0x30934a40b5895ca54b8928d348b8494ca2982d925c61c) s484
lemma s796:SF u_60 4095 5:=tZ (Y 0x30634a44b2862c68928d34d67975985d949d61965d) s485
lemma s797:SF 7518056448 4095 5:=tZ (Y 0x30934a38b8c988a84b2d22932544954d65175de59f5607a0) s484
lemma s798:SF u_129 4095 5:=tZ (Y 0x30934a44b8c988a84b2d22934954d62575de59f795) s484
lemma s799:SF 20719939584 4095 5:=tZ (Y 0x30634a40b2862c66126567175925d289e8df) s485
lemma s800:SF 38168309760 4095 5:=tZ (Y 0x30934a44b5895ca54b60b64974a28b2c989e8df7a17e1) s484
lemma s801:SF u_83 4095 5:=tZ (Y 0x34938a40b5c958a54b8d38944cb84a5092d929a25c65a69c) s484
lemma s802:SF 7635468288 4095 5:=tZ (Y 0x4894ca50b2c96156566978d58968575de59f560) s484
abbrev L803:List (ℕ×ℕ):=[(38177484800,8),(25087967232,8),(20724920320,8),(u_28,9),(u_106,9),(u_82,9),(u_70,6),(u_40,6),(u_60,6),(7518056448,6),(u_129,6),(20719939584,6),(38168309760,6),(u_83,6),(u_55,6),(7635468288,6),(u_119,6)]
abbrev I803:List J:=j4 u_22 u_18 L803 (B 4095)
lemma hI803:I803=j4 u_22 u_18 L803 (B 4095):=rfl
abbrev f803 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_22 u_18 u_72 u_1 u_136 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r803:List h7:=r5 u_1 u_136 0x249249249249249248618628a2 10 [] u_22 I803
lemma c803:d0 u_22 u_18 u_72 u_1 u_136 0x249249249249249248618628a2 10 L803=true:=by decide +kernel
abbrev o803k:List (Bool×h7):=(r803).flatMap (fun s=>p0 u_22 u_1 u_136 9 (true,s))
set_option maxHeartbeats 0 in
lemma o803s_0:((o803k).take 214).all (f803 9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o803s_1:(((o803k).drop 214).take 212).all (f803 9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o803s_2:(((o803k).drop 426).take 199).all (f803 9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o803s_d3:((o803k).drop 625).all (f803 9)=true:=by decide +kernel
lemma o803s:(o803k).all (f803 9)=true:=I9 o803s_0 (n7 o803s_1 (n7 o803s_2 o803s_d3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o803:(r803).all (fun s=>!j8 u_22 u_18 u_72 u_1 u_136 10 true s.ls s.pz s.ws)=true:=P9 u_22 u_18 u_72 u_1 u_136 7 r803 (by decide +kernel) o803s
lemma s803:SF u_22 4095 10:=pSL hI803 c803 (I s787 (I s788 (I s789 (I s790 (I s793 (I s794 (I s795 (I s774 (I s796 (I s797 (I s798 (I s799 (I s800 (I s801 (I s779 (I s802 (I s768 a3))))))))))))))))) o803
lemma s804:SF u_116 4095 8:=tZ (Y 0x1c648654850958a4c665879885a81b89c7d8) s778
lemma s805:SF 25087968704 4095 8:=tZ (Y 0x4c648754820958a2547d879985a69b89c6e0) s754
lemma s806:SF u_73 4095 5:=tZ (Y 0x5c75881c954a20b8d38944ca84b5092d929a25c69c) s484
lemma s807:SF 7518028224 4095 5:=tZ (Y 0x8c68878481891ca20b2d22932544954d65175de59f5607a0) s484
lemma s808:SF u_63 4095 5:=tZ (Y 0x4c950a64b84988a6958d671724b2952d755f5a07d7) s484
set_option maxHeartbeats 0 in
lemma s809:SF u_78 4095 10:=pS 18556912256 15257306432 u_30 u_103 0x249249249249248618618a2 [(29444015808,8),(25087967232,8),(u_125,9),(u_61,9),(u_116,9),(25087968704,9),(187433664,6),(u_73,6),(7518028224,6),(u_89,6),(26850100800,6),(11995710144,6),(u_63,6),(20724842496,6),(7635468288,6)] (I s751 (I s788 (I s778 (I s754 (I s804 (I s805 (I s761 (I s806 (I s807 (I s777 (I s776 (I s769 (I s808 (I s770 (I s802 a3)))))))))))))))
set_option maxHeartbeats 0 in
lemma s810:SF u_45 4095 2:=pS 8396800 655360 15 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s811:SF 9054336 4093 3:=pS 8398976 655360 255 0 0 [] a3
set_option maxHeartbeats 0 in
lemma q812:RF 9054336 4095 3 [4032]:=pR 8398976 655360 255 0x20 0x20 [(u_45,3)] (I s810 a3)
lemma s813:SF 9054336 4095 3:=sSp 4032 4093 s811 q812
lemma s814:SF 13315200 3071 4:=tZ (Y 0x2c71c944a74924d34f3d06ca293416717597) s470
set_option maxHeartbeats 0 in
lemma q815:RF 13315200 4095 4 [u_20]:=pR 8398976 4916224 u_25 0x20 0x20 [(9054336,4)] (I s813 a3)
lemma s816:SF 13315200 4095 4:=sSp u_20 3071 s814 q815
lemma s817:SF 939757056 4095 4:=tZ (Y 0x2473474ca1cb3cb40b58b2916d170b7575cb) s816
set_option maxHeartbeats 0 in
lemma s818:SF u_98 4095 8:=pS 847260288 141263872 u_26 0x820 0x8e3 [(13315200,5),(939757056,5)] (I s816 (I s817 a3))
lemma s819:SF 57996438912 4095 8:=tZ (Y 0x1c68868082c984a78970d68e6d06113525933955534974114537c92898c9246) s778
lemma s820:SF 53700406400 4063 8:=tZ (Y 0x64768a70b1ce3904117d32948168972d14545d48d6) s253
set_option maxHeartbeats 0 in
lemma s821:SF 54525952000 4047 8:=pS 18018729984 36507222016 255 0 0 [] a3
set_option maxHeartbeats 0 in
lemma s822:SF 52357496832 4039 8:=pS 17993564160 34363932672 255 0 0 [] a3
lemma s823:SF 37086560256 3911 8:=tZ (Y 0x7d36578974db5dc71d85b75b8db) s351
lemma s824:SF 19634061312 2887 8:=tZ (Y 0x4c864a70b2887d48972c85c8214) s257
set_option maxHeartbeats 0 in
lemma s825:SF u_91 839 9:=pS 18027118592 u_127 u_25 0 0 [] a3
set_option maxHeartbeats 0 in
lemma q826:RF u_91 2887 9 [u_13]:=pR 18027118592 u_127 u_25 0x20 0x20 [(19634061312,9)] (I s824 a3)
lemma s827:SF u_91 2887 9:=sSp u_13 839 s825 q826
set_option maxHeartbeats 0 in
lemma q828:RF u_91 3911 9 [u_20]:=pR 18027118592 u_127 u_25 0x20 0x20 [(37086560256,9)] (I s823 a3)
lemma s829:SF u_91 3911 9:=sSp u_20 2887 s827 q828
set_option maxHeartbeats 0 in
lemma q830:RF u_91 4039 9 [u_7]:=pR 18027118592 u_127 u_25 0x20 0x20 [(52357496832,9)] (I s822 a3)
lemma s831:SF u_91 4039 9:=sSp u_7 3911 s829 q830
set_option maxHeartbeats 0 in
lemma q832:RF u_91 4047 9 [u_29]:=pR 18027118592 u_127 u_25 0x20 0x20 [(54525952000,9)] (I s821 a3)
lemma s833:SF u_91 4047 9:=sSp u_29 4039 s831 q832
set_option maxHeartbeats 0 in
lemma s834:SF 54539264000 4047 9:=pS 18027126784 36512137216 u_21 0x20 0x1f [(u_91,10)] (I s833 a3)
set_option maxHeartbeats 0 in
lemma s835:SF 54539267200 4047 9:=pS 18027128960 36512138240 u_74 0x20 0x1f [(54539264000,10)] (I s834 a3)
set_option maxHeartbeats 0 in
lemma q836:RF 54539267200 4063 9 [u_5]:=pR 18027128960 36512138240 u_74 0x20 0x20 [(53700406400,9)] (I s820 a3)
lemma s837:SF 54539267200 4063 9:=sSp u_5 4047 s835 q836
set_option maxHeartbeats 0 in
lemma s838:SF 63265549952 4063 9:=pS 18027129472 45238420480 u_1 0x20 0x1f [(54539267200,10)] (I s837 a3)
set_option maxHeartbeats 0 in
lemma q839:RF 63265549952 4095 9 [u_4]:=pR 18027129472 45238420480 u_1 0x20 0x20 [(u_98,9)] (I s818 a3)
lemma s840:SF 63265549952 4095 9:=sSp u_4 4063 s838 q839
lemma s841:SF 56720834560 4091 6:=tZ (Y 0x38640950b58c3c668630971224b75518b2d755781e85e89e) s487
lemma s842:SF 61069299200 4091 6:=tZ (Y 0x28640c6d271575755289e) s487
lemma s843:SF 886263040 4091 6:=tZ (Y 0x54820958a5cb3ce2546da) s469
lemma s844:SF 749914880 4091 6:=tZ (Y 0x28840e7146d551675759a) s469
set_option maxHeartbeats 0 in
lemma s845:SF 65447120640 4091 9:=pS u_108 47452505344 u_107 0x20820820 0x238a28a2 [(56720834560,7),(61069299200,7),(886263040,7),(749914880,7),(u_118,6)] (I s841 (I s842 (I s843 (I s844 (I (sM 4091 s484) a3)))))
set_option maxHeartbeats 0 in
lemma q846:RF 65447120640 4095 9 [u_2]:=pR u_108 47452505344 u_107 0x20 0x20 [(u_47,9)] (I s780 a3)
lemma s847:SF 65447120640 4095 9:=sSp u_2 4091 s845 q846
lemma s848:SF u_90 4095 9:=tZ (Y 0x3484c964a7cb50880e38f2106915898904152897175c98d145b2c954984f) s847
lemma s849:SF 1056698240 4095 9:=tZ (Y 0x7c83494ca64b84e5506d18947178da) s840
lemma s850:SF u_81 4095 5:=tZ (Y 0x34638a44b2c64d28d28945167975d959a49d) s485
lemma s851:SF 27917395584 4095 5:=tZ (Y 0x2c75cd54f59034f3d08df) s484
lemma s852:SF 3728256 4095 5:=tZ (Y 0x2c72881c85cd58e54f8d389484f34e4d4) s484
lemma s853:SF 53687299200 4095 5:=tZ (Y 0x2c71c95cd5905513518df7e1) s484
lemma s854:SF 10119552 4095 5:=tZ (Y 0x1c65c658820a48b2cd28e1918d38947914d4) s485
lemma s855:SF u_62 4095 5:=tZ (Y 0x2c72881c88d38948554d65175d959a55b65b69b) s484
abbrev L856:List (ℕ×ℕ):=[(u_116,9),(u_47,9),(u_28,9),(u_98,9),(57996438912,9),(63265549952,10),(65447120640,10),(u_90,10),(1056698240,10),(53700201600,6),(u_81,6),(u_83,6),(27917395584,6),(61069069824,6),(3728256,6),(u_118,6),(53687299200,6),(u_63,6),(10119552,6),(u_62,6)]
def I856:List J:=[⟨3968,0x7fffffff0000000003fff,0x40180200c030101800000000201000100c33,0x7fffffff00000000033cc,0x40180200c030101ffffffff02010001033cc,0x40180200c030101800000000201000100000,0x40000000041000040000001000,0,0x40000000041000040000001000,0x41001041041000041001041040041⟩,⟨253952,0xff8000000000000000fc000,0x380e01c0f01c0e000070380f042200823d040,0xff8000000000000000c0000,0x380e01c0f01c0eff8070380f04220082c1040,0x380e01c0f01c0e000070380f0422008201040,0x40040040040000040000000000041,0,0x40040040040000040000000000041,0x1001001001041001041041041000⟩,⟨16252928,0x3ffff000000000000000fff00000,0xc0700603000000060380c0300804171c40084,0x3ffff0000000000000008e300000,0xc070060303ffff060380c030080418e340084,0xc0700603000000060380c0300804100040084,0x1000041000000000000000000,0,0x1000041000000000000000000,0x41040041000041041041041041041⟩,⟨1040187392,0x3fffffffc0000000000000001fff00000000,0x300000000006010180c0100c000d8602000100,0x3fffffffc000000000000000127900000000,0x303fffffffc6010180c0100c00127902000100,0x300000000006010180c0100c00000002000100,0x1001041001000040000001000000,0,0x1001041001000040000001000000,0x40040000040041001041040041041⟩,⟨66571993088,0x3fc0000000000000000000000fe00000000000,0x380781c0380e0e0700e0700f100884082208,0x3fc00000000000000000000000e00000000000,0x3ff80781c0380e0e0700e07000f00884082208,0x380781c0380e0e0700e07000100884082208,0x41000001000041001000000040000,0,0x41000001000041001000000040000,0x41040041000040041041001041⟩,⟨2181570688,0x1ffc0000ff800007ff0000f000fc00f,0x40900a00008020001082400010009104c000c,0x1ffc0000ff800007ff000060003c003,0x40900a1ffc8020ff908247ff100061043c003,0x40900a0000802000108240001000010400000,0x40040000000001000000040,0,0x40040000000001000000040,0x41041001001041041040041041001⟩,⟨4363141376,0xff00000000000000007f00000,0x10d02906415250028a41509412048206304411,0xff00000000000000001c00000,0x10d0290641525ff28a41509412048201c04411,0x10d02906415250028a41509412048200004411,0x1040041000040000040040000,0,0x1040041000040000040040000,0x41040001000041001041001001041⟩,⟨8726282752,0xff80000000000003f0,0x292242489224852524920029240904208083c0,0xff8000000000000030,0x29224248922485252492ffa924090420808030,0x29224248922485252492002924090420808000,0x1041000000041040000001001000,0,0x1041000000041040000001001000,0x40000041041000001041040040041⟩,⟨17452565504,0x3fc007fe00000000000000000fe1f000000000,0x49000248120505024090240e07041010822,0x3fc007fe00000000000000000f018000000000,0x3fc497fe24812050502409024f018041010822,0x49000248120505024090240000041010822,0x41000001000001000000000000000,0,0x41000001000001000000000000000,0x41040041040041041041041041⟩,⟨u_123,0x3ff800003ff00007ff0000001e00f8003c00,0x2000411080008880000824088120088023000,0x3ff800003ff00007ff0000000c0070000c00,0x23ffc11083ff88807ff8240880c0070020c00,0x2000411080008880000824088000000020000,0x40040001001040000000000000001,0,0x40040001001040000000000000001,0x1001040040001041041041041040⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hI856:I856=j4 u_32 u_79 L856 (B 4095):=by rfl
abbrev f856 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_32 u_79 u_101 u_31 u_65 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r856:List h7:=r5 u_31 u_65 0x9659659659659659618618628a28a2 11 [] u_32 I856
lemma c856:d0 u_32 u_79 u_101 u_31 u_65 0x9659659659659659618618628a28a2 11 L856=true:=by decide +kernel
abbrev o856k:List (Bool×h7):=(r856).flatMap (fun s=>p0 u_32 u_31 u_65 10 (true,s))
set_option maxHeartbeats 0 in
lemma o856s_0:((o856k).take 150).all (f856 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o856s_1:(((o856k).drop 150).take 146).all (f856 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o856s_2:(((o856k).drop 296).take 114).all (f856 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o856s_3:(((o856k).drop 410).take 161).all (f856 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o856s_d4:((o856k).drop 571).all (f856 10)=true:=by decide +kernel
lemma o856s:(o856k).all (f856 10)=true:=I9 o856s_0 (n7 o856s_1 (n7 o856s_2 (n7 o856s_3 o856s_d4)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o856:(r856).all (fun s=>!j8 u_32 u_79 u_101 u_31 u_65 11 true s.ls s.pz s.ws)=true:=P9 u_32 u_79 u_101 u_31 u_65 8 r856 (by decide +kernel) o856s
lemma s856:SF u_32 4095 11:=pSL hI856 c856 (I s804 (I s780 (I s790 (I s818 (I s819 (I s840 (I s847 (I s848 (I s849 (I s767 (I s850 (I s801 (I s851 (I s772 (I s852 (I s484 (I s853 (I s808 (I s854 (I s855 a3)))))))))))))))))))) o856
lemma s857:SF u_113 4095 7:=tZ (Y 0x7871c930a48b88d5918d335585f4df7d5) s486
lemma s858:SF 55616683200 4095 8:=tZ (Y 0x7c62894c964b84c24d5506d13124578d8717892) s762
abbrev L859:List (ℕ×ℕ):=[(u_27,11),(u_10,11),(u_22,11),(u_78,11),(u_32,12),(u_130,8),(u_93,8),(38177484800,8),(u_113,8),(57996438912,9),(u_116,9),(46903593664,9),(u_98,9),(u_28,9),(55616683200,9)]
def I859:List J:=[⟨4032,0x1fffffffff00000000000001ffff,0x600c00e00600700380300300e0000000000204008000410070e7,0x1fffffffff000000000000018f18,0x600c00e00600700380300300ffffffffff020400800041018f18,0x600c00e00600700380300300e000000000020400800041000000,0x40000000040000001000,0,0x40000000040000001000,0x1001041041001041040041⟩,⟨u_2,0xffe000000000000000000000fe0000,0x780f00f00780f803c03c03c00000f01e01f0408210020823e8100,0xffe000000000000000000000c00000,0x780f00f00780f803c03c03cffe00f01e01f040821002082c08100,0x780f00f00780f803c03c03c00000f01e01f040821002082008100,0x41000001040040041,0,0x41000001040040041,0x1041000041040001001000⟩,⟨u_29,0xfffffffff00000000000000000003ffff000000,0x18070070018030000000000003007006006008000205c71c400208,0xfffffffff0000000000000000000238e3000000,0x180700700180300fffffffff0300700600600800020638e3400208,0x180700700180300000000000030070060060080002040000400208,0x1000000000000040000000,0,0x1000000000000040000000,0x41041041041001041041⟩,⟨u_5,0x3fffffffff0000000000000000000000003fffc0000000000,0xe018000000000001c00c00c01c03801803800011dc380820000400,0x3fffffffff000000000000000000000000223c40000000000,0xe01803fffffffff1c00c00c01c0380180380001223c40820000400,0xe018000000000001c00c00c01c0380180380001000000820000400,0x41001000000000,0,0x41001000000000,0x1041041000040041041041⟩,⟨u_4,0xfffffc000000000000000000000000000000fffc00000000000000,0x3801e01c00e00700f00e01c00e01c00f1e200421000810810,0xfffffc0000000000000000000000000000000e1c00000000000000,0xffffff801e01c00e00700f00e01c00e01c000e1e00421000810810,0x3801e01c00e00700f00e01c00e01c00000200421000810810,0x1000000000000000000,0,0x1000000000000000000,0x1040041041041041041041⟩,⟨1090785344,0x1ffc000000000000000fff00000000000001fc0000003f000000,0x20a00001200a009044845000042081082081001c44080023021021,0x1ffc000000000000000fff00000000000001e00000001c000000,0x20bffc01200a009044845fff04208108208101e04408001c021021,0x20a00001200a009044845000042081082081000044080000021021,0x41001040000001000000,0,0x41001040000001000000,0x1000040001041040041041⟩,⟨2181570688,0x1fff000000000ffe000001fff0000007c0000fe001f,0x80100900280000200100100000410220000102000444104c00018,0x1fff000000000ffe000001fff0000003800003e0007,0x80100900281fff200100100ffe410221fff1020003841043e0007,0x80100900280000200100100000410220000102000004104000000,0x40000040,0,0x40000040,0x1041041041041001041001⟩,⟨4363141376,0x7ff000000000000000000000001fc0000000,0x4148150244144124890002452849025045022040881018c0042042,0x7ff000000000000000000000000700000000,0x4148150244144124897ff245284902504502204088100700042042,0x414815024414412489000245284902504502204088100000042042,0x1001040001041040000001,0,0x1001040001041040000001,0x40001040000001041040⟩,⟨8726282752,0xffe000000000000000000fe0,0x921222240920920910288488511224000a24408110208208080f00,0xffe0000000000000000000e0,0x921222240920920910288488511224ffea244081102082080800e0,0x921222240920920910288488511224000a24408110208208080000,0x1040000041041000001000,0,0x1040000041041000001000,0x1041000000041040041⟩,⟨17452565504,0xffe000001ffe000000000000000000000000fe001f800000000000,0x4484880002440220120120280480480480e0003810410104084,0xffe000001ffe000000000000000000000000f0001c000000000000,0xffe448489ffe244022012012028048048048f0001c010410104084,0x448488000244022012012028048048048000000010410104084,0x40001040000000000,0,0x40001040000000000,0x1041001040001041041041⟩,⟨u_123,0x3ffe000000fff800000001fff0000000003e003e00001f000,0x40080001041080000420820800000811010810220022000218000,0x3ffe000000fff800000001fff0000000001c001c000007000,0x40083fff041080fffc20820801fff8110108101c001c000207000,0x40080001041080000420820800000811010810000000000200000,0x1000000000040000,0,0x1000000000040000,0x1041040041041041001041⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hI859:I859=j4 u_0 u_8 L859 (B 4095):=by rfl
abbrev f859 (k:ℕ) (q:Bool×h7):Bool:=!j8 u_0 u_8 u_11 u_3 u_103 k q.1 q.2.ls q.2.pz q.2.ws
abbrev r859:List h7:=r5 u_3 u_103 0x249249249259659618a28a2 13 [u_13,u_20,u_6,u_16,u_7,u_14,u_4,u_5,u_29,u_2,4032] u_0 I859
lemma c859:d0 u_0 u_8 u_11 u_3 u_103 0x249249249259659618a28a2 13 L859=true:=by decide +kernel
abbrev o859k:List (Bool×h7):=(r859).flatMap (fun s=>p0 u_0 u_3 u_103 12 (true,s))
abbrev o859k2:List (Bool×h7):=(o859k).flatMap (p0 u_0 u_3 u_103 11)
set_option maxHeartbeats 0 in
lemma o859s2_0:((o859k2).take 74).all (f859 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s2_1:(((o859k2).drop 74).take 2).all (f859 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s2_2:(((o859k2).drop 76).take 6).all (f859 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s2_3:(((o859k2).drop 82).take 6).all (f859 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s2_4:(((o859k2).drop 88).take 6).all (f859 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s2_5:(((o859k2).drop 94).take 14).all (f859 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s2_6:(((o859k2).drop 108).take 37).all (f859 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s2_7:(((o859k2).drop 145).take 90).all (f859 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s2_8:(((o859k2).drop 235).take 120).all (f859 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s2_9:(((o859k2).drop 355).take 59).all (f859 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s2_10:(((o859k2).drop 414).take 47).all (f859 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s2_11:(((o859k2).drop 461).take 13).all (f859 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s2_12:(((o859k2).drop 474).take 20).all (f859 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s2_13:(((o859k2).drop 494).take 82).all (f859 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s2_14:(((o859k2).drop 576).take 48).all (f859 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s2_15:(((o859k2).drop 624).take 160).all (f859 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s2_16:(((o859k2).drop 784).take 23).all (f859 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s2_17:(((o859k2).drop 807).take 77).all (f859 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s2_18:(((o859k2).drop 884).take 94).all (f859 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s2_19:(((o859k2).drop 978).take 132).all (f859 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s2_20:(((o859k2).drop 1110).take 106).all (f859 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s2_21:(((o859k2).drop 1216).take 134).all (f859 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s2_22:(((o859k2).drop 1350).take 12).all (f859 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s2_23:(((o859k2).drop 1362).take 9).all (f859 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s2_24:(((o859k2).drop 1371).take 22).all (f859 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s2_25:(((o859k2).drop 1393).take 21).all (f859 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s2_26:(((o859k2).drop 1414).take 122).all (f859 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s2_27:(((o859k2).drop 1536).take 104).all (f859 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s2_28:(((o859k2).drop 1640).take 207).all (f859 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s2_29:(((o859k2).drop 1847).take 75).all (f859 11)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma o859s2_d30:((o859k2).drop 1922).all (f859 11)=true:=by decide +kernel
lemma o859s2:(o859k2).all (f859 11)=true:=I9 o859s2_0 (n7 o859s2_1 (n7 o859s2_2 (n7 o859s2_3 (n7 o859s2_4 (n7 o859s2_5 (n7 o859s2_6 (n7 o859s2_7 (n7 o859s2_8 (n7 o859s2_9 (n7 o859s2_10 (n7 o859s2_11 (n7 o859s2_12 (n7 o859s2_13 (n7 o859s2_14 (n7 o859s2_15 (n7 o859s2_16 (n7 o859s2_17 (n7 o859s2_18 (n7 o859s2_19 (n7 o859s2_20 (n7 o859s2_21 (n7 o859s2_22 (n7 o859s2_23 (n7 o859s2_24 (n7 o859s2_25 (n7 o859s2_26 (n7 o859s2_27 (n7 o859s2_28 (n7 o859s2_29 o859s2_d30)))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o859s:(o859k).all (f859 12)=true:=X6 u_0 u_8 u_11 u_3 u_103 9 o859k (by decide +kernel) o859s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o859:(r859).all (fun s=>!j8 u_0 u_8 u_11 u_3 u_103 13 true s.ls s.pz s.ws)=true:=P9 u_0 u_8 u_11 u_3 u_103 10 r859 (by decide +kernel) o859s
lemma q859:RF u_0 4095 13 [u_13,u_20,u_6,u_16,u_7,u_14,u_4,u_5,u_29,u_2,4032]:=pRL hI859 c859 (I s773 (I s786 (I s803 (I s809 (I s856 (I s490 (I s750 (I s787 (I s857 (I s819 (I s804 (I s762 (I s818 (I s790 (I s858 a3))))))))))))))) o859
lemma q860:RF u_0 4095 13 [u_20,u_6,u_16,u_7,u_14,u_4,u_5,u_29,u_2,4032]:=rSp u_13 2047 s749 q859
lemma q861:RF u_0 4095 13 [u_6,u_16,u_7,u_14,u_4,u_5,u_29,u_2,4032]:=rSp u_20 3071 s724 q860
lemma q862:RF u_0 4095 13 [u_16,u_7,u_14,u_4,u_5,u_29,u_2,4032]:=rSp u_6 3583 s691 q861
lemma q863:RF u_0 4095 13 [u_7,u_14,u_4,u_5,u_29,u_2,4032]:=rSp u_16 3839 s667 q862
lemma q864:RF u_0 4095 13 [u_14,u_4,u_5,u_29,u_2,4032]:=rSp u_7 3967 s647 q863
lemma q865:RF u_0 4095 13 [u_4,u_5,u_29,u_2,4032]:=rSp u_14 4031 s622 q864
lemma q866:RF u_0 4095 13 [u_5,u_29,u_2,4032]:=rSp u_4 4063 s616 q865
lemma q867:RF u_0 4095 13 [u_29,u_2,4032]:=rSp u_5 4079 s559 q866
lemma q868:RF u_0 4095 13 [u_2,4032]:=rSp u_29 4087 (sW 4087 s336) q867
lemma q869:RF u_0 4095 13 [4032]:=rSp u_2 4091 s518 q868
lemma q870:RF u_0 4095 13 []:=rSp 4032 4093 s429 q869
lemma s871:SF u_0 4095 13:=g6 q870
lemma s_dup2_13:V 68702961663 (B 4095) 13:=Z (M':=u_0) (A':=B 4095) (xs:=[(0,18),(1,19),(2,20),(3,21),(4,22),(5,23)]) (by decide +kernel) s871
set_option maxHeartbeats 0 in
lemma s872:SF u_21 4086 14:=pS 19102182053 49617294682 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x1f [(u_0,15)] (I (sM 4086 s336) a3)
set_option maxHeartbeats 0 in
lemma q873:RF u_21 4087 14 [63]:=pR 19102182053 49617294682 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x20 [(u_0,14)] (I (a8 (A':=B 4095) (by decide +kernel) s871) a3)
lemma s_full_aone:V u_21 (B 4087) 14:=g6 (c5 63 (A':=B 4086) (by decide +kernel) (k9 [] s872) q873)
set_option maxHeartbeats 0 in
lemma q874:RF u_21 4095 14 [u_29]:=pR 19102182053 49617294682 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x20 [(68702961663,14)] (I s_dup2_13 a3)
lemma s_full_all:V u_21 (B 4095) 14:=g6 (c5 u_29 (A':=B 4087) (by decide +kernel) (k9 [] s_full_aone) q874)
lemma Zo:d5 c6 14:=e0 (a8 (A':=B 4095) (by decide +kernel) s_full_all)
end Cert
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Aq g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(19102182053:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j9 c6 (Df c6) (g5 x9 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp aX i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:g5 x9 i=0
      . exact Or.inl hx0
      . by_cases hx1:g5 x9 i=c6
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Zs Fw (Nat.le_of_not_lt h))
 have hfin:g5 (L2 C.gates x9) C.output=g4:=by
  rw [← aW,g5,aB,List.map_map]
  congr 1;unfold x9;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=K1 (nu2:=1) (aC C.gates hF J4.1 J4.2.1 12 x9 (Df c6) Fw bO hinv C.output hfin) hs (by rw [Wu];exact hN)
 rw [← J4.2.2] at hb
 exact Zo hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem cU (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (19102182053:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124966__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def As:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.and,[1,9]⟩,⟨.or,[5,11]⟩,⟨.or,[0,3]⟩,⟨.or,[10,14]⟩,⟨.or,[4,6]⟩,⟨.or,[1,16]⟩,⟨.or,[15,17]⟩,⟨.and,[13,18]⟩,⟨.or,[2,17]⟩,⟨.and,[7,20]⟩,⟨.or,[8,16]⟩,⟨.and,[15,22]⟩,⟨.or,[21,23]⟩,⟨.or,[19,24]⟩,⟨.or,[12,25]⟩],26⟩
theorem cQ:PEqualNP.MetaComplexity.FanInTwo As:=by
 intro g hg
 simp only [As,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124966__k15_aux
open PEqualNP.Outside.V_meta_124966__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124966__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 19102182053 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 19102182053 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨As, cQ, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => cU C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
