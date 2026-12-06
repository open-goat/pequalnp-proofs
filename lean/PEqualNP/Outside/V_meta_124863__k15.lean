import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
/-
SPDX-License-Identifier: Apache-2.0
Cover and proof contributions: gbw and bose317.
Adapted from PEqualNP/Outside/V_meta_125166__k14.lean (PR #141645),Apache-2.0,
PEqualNP/Outside/V_meta_125361__k14.lean (PR #142044,Junko Tambo),Apache-2.0,
and PEqualNP/Outside/V_meta_124847__k14.lean (PR #142075,Uwe Schwarz),Apache-2.0,
extended to exact notBudget<=1 (ONE-NOT-POR-SWAR-COVER OPT7-slim).
-/
namespace PEqualNP.Outside.V_meta_124863__k15_aux
open Bool renaming rec → AA, false_and → BE, or_eq_false_iff → BL, toNat_true → BM, or_false → BZ, and_true → CA, and_self → CB
open Nat renaming rec → AD, zero_lt_succ → AH, and_two_pow_sub_one_eq_mod → AO, testBit_mod_two_pow → AP, testBit_div_two_pow → AQ, succ_lt_succ → AY, testBit_shiftRight → BD, and_zero → BR, le_succ_of_le → BV, zero_or → BW, xor_assoc → BY, mul → CC, beq_refl → CD, pow → CE
open List renaming append_nil → AE, range → AF, rec → AG, eq_nil_of_length_eq_zero → AI, contains_cons → AK, map_append → AL, filter_cons → AR, any_map → AT, getD_cons_zero → AZ, getD_cons_succ → BA, filter_sublist → BB, append_of_mem → BC, any_eq_false → BF, getElem?_eq_none → BG, mem_append_right → BH, mem_flatMap → BI, reverse_nil → BJ, perm_middle → BK, toFinset_cons → BT, mem_singleton → BU, getElem?_map → BX
open Finset renaming insert_eq_of_mem → AJ, mem_insert_of_mem → AM, union_subset_union_right → AN, mem_image_of_mem → AS, disjoint_empty_right → AU, filter_insert → AV, singleton_injective → AW, mem_union → AX, insert_erase → BN, notMem_empty → BO, empty_subset → BP, image_insert → BQ, insert_comm → BS
noncomputable section
open Nat (beq_eq ble_eq)
open Or (inl inr)
abbrev W:=List
abbrev Y:=Bool
abbrev P:=Finset
abbrev rb:=@Finset.singleton_subset_iff
abbrev rc:=@List.mem_sublists
abbrev rd:=@Nat.not_lt
abbrev re:=@Finset.mem_erase
abbrev rf:=@False.elim
abbrev rg:=@List.mem_range
abbrev rh:=@List.filter_sublist
abbrev ri:=@Finset.card_eq_zero
lemma ac:(false=true)=False:=Bool.false_eq_true
lemma ad(a b:Bool):((a||b)=true)=(a=true\/b=true):=Bool.or_eq_true a b
lemma ae{a b:Bool}:((a&&b)=true)↔(a=true/\b=true):=Bool.and_eq_true_iff
lemma af(a b:Bool):((a&&b)=true)=(a=true/\b=true):=Bool.and_eq_true a b
lemma ag:(!true)=false:=rfl
lemma ah:(!false)=true:=rfl
lemma ai(b:Bool):(true&&b)=b:=Bool.true_and b
lemma aj(b:Bool):(true||b)=true:=Bool.true_or b
lemma ak(b:Bool):(false||b)=b:=Bool.false_or b
lemma al(x y i:ℕ):(x&&&y).testBit i=(x.testBit i&&y.testBit i):=Nat.testBit_and x y i
lemma an(x y i:ℕ):(x|||y).testBit i=(x.testBit i||y.testBit i):=Nat.testBit_or x y i
lemma ao{x y:ℕ}(h:∀i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma ap(n i:ℕ):(2^n-1).testBit i=decide (i<n):=Nat.testBit_two_pow_sub_one n i
lemma aq(x y i:ℕ):(x^^^y).testBit i=xor (x.testBit i) (y.testBit i):=Nat.testBit_xor x y i
lemma ar{α β:Type*}{f:α->β}{l:List α}{b:β}:b∈l.map f↔∃a∈l,f a=b:=List.mem_map
lemma au{α:Type*}[DecidableEq α]{s:List α}{a:α}:a∈s.toFinset↔a∈s:=List.mem_toFinset
lemma aw{α:Type*}{a b:α}{l:List α}:a∈b::l↔a=b\/a∈l:=List.mem_cons
lemma ax{α:Type*}(s t u:List α):s++t++u=s++(t++u):=List.append_assoc s t u
lemma ay{α:Type*}{a:α}{as:List α}:(a::as).reverse=as.reverse++[a]:=List.reverse_cons
lemma az{α:Type*}{a:α}{l:List α}:(a::l).Nodup↔a∉l/\l.Nodup:=List.nodup_cons
lemma aF{α:Type*}{a:α}{as:List α}:(a::as).length=as.length+1:=rfl
lemma aN{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}:a∈insert b s↔a=b\/a∈s:=Finset.mem_insert
lemma ba{α:Type*}{s:Finset α}{p:α->Prop}[DecidablePred p]{a:α}:a∈s.filter p↔a∈s/\p a:=Finset.mem_filter
lemma bb{α:Type*}{a b:α}:a∈({b}:Finset α)↔a=b:=Finset.mem_singleton
lemma bc(a b c:ℕ):a|||b|||c=a|||(b|||c):=Nat.or_assoc a b c
lemma bd(a b:ℕ):a|||b=b|||a:=Nat.or_comm a b
lemma be(a b c:ℕ):a&&&b&&&c=a&&&(b&&&c):=Nat.and_assoc a b c
lemma bf(a b:ℕ):a&&&b=b&&&a:=Nat.and_comm a b
lemma bg{α:Type*}{a:α}{s t:List α}:a∈s++t↔a∈s\/a∈t:=List.mem_append
lemma bh(b:Bool):(b&&false)=false:=Bool.and_false b
lemma bj{α β γ:Type*}{f:β->γ}{g:α->β}:(f∘g)=(fun x=>f (g x)):=rfl
lemma bk{α:Type*}{l:List α}{p:α->Bool}:(l.all p=true)↔∀x∈l,p x=true:=List.all_eq_true
lemma bl{α:Type*}[BEq α][LawfulBEq α]{a:α}{l:List α}:l.contains a=true↔a∈l:=List.contains_iff_mem
lemma bm{α:Type*}[DecidableEq α]{a:α}{s:Finset α}(h:a∉s):(insert a s).card=s.card+1:=Finset.card_insert_of_notMem h
lemma bn{α:Type*}[DecidableEq α](s:Finset α){t:Finset α}{a:α}(h:a∈t):a∈s∪t:=Finset.mem_union_right s h
lemma bo{α:Type*}[DecidableEq α]{s:Finset α}(t:Finset α){a:α}(h:a∈s):a∈s∪t:=Finset.mem_union_left t h
lemma bp{α:Type*}{l:List α}{p:α->Bool}:l.any p=true↔∃x∈l,p x=true:=List.any_eq_true
lemma bq{α β:Type*}{f:α->β}{a:α}{l:List α}:(a::l).map f=f a::l.map f:=rfl
lemma br{α:Type*}[DecidableEq α]{l:List α}(h:l.Nodup):l.toFinset.card=l.length:=List.toFinset_card_of_nodup h
lemma bs{α:Type*}{p:α->Bool}{l:List α}{a:α}:a∈l.filter p↔a∈l/\p a=true:=List.mem_filter
lemma bt{α β:Type*}(f:α->β){l:List α}:(l.map f).length=l.length:=List.length_map f
lemma bu{α:Type*}{l:List α}{n:ℕ}(h:n<l.length):l[n]∈l:=List.getElem_mem h
lemma bv{α:Type*}(a:α):({a}:Finset α).card=1:=Finset.card_singleton a
lemma bw{α:Type*}[DecidableEq α](a:α){s t:Finset α}(h:s⊆t):insert a s⊆insert a t:=Finset.insert_subset_insert a h
lemma bx{α:Type*}[DecidableEq α](s t:Finset α):(s∪t).card<=s.card+t.card:=Finset.card_union_le s t
lemma bz{α:Type*}[DecidableEq α](a:α)(s:Finset α):a∈insert a s:=Finset.mem_insert_self a s
lemma ca{α:Type*}{a:α}(y:α){l:List α}(h:a∈l):a∈y::l:=List.mem_cons_of_mem y h
lemma cb{α:Type*}{a:α}{as bs:List α}:(a::as)++bs=a::(as++bs):=rfl
lemma cc(b:Bool):((!b)=true)=(b=false):=Bool.not_eq_true' b
lemma cd{m n k:ℕ}(h:m<k*n):m/k<n:=Nat.div_lt_of_lt_mul h
lemma ce(x:ℕ):x&&&x=x:=Nat.and_self x
lemma cf(n m:ℕ):n^(m+1)=n^m*n:=Nat.pow_succ n m
lemma cg(n m:ℕ):n*m=m*n:=Nat.mul_comm n m
lemma ch(i:ℕ):(0:ℕ).testBit i=false:=Nat.zero_testBit i
lemma ci{α:Type*}(l:List α):[]++l=l:=rfl
lemma cj{α:Type*}[DecidableEq α]{s1 s2:Finset α}:s2⊆s1∪s2:=Finset.subset_union_right
lemma ck{α:Type*}(a:α)(as:List α)(b:α)(bs:List α):(a::as=b::bs)=(a=b/\as=bs):=List.cons.injEq a as b bs
lemma cl(x:ℕ):x|||0=x:=Nat.or_zero x
lemma cm{α:Type*}[DecidableEq α](a:α)(s:Finset α):(insert a s).card<=s.card+1:=Finset.card_insert_le a s
lemma cn{α:Type*}{l:List α}{n:ℕ}{d:α}:l.getD n d=(l[n]?).getD d:=List.getD_eq_getElem?_getD
lemma co{α:Type*}{l:List α}{i:ℕ}(h:i<l.length):l[i]?=some l[i]:=List.getElem?_eq_getElem h
lemma cp{a b:ℕ}(h:¬a<b):b<=a:=Nat.le_of_not_lt h
lemma cq{α:Type*}[DecidableEq α]{s t:Finset α}:Disjoint s t↔∀{a},a∈s->a∉t:=Finset.disjoint_left
lemma cr{a:ℕ}{l:List ℕ}:(a::l).sum=a+l.sum:=List.sum_cons
lemma cs{n:ℕ}:n<=1↔n=0\/n=1:=Nat.le_one_iff_eq_zero_or_eq_one
lemma ct{n m:ℕ}(h:n+1<m+1):n<m:=Nat.lt_of_succ_lt_succ h
lemma cu{α:Type*}(a:α):a∈({a}:Finset α):=Finset.mem_singleton_self a
lemma cv{α:Type*}(s:Finset α):s⊆s:=Finset.Subset.refl s
lemma cw{b:Bool}:b=false↔b≠true:=Bool.eq_false_iff
open Nat (lor land xor beq ble sub add succ shiftRight)
open Bool (false_eq_true or_eq_true and_eq_true and_eq_true_iff)
open List (mem_map mem_cons mem_append mem_reverse any_append any_nil all_cons all_append all_reverse length_append length_cons length_nil)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->P α) (uop:α->P α) (goal:α)
def i1:ℕ->ℕ->P α->Prop
|0,_,av=>goal ∈ av
|k+1,nu,av=>i1 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,i1 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,i1 k (nu - 1) (insert z av))
def k4:ℕ->ℕ->P α->P α->Prop
|0,_,d,av=>av ⊆ d
|u+1,un,d,av=>k4 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,k4 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,k4 u (un - 1) (insert z d) av)
def V5 (isU:Y)(A:P α)(z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def n1 (isU:Y)(s:P α)(z:α)(s':P α):Prop:=∃ A d:P α,V5 bop uop isU A z/\z ∉ s/\s=A∪d/\s'=insert z d
def g2:ℕ->W α->P α->Prop
|_,[],s=>s={goal}
|nu,z::zs,s=>∃ s',
   (n1 bop uop false s z s'/\g2 nu zs s') \/
   (0 < nu/\n1 bop uop true s z s'/\g2 (nu - 1) zs s')
variable {bop uop goal}
lemma D7 {k e d:ℕ}{o:P α}(h:i1 bop uop goal k e o)(g:e<=d):i1 bop uop goal k d o:=by
 induction k generalizing e d o with
 | zero=>exact h
 | succ k i =>
  rcases h with f| ⟨a,m,b,q,l,z,j,c⟩| ⟨p,a,m,z,j,c⟩
  . exact inl (i f g)
  . exact inr (inl ⟨a,m,b,q,l,z,j,i c g⟩)
  . exact inr (inr ⟨by omega,a,m,z,j,i c (by omega)⟩)
lemma R1 {k n c nu2:ℕ}{f:P α}(h:i1 bop uop goal k c f)(e:k<=n) (d:c<=nu2):i1 bop uop goal n nu2 f:=by
 have i:i1 bop uop goal k nu2 f:=D7 h d;induction e with
 | refl=>exact i
 | step _ g=>exact inl g
lemma L9 {k nu:ℕ}{f e:P α}(h:i1 bop uop goal k nu f)(c:f ⊆ e):i1 bop uop goal k nu e:=by
 induction k generalizing nu f e with
 | zero=>exact c h
 | succ k j =>
  rcases h with g| ⟨a,o,b,p,m,z,l,d⟩| ⟨i,a,o,z,l,d⟩
  . exact inl (j g c)
  . exact inr (inl ⟨a,c o,b,c p,m,z,l,j d (bw z c)⟩)
  . exact inr (inr ⟨i,a,c o,z,l,j d (bw z c)⟩)
lemma X0 {u un:ℕ}{d j i:P α}(h:k4 bop uop u un d j)(f:i ⊆ j):k4 bop uop u un d i:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u l =>
  rcases h with e| ⟨a,p,b,q,o,z,m,c⟩| ⟨g,a,p,z,m,c⟩
  . exact inl (l e)
  . exact inr (inl ⟨a,p,b,q,o,z,m,l c⟩)
  . exact inr (inr ⟨g,a,p,z,m,l c⟩)
lemma Fs {u un m f:ℕ}{d r:P α}(p:k4 bop uop u un d r)(s:i1 bop uop goal m f r):i1 bop uop goal (u+m) (un+f) d:=by
 induction u generalizing un d with
 | zero=>simpa using D7 (L9 s p) (Nat.le_add_left f un)
 | succ u h =>
  rw[Nat.succ_add];rcases p with e| ⟨a,o,b,j,l,z,i,c⟩| ⟨q,a,o,z,i,c⟩
  . exact inl (h e)
  . exact inr (inl ⟨a,o,b,j,l,z,i,h c⟩)
  . have g:un - 1+f=un+f - 1:=by omega
    exact inr (inr ⟨by omega,a,o,z,i,g ▸ h c⟩)
lemma Fc {u un:ℕ}{c d:P α}(h:k4 bop uop u un c d):k4 bop uop (u+1) un c d:=inl h
lemma Ff {u un:ℕ}{d g:P α}(h:k4 bop uop u un d g){a b z:α}(s:a ∈ g)(r:b ∈ g)(o:a≠b)(p:z ∈ bop a b):k4 bop uop (u+1) un d (insert z g):=by
 induction u generalizing un d with
 | zero=>exact inr (inl ⟨a,h s,b,h r,o,z,p,bw z h⟩)
 | succ u i =>
  rcases h with e| ⟨x,l,y,q,j,w,m,c⟩| ⟨f,x,l,w,m,c⟩
  . exact inl (i e)
  . exact inr (inl ⟨x,l,y,q,j,w,m,i c⟩)
  . exact inr (inr ⟨f,x,l,w,m,i c⟩)
lemma Fg {u un:ℕ}{d m:P α}(h:k4 bop uop u un d m){a z:α}(r:a ∈ m)(p:z ∈ uop a):k4 bop uop (u+1) (un+1) d (insert z m):=by
 induction u generalizing un d with
 | zero=>exact inr (inr ⟨AH un,a,h r,z,p,bw z h⟩)
 | succ u f =>
  rcases h with e| ⟨x,i,y,q,g,w,j,c⟩| ⟨o,x,i,w,j,c⟩
  . exact inl (f e)
  . exact inr (inl ⟨x,i,y,q,g,w,j,f c⟩)
  . have l:(un - 1)+1=un:=by omega
    exact inr (inr ⟨AH un,x,i,w,j,by simpa[l] using f c⟩)
lemma Ev {u un:ℕ}{h s m:P α}{z:α}{e:Y}(o:k4 bop uop u un h s)(p:n1 bop uop e s z m):k4 bop uop (u+1) (un+e.toNat) h m:=by
 rcases p with ⟨A,f,g,_,c,rfl⟩;have d:f ⊆ s:=c ▸ cj;cases e with
 | false =>
  rcases g with ⟨a,b,j,rfl,i⟩;have l:a ∈ s:=c ▸ bo _ (by simp);have q:b ∈ s:=c ▸ bo _ (by simp);simpa using X0 (Ff o l q j i) (bw z d)
 | true =>
  rcases g with ⟨a,rfl,i⟩;have l:a ∈ s:=c ▸ bo _ (by simp);simpa using X0 (Fg o l i) (bw z d)
lemma Ew {d c:ℕ}{g:W α}{s:P α}(h:g2 bop uop goal d g s)(i:d<=c):g2 bop uop goal c g s:=by
 induction g generalizing d c s with
 | nil=>exact h
 | cons z g l =>
  rcases h with ⟨j,⟨f,e⟩| ⟨m,f,e⟩⟩
  . exact ⟨j,inl ⟨f,l e i⟩⟩
  . exact ⟨j,inr ⟨by omega,f,l e (by omega)⟩⟩
lemma Fo {k nu:ℕ}{l:P α}(h:i1 bop uop goal k nu l):∃ m:W α,m.length<=k/\∃ s ⊆ l,g2 bop uop goal nu m s:=by
 induction k generalizing nu l with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},rb.mpr h,rfl⟩
 | succ k ih =>
  rcases h with r| ⟨a,ha,b,hb,a0,z,hz,j⟩| ⟨v,a,ha,z,hz,j⟩
  . obtain ⟨m,d,s,q,g⟩:=ih r;exact ⟨m,BV d,s,q,g⟩
  . obtain ⟨m,d,t,p,g⟩:=ih j;by_cases sub:t ⊆ l
    . exact ⟨m,BV d,t,sub,g⟩
    . have f:z ∈ t:=by
       by_contra hn;apply sub;intro u o;rcases aN.mp (p o) with rfl| y
       . exact rf (hn o)
       . exact y
      have e:z ∉ l:=fun hh=>sub ((AJ hh) ▸ p);let c:=t.erase z
      have i:c ⊆ l:=by
       intro u o;have hu':=re.mp o;exact (aN.mp (p hu'.2)).resolve_left hu'.1
      let s:P α:=({a,b}:P α)∪c;have q:s ⊆ l:=Finset.union_subset (Finset.insert_subset ha (rb.mpr hb)) i
      refine ⟨z::m,Nat.succ_le_succ d,s,q,insert z c,
       inl ⟨⟨{a,b},c,⟨a,b,a0,rfl,hz⟩,fun hm=>e (q hm),rfl,rfl⟩,?_⟩⟩
      simpa[c,BN f] using g
  . obtain ⟨m,d,t,p,g⟩:=ih j;by_cases sub:t ⊆ l
    . exact ⟨m,BV d,t,sub,Ew g (by omega)⟩
    . have f:z ∈ t:=by
       by_contra hn;apply sub;intro u o;rcases aN.mp (p o) with rfl| y
       . exact rf (hn o)
       . exact y
      have e:z ∉ l:=fun hh=>sub ((AJ hh) ▸ p);let c:=t.erase z
      have i:c ⊆ l:=by
       intro u o;have hu':=re.mp o;exact (aN.mp (p hu'.2)).resolve_left hu'.1
      let s:P α:={a}∪c;have q:s ⊆ l:=Finset.union_subset (rb.mpr ha) i
      refine ⟨z::m,Nat.succ_le_succ d,s,q,insert z c,
       inr ⟨v,⟨{a},c,⟨a,rfl,hz⟩,fun hm=>e (q hm),rfl,rfl⟩,?_⟩⟩
      simpa[c,BN f] using g
lemma Eo {nu:ℕ}{j:W α}{s:P α}(h:g2 bop uop goal nu j s):i1 bop uop goal j.length nu s:=by
 induction j generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact cu goal
 | cons z j p =>
  rcases h with ⟨q,⟨⟨A,d,g,_,c,rfl⟩,f⟩| ⟨i,⟨A,d,g,_,c,rfl⟩,f⟩⟩
  . have m:=p f;have e:insert z d ⊆ insert z s:=bw z (c ▸ cj);rcases g with ⟨a,b,o,rfl,l⟩
    exact inr (inl ⟨a,c ▸ bo _ (by simp),
     b,c ▸ bo _ (by simp),o,z,l,L9 m e⟩)
  . have m:=p f;have e:insert z d ⊆ insert z s:=bw z (c ▸ cj);rcases g with ⟨a,rfl,l⟩;exact inr (inr ⟨i,a,c ▸ bo _ (by simp),z,l,L9 m e⟩)
lemma m9 {nu:ℕ}{g:W α}{s:P α}(h:g2 bop uop goal nu g s):s.card<=g.length+1:=by
 induction g generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z g l =>
  rcases h with ⟨p,⟨⟨A,c,⟨a,b,_,rfl,_⟩,d,rfl,rfl⟩,f⟩ |
            ⟨_,⟨A,c,⟨a,rfl,_⟩,d,rfl,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun j=>d (bn _ j);have i:=l f;rw[bm e] at i;have m:=bx ({a,b}:P α) c;have o:=cm a {b};simp only[bv] at o;simp only[aF];omega
  . have e:z ∉ c:=fun j=>d (bn _ j);have i:=l f;rw[bm e] at i;have m:=bx ({a}:P α) c;simp only[bv,aF] at m ⊢;omega
lemma Ns (D:α->Prop)(o:D goal)(g:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)(f:∀ a,∀ z ∈ uop a,D z->D a){nu:ℕ}{j:W α}{s:P α}(h:g2 bop uop goal nu j s):∃ w ∈ s,D w:=by
 induction j generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],o⟩
 | cons z j m =>
  rcases h with ⟨r,⟨⟨A,e,⟨a,b,_,rfl,l⟩,_,rfl,rfl⟩,d⟩ |
            ⟨_,⟨A,e,⟨a,rfl,l⟩,_,rfl,rfl⟩,d⟩⟩
  . obtain ⟨w,c,i⟩:=m d;rcases aN.mp c with rfl| c
    . rcases g a b w l i with q| p
      . exact ⟨a,bo _ (by simp),q⟩
      . exact ⟨b,bo _ (by simp),p⟩
    . exact ⟨w,bn _ c,i⟩
  . obtain ⟨w,c,i⟩:=m d;rcases aN.mp c with rfl| c
    . exact ⟨a,bo _ (by simp),f a w l i⟩
    . exact ⟨w,bn _ c,i⟩
lemma Nt (D:α->Prop)(o:D goal)(d:∀ a b,∀ z ∈ bop a b,D z->D a\/D b){e:W α}{s:P α}(h:g2 bop uop goal 0 e s):∃ w ∈ s,D w:=by
 induction e generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],o⟩
 | cons z e l =>
  rcases h with ⟨r,⟨⟨A,i,⟨a,b,_,rfl,m⟩,_,rfl,rfl⟩,g⟩| ⟨c,_,_⟩⟩
  . obtain ⟨w,f,j⟩:=l g;rcases aN.mp f with rfl| f
    . rcases d a b w m j with q| p
      . exact ⟨a,bo _ (by simp),q⟩
      . exact ⟨b,bo _ (by simp),p⟩
    . exact ⟨w,bn _ f,j⟩
  . exact absurd c (Nat.not_lt_zero 0)
lemma X5 (D:α->Prop)(v:D goal)(i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b){nu:ℕ}{g:W α}{s:P α}(h:g2 bop uop goal nu g s)(p:s.card=g.length+1):∃ w ∈ s,D w:=by
 induction g generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],v⟩
 | cons z g r =>
  rcases h with ⟨a0,⟨⟨A,c,⟨a,b,_,rfl,t⟩,d,rfl,rfl⟩,f⟩ |
            ⟨_,⟨A,c,⟨a,rfl,_⟩,d,rfl,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun m=>d (bn _ m);have l:=m9 f;rw[bm e] at l;have o:=bx ({a,b}:P α) c;have h1:=cm a {b};simp only[bv] at h1
    have hcard':(insert z c).card=g.length+1:=by
     rw[bm e];simp only[aF] at p;omega
    obtain ⟨w,j,q⟩:=r f hcard';rcases aN.mp j with rfl| j
    . rcases i a b w t q with ha| y
      . exact ⟨a,bo _ (by simp),ha⟩
      . exact ⟨b,bo _ (by simp),y⟩
    . exact ⟨w,bn _ j,q⟩
  . have e:z ∉ c:=fun m=>d (bn _ m);have l:=m9 f;rw[bm e] at l;have o:=bx ({a}:P α) c;simp only[bv,aF] at o p;omega
end Live
section Por
variable (bop:ℕ->ℕ->P ℕ) (uop:ℕ->P ℕ) (goal:ℕ)
def M1 (isU:Y)(ls:ℕ)(s:P ℕ)(z:ℕ)(s':P ℕ):Prop:=∃ A d:P ℕ,V5 bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A∪d/\s'=insert z d
def j4:ℕ->ℕ->W ℕ->P ℕ->Prop
|_,_,[],s=>s={goal}
|nu,ls,z::zs,s=>∃ s',
   (M1 bop uop false ls s z s'/\j4 nu z zs s') \/
   (0 < nu/\M1 bop uop true ls s z s'/\j4 (nu - 1) z zs s')
variable {bop uop goal}
lemma l5 {nu p:ℕ}{j:W ℕ}{s:P ℕ}(h:j4 bop uop goal nu p j s):g2 bop uop goal nu j s:=by
 induction j generalizing nu p s with
 | nil=>exact h
 | cons z j q =>
  rcases h with ⟨o,⟨⟨A,c,g,_,l,m,f⟩,e⟩| ⟨i,⟨A,c,g,_,l,m,f⟩,e⟩⟩
  . exact ⟨o,inl ⟨⟨A,c,g,l,m,f⟩,q e⟩⟩
  . exact ⟨o,inr ⟨i,⟨A,c,g,l,m,f⟩,q e⟩⟩
lemma Ny {nu m:ℕ}{i:W ℕ}{s:P ℕ}(h:j4 bop uop goal nu m i s)(l:s.card=i.length+1):j4 bop uop goal 0 m i s:=by
 induction i generalizing nu m s with
 | nil=>exact h
 | cons z i v =>
  rcases h with ⟨a0,⟨⟨A,c,g,p,d,j,rfl⟩,f⟩| ⟨_,⟨A,c,g,_,d,j,rfl⟩,f⟩⟩
  . have e:z ∉ c:=fun q=>d (j ▸ bn _ q);have o:=m9 (l5 f);rw[bm e] at o;rcases g with ⟨a,b,r,rfl,y⟩;have t:=bx ({a,b}:P ℕ) c;have h1:=cm a {b};simp only[bv] at h1
    have hcard':(insert z c).card=i.length+1:=by
     rw[bm e];rw[j] at l;simp only[aF] at l;omega
    exact ⟨insert z c,inl ⟨⟨{a,b},c,⟨a,b,r,rfl,y⟩,p,d,j,rfl⟩,v f hcard'⟩⟩
  . have e:z ∉ c:=fun q=>d (j ▸ bn _ q);have o:=m9 (l5 f);rw[bm e] at o;rcases g with ⟨a,rfl,_⟩;have t:=bx ({a}:P ℕ) c;rw[j] at l;simp only[bv,aF] at t l;omega
lemma Pc {o m:Y}{s0 s1 s2:P ℕ}{c j:ℕ}(h1:n1 bop uop o s0 c s1)(h2:n1 bop uop m s1 j s2)(b2:¬ M1 bop uop m c s1 j s2):(∃ d2 ⊆ s0,n1 bop uop o d2 c s2)\/(j < c/\∃ sm,n1 bop uop m s0 j sm/\n1 bop uop o sm c s2):=by
 rcases h1 with ⟨A1,r1,b0,i,l,a1⟩;rcases h2 with ⟨A2,r2,a2,g,s,b1⟩;have c2:c≠j:=fun he=>g (a1 ▸ he ▸ bz _ _)
 have v:¬ (c=0\/c ∈ A2\/c < j):=fun hc =>
  b2 ⟨A2,r2,a2,hc,g,s,b1⟩
 have f:c ∉ A2:=fun t=>v (inr (inl t))
 have d1:j < c:=by
  have hle:j<=c:=cp (fun h=>v (inr (inr h)));omega
 have z:c ∈ r2:=by
  have t:c ∈ A2∪r2:=s ▸ a1 ▸ bz _ _;exact (Finset.mem_union.mp t).resolve_left f
 let Q:=r2.erase c;have a0:c ∉ Q:=Finset.notMem_erase c r2;have e:r2=insert c Q:=(BN z).symm;have r:c ∉ r1:=fun t=>i (l ▸ bn _ t)
 have d:r1=A2∪Q:=by
  ext x
  have c1:x ∈ insert c r1<->x ∈ insert c (A2∪Q):=by
   have:insert c r1=A2∪insert c Q:=by rw[<- a1,s,<- e]
   rw[this,Finset.union_insert]
  by_cases hx:x=c
  . subst hx;simp[r,f,a0]
  . simpa[aN,hx] using c1
 by_cases q:j ∈ s0
 . left;have p:j ∉ r1:=fun t=>g (a1 ▸ AM t);have y:j ∈ A1:=(Finset.mem_union.mp (l ▸ q)).resolve_right p;refine ⟨A1∪Q,?_,A1,insert j Q,b0,?_,?_,?_⟩
   . rw[l,d];exact AN cj
   . intro t;exact i (l ▸ (AN (d ▸ cj)) t)
   . ext x;simp only[AX,aN];constructor
     . rintro (h| h)
       . exact inl h
       . exact inr (inr h)
     . rintro (h| rfl| h)
       . exact inl h
       . exact inl y
       . exact inr h
   . rw[b1,e,BS]
 . right
   refine ⟨d1,insert j (A1∪Q),
    ⟨A2,A1∪Q,a2,q,?_,rfl⟩,
    ⟨A1,insert j Q,b0,?_,?_,?_⟩⟩
   . rw[l,d];ext x;simp only[AX];tauto
   . intro t;rcases aN.mp t with he| c3
     . exact c2 he
     . exact i (l ▸ (AN (d ▸ cj)) c3)
   . rw[Finset.union_insert]
   . rw[b1,e,BS]
def J7:W ℕ->W ℕ->Prop
|[],[]=>False
|a::xs,b::ys=>a < b\/(a=b/\J7 xs ys)
|_,_=>False
lemma Nx (c:W ℕ){e d:W ℕ}(h:J7 e d):J7 (c++e) (c++d):=by
 induction c with
 | nil=>exact h
 | cons a c f=>exact inr ⟨rfl,f⟩
lemma Pr:∀ (t:ℕ)(P:W ℕ->Prop),(∃ h,h.length=t/\P h)->∃ h,h.length=t/\P h/\∀ m,m.length=t->P m->¬ J7 m h:=by
 intro t;induction t with
 | zero=>intro P ⟨h,d,y⟩;have hx:h=[]:=AI d;subst hx;exact ⟨[],rfl,y,fun m g _=>by rw[AI g];exact id⟩
 | succ t ih =>
  intro P s
  classical
  have c:∃ a:ℕ,∃ i:W ℕ,i.length=t/\P (a::i):=by
   rcases s with ⟨h,d,y⟩;cases h with
   | nil=>simp at d
   | cons a i=>exact ⟨a,i,succ.inj d,y⟩
  let z:=Nat.find c;have v:∃ i:W ℕ,i.length=t/\P (z::i):=Nat.find_spec c;obtain ⟨q,f,j,e⟩:=ih (fun i=>P (z::i)) v;refine ⟨z::q,by simp[f],j,fun m g p o=>?_⟩
  cases m with
  | nil=>simp at g
  | cons b yt =>
   rcases o with r| ⟨rfl,l⟩
   . exact Nat.find_min c r ⟨yt,succ.inj g,p⟩
   . exact e yt (succ.inj g) p l
def p4 (bop:ℕ->ℕ->P ℕ)(uop:ℕ->P ℕ):ℕ->W ℕ->P ℕ->P ℕ->Prop
|un,[],s0,s=>un=0/\s=s0
|un,z::zs,s0,s=>∃ sm,
   (n1 bop uop false s0 z sm/\p4 bop uop un zs sm s) \/
   (0 < un/\n1 bop uop true s0 z sm/\p4 bop uop (un - 1) zs sm s)
lemma Oj {d e:ℕ}{p q:W ℕ}{f l j:P ℕ}(r:p4 bop uop d p f l)(s:p4 bop uop e q l j):p4 bop uop (d+e) (p++q) f j:=by
 induction p generalizing d f with
 | nil=>rcases r with ⟨rfl,rfl⟩;simpa using s
 | cons z p m =>
  rcases r with ⟨i,⟨g,c⟩| ⟨o,g,c⟩⟩
  . exact ⟨i,inl ⟨g,m c⟩⟩
  . have h:(d - 1)+e=(d+e) - 1:=by omega
    exact ⟨i,inr ⟨by omega,g,h ▸ m c⟩⟩
lemma Pd {un:ℕ}{c:Y}{p:W ℕ}{f e d:P ℕ}{z:ℕ}(h:p4 bop uop un p f e)(g:n1 bop uop c e z d):p4 bop uop (un+c.toNat) (p++[z]) f d:=by
 apply Oj h;cases c with
 | false=>exact ⟨d,inl ⟨g,rfl,rfl⟩⟩
 | true=>exact ⟨d,inr ⟨Nat.zero_lt_one,g,rfl,rfl⟩⟩
lemma Nl {d e:ℕ}{p q:W ℕ}{f j:P ℕ}(o:p4 bop uop d p f j)(r:g2 bop uop goal e q j):g2 bop uop goal (d+e) (p++q) f:=by
 induction p generalizing d f with
 | nil=>rcases o with ⟨rfl,rfl⟩;simpa using r
 | cons z p l =>
  rcases o with ⟨i,⟨g,c⟩| ⟨m,g,c⟩⟩
  . exact ⟨i,inl ⟨g,l c⟩⟩
  . have h:(d - 1)+e=(d+e) - 1:=by omega
    exact ⟨i,inr ⟨by omega,g,h ▸ l c⟩⟩
lemma Nu {un:ℕ}{p:W ℕ}{f r s:P ℕ}(m:r ⊆ f)(h:p4 bop uop un p r s):k4 bop uop p.length un f s:=by
 have go:∀ (p:W ℕ)(u d c:ℕ)(o l:P ℕ),
   k4 bop uop u d f o->p4 bop uop c p o l ->
   k4 bop uop (u+p.length) (d+c) f l:=by
  intro p;induction p with
  | nil=>intro u d c o l q g;rcases g with ⟨rfl,rfl⟩;simpa using q
  | cons z p y =>
   intro u d c o l q g;rcases g with ⟨v,⟨j,i⟩| ⟨a0,j,i⟩⟩
   . have hr':=Ev q j;have e:=y (u+1) d c v l (by simpa using hr') i;simpa[aF,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
   . have hr':=Ev q j;have e:=y (u+1) (d+1) (c - 1) v l (by simpa using hr') i;have t:(d+1)+(c - 1)=d+c:=by omega
     rw[t] at e;simpa[aF,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
 simpa using go p 0 0 un r s m h
lemma Np:∀ (L:W ℕ)(un:ℕ)(o:ℕ)(e s:P ℕ),p4 bop uop un (L++[o]) e s->∃ (f:Y)(c:ℕ)(d:P ℕ),c+f.toNat=un/\p4 bop uop c L e d/\n1 bop uop f d o s:=by
 intro L;induction L with
 | nil =>
  intro un o e s t;simp only[ci] at t;rcases t with ⟨p,⟨m,rfl,rfl⟩| ⟨r,m,h0,rfl⟩⟩
  . exact ⟨false,0,e,rfl,⟨rfl,rfl⟩,m⟩
  . exact ⟨true,0,e,by simp only[BM];omega,⟨rfl,rfl⟩,m⟩
 | cons u us q =>
  intro un o e s t;rcases t with ⟨p,⟨l,g⟩| ⟨r,l,g⟩⟩
  . obtain ⟨f,c,d,i,h,j⟩:=q un o p s g;exact ⟨f,c,d,i,⟨p,inl ⟨l,h⟩⟩,j⟩
  . obtain ⟨f,c,d,i,h,j⟩:=q (un - 1) o p s g;exact ⟨f,c+1,d,by omega,⟨p,inr ⟨AH _,l,by simpa using h⟩⟩,j⟩
lemma Oh {o t:ℕ}{d3 s0:P ℕ}{g:W ℕ}(p0:s0 ⊆ d3)(c1:∀ zs,zs.length < t->∀ s ⊆ d3,¬ g2 bop uop goal o zs s)(b2:∀ ys,ys.length=t->(∃ l3 ⊆ d3,g2 bop uop goal o ys l3)->¬ J7 ys g):∀ (l:W ℕ)(m:W ℕ)(h f:ℕ)(s:P ℕ),h+f<=o->m++l=g->g.length=t->p4 bop uop h m s0 s->g2 bop uop goal f l s->j4 bop uop goal f (m.getLastD 0) l s:=by
 intro l;induction l with
 | nil=>intro m h f s _ _ _ _ h4;exact h4
 | cons z2 l ih =>
  intro m h f s u1 j a1 b0 h4
  have y:∀ (p:Y)(i:ℕ)(c:P ℕ),
    p.toNat+i<=f ->
    n1 bop uop p s z2 c ->
    g2 bop uop goal i l c ->
    M1 bop uop p (m.getLastD 0) s z2 c /\
    j4 bop uop goal i z2 l c:=by
   intro p i c u2 r e
   have k1:M1 bop uop p (m.getLastD 0) s z2 c:=by
    cases h2:m.reverse with
    | nil=>have hp:m=[]:=List.reverse_eq_nil_iff.mp h2;subst hp;rcases r with ⟨A,m0,s2,hz,hs,s1⟩;exact ⟨A,m0,s2,inl rfl,hz,hs,s1⟩
    | cons z1 d =>
     have hp:m=d.reverse++[z1]:=by
      have:=congrArg List.reverse h2;simpa using this
     have l0:m.getLastD 0=z1:=by rw[hp];simp
     rw[l0];by_contra p2
     obtain ⟨v,e1,e2,r2,a0,o0⟩ :=
      Np d.reverse h z1 s0 s (hp ▸ b0)
     rcases Pc o0 r p2 with ⟨l3,e4,q⟩| ⟨t2,sm,d1,c3⟩
     . have k0:k4 bop uop d.reverse.length e1 d3 l3 :=
        X0 (Nu p0 a0) e4
       have a2:g2 bop uop goal (v.toNat+i) (z1::l) l3:=by
        cases v with
        | false=>exact ⟨c,inl ⟨q,by simpa using e⟩⟩
        | true=>exact ⟨c,inr ⟨by simp only[BM];omega,q,by simpa using e⟩⟩
       have l1:i1 bop uop goal (1+l.length) (v.toNat+i) l3:=by
        simpa[Nat.add_comm] using Eo a2
       have h0:i1 bop uop goal (d.reverse.length+(1+l.length)) o d3 :=
        D7 (Fs k0 l1) (by omega)
       obtain ⟨l2,m1,r1,o1,h3⟩:=Fo h0
       have k3:l2.length < t:=by
        rw[<- j,hp] at a1;simp only[length_append,aF,length_nil] at a1;omega
       exact c1 l2 k3 r1 o1 h3
     . let ys:=d.reverse++(z2::z1::l)
       have b1:g2 bop uop goal (p.toNat+(v.toNat+i)) (z2::z1::l) e2:=by
        have h1:g2 bop uop goal (v.toNat+i) (z1::l) sm:=by
         cases v with
         | false=>exact ⟨c,inl ⟨c3,by simpa using e⟩⟩
         | true=>exact ⟨c,inr ⟨by simp only[BM];omega,c3,by simpa using e⟩⟩
        cases p with
        | false=>exact ⟨sm,inl ⟨d1,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[BM];omega,d1,by simpa using h1⟩⟩
       have e3:g2 bop uop goal o ys s0 :=
        Ew (Nl a0 b1) (by omega)
       have d2:ys.length=t:=by
        rw[<- j,hp] at a1;simp only[ys,length_append,aF,length_nil] at a1 ⊢;omega
       have r0:J7 ys g:=by
        have t3:g=d.reverse++(z1::z2::l):=by rw[<- j,hp];simp
        rw[t3];exact Nx d.reverse (inl t2)
       exact b2 ys d2 ⟨s0,p0,e3⟩ r0
   have hreach':p4 bop uop (h+p.toNat) (m++[z2]) s0 c:=Pd b0 r;have heq':(m++[z2])++l=g:=by simpa[ax] using j
   have hlast':(m++[z2]).getLastD 0=z2:=by simp
   have z:=ih (m++[z2]) (h+p.toNat) i c (by omega) heq' a1 hreach' e;rw[hlast'] at z;exact ⟨k1,z⟩
  rcases h4 with ⟨c,⟨r,e⟩| ⟨p1,r,e⟩⟩
  . obtain ⟨k2,c2⟩:=y false f c (by simp) r e;exact ⟨c,inl ⟨k2,c2⟩⟩
  . obtain ⟨k2,c2⟩:=y true (f - 1) c (by simp;omega) r e;exact ⟨c,inr ⟨p1,k2,c2⟩⟩
lemma Fp {k nu:ℕ}{g:P ℕ}(h:i1 bop uop goal k nu g):∃ d:W ℕ,d.length<=k/\∃ s ⊆ g,j4 bop uop goal nu 0 d s:=by
 classical
 obtain ⟨m,v,s0,q,l⟩:=Fo h
 have j:∃ t:ℕ,∃ d:W ℕ,d.length=t/\∃ s ⊆ g,g2 bop uop goal nu d s :=
  ⟨m.length,m,rfl,s0,q,l⟩
 let t:=Nat.find j;have p:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,q,l⟩) v;have i:∃ d:W ℕ,d.length=t/\∃ s ⊆ g,g2 bop uop goal nu d s:=Nat.find_spec j
 have e:∀ d,d.length < t->∀ s ⊆ g,¬ g2 bop uop goal nu d s:=by
  intro d z s y o;exact Nat.find_min j z ⟨d,rfl,s,y,o⟩
 obtain ⟨d,c,⟨s,y,o⟩,f⟩ :=
  Pr t (fun xs=>∃ s ⊆ g,g2 bop uop goal nu xs s) i
 refine ⟨d,c ▸ p,s,y,?_⟩;have r:=Oh y e f d [] 0 nu s (by omega) rfl c ⟨rfl,rfl⟩ o;simpa using r
end Por
section Lists
lemma Rp {β:Type}(L:W β)(f:β->Y)(c:ℕ)(e:(L.take c).all f=true) (d:(L.drop c).all f=true):L.all f=true:=by rw[<- List.take_append_drop c L,all_append,e,d];rfl
lemma Sa {β:Type}(L:W β)(f:β->Y)(s c:ℕ)(d:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true):(L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,d,h2'];rfl
lemma q1q {β:Type}{L:W β}{f:β->Y}{c:ℕ}(e:(L.take c).all f=true) (d:(L.drop c).all f=true):L.all f=true :=
 Rp L f c e d
lemma q1r {β:Type}{L:W β}{f:β->Y}{s c:ℕ}(e:((L.drop s).take c).all f=true) (d:(L.drop (s+c)).all f=true):(L.drop s).all f=true :=
 Sa L f s c e d
lemma e6 {α:Type}{P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma Rq {α:Type}{P:α->Prop}{a:α}{l:W α}(d:P a)(c:∀ x ∈ l,P x):∀ x ∈ a::l,P x:=fun _ h=>(aw.mp h).elim (fun e=>e ▸ d) (c _)
lemma Q2 {α:Type}{f:α->ℕ}{goal:ℕ}{c:W α}(g:(c.map f).Nodup) (e:(c.map f).toFinset={goal}):∃ a,c=[a]/\f a=goal:=by
 have d:=br g;rw[e] at d;cases c with
 | nil=>simp at d
 | cons w c =>
  cases c with
  | nil=>exact ⟨w,rfl,by simpa using e⟩
  | cons=>simp at d
lemma Rx {α:Type}{a b:α}{f:W α}(m:a ∈ f)(j:b ∈ f)(l:a≠b):∃ g d c,f=g++(a::(d++(b::c)))\/f=g++(b::(d++(a::c))):=by
 induction f with
 | nil=>simp at m
 | cons x xs o =>
  simp only[aw] at m j;rcases m with rfl| i
  . rcases j with rfl| e
    . exact absurd rfl l
    . obtain ⟨d,c,rfl⟩:=BC e;exact ⟨[],d,c,inl rfl⟩
  . rcases j with rfl| e
    . obtain ⟨d,c,rfl⟩:=BC i;exact ⟨[],d,c,inr rfl⟩
    . obtain ⟨g,d,c,h| h⟩:=o i e
      . exact ⟨x::g,d,c,inl (by simp[h])⟩
      . exact ⟨x::g,d,c,inr (by simp[h])⟩
end Lists
section BitPacked
lemma g7 (a b:ℕ):land a b=a&&&b:=rfl
lemma g3 (a b:ℕ):lor a b=a|||b:=rfl
lemma q1 (a b:ℕ):xor a b=a^^^b:=rfl
lemma k5 {α:Type}(f t:α)(c:Y):(AA (motive:=fun _=>α) f t c)=if c=true then t else f:=by cases c<;>rfl
def c5 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma R4 (x l:ℕ):c5 x l=(x/64^l) % 64:=by
 unfold c5;have d:(63:ℕ)=2^6 - 1:=by decide
 have c:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[Nat.shiftRight_eq_div_pow,d,AO,c]
lemma n4 (x:ℕ):c5 x 0=x % 64:=by rw[R4];simp
lemma n3 (x l:ℕ):c5 x (l+1)=c5 (x/64) l:=by rw[R4,R4,Nat.div_div_eq_div_mul,cf,cg]
lemma v5 (x y l:ℕ):c5 (x&&&y) l=c5 x l&&&c5 y l:=by unfold c5;apply ao;intro r;simp only[al,BD];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma t7 (x y l:ℕ):c5 (x|||y) l=c5 x l|||c5 y l:=by unfold c5;apply ao;intro r;simp only[al,an,BD];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma X2:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,c5 x l+c5 y l < 64)->x+y < 64^L/\∀ l < L,c5 (x+y) l=c5 x l+c5 y l:=by
 intro L;induction L with
 | zero =>
  intro x y o j _;have m:x=0:=by simp at o;omega
  have i:y=0:=by simp at j;omega
  subst m i;exact ⟨by decide,fun l h=>by omega⟩
 | succ L q =>
  intro x y o j c;have hx':x/64 < 64^L:=cd (by simpa[cf,cg] using o);have hy':y/64 < 64^L:=cd (by simpa[cf,cg] using j);have h0:x % 64+y % 64 < 64:=by simpa[n4] using c 0 (AH L)
  have d:∀ l < L,c5 (x/64) l+c5 (y/64) l < 64:=fun l h=>by
   simpa[n3] using c (l+1) (AY h)
  obtain ⟨p,e⟩:=q (x/64) (y/64) hx' hy' d;have g:(x+y)/64=x/64+y/64:=by omega
  have f:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l h=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[cf,cg]
    omega
  . cases l with
    | zero=>rw[n4,n4,n4,f]
    | succ l=>rw[n3,n3,n3,g];exact e l (ct h)
lemma l4:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,c5 y l<=c5 x l)->x - y < 64^L/\∀ l < L,c5 (x - y) l=c5 x l - c5 y l:=by
 intro L;induction L with
 | zero =>
  intro x y m q _;have r:x=0:=by simp at m;omega
  have p:y=0:=by simp at q;omega
  subst r p;exact ⟨by decide,fun l e=>by omega⟩
 | succ L ih =>
  intro x y m q g;have hx':x/64 < 64^L:=cd (by simpa[cf,cg] using m);have hy':y/64 < 64^L:=cd (by simpa[cf,cg] using q);have h0:y % 64<=x % 64:=by simpa[n4] using g 0 (AH L)
  have c:∀ l < L,c5 (y/64) l<=c5 (x/64) l:=fun l e=>by
   simpa[n3] using g (l+1) (AY e)
  obtain ⟨z,d⟩:=ih (x/64) (y/64) hx' hy' c
  have i:y/64<=x/64:=by
   by_contra n;have s:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,c5 b l<=c5 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b v t _;simp at v t;omega
    | succ k o =>
     intro a b v t h;have ha':a/64 < 64^k:=cd (by simpa[cf,cg] using v);have hb':b/64 < 64^k:=cd (by simpa[cf,cg] using t);have hhd:b % 64<=a % 64:=by simpa[n4] using h 0 (AH k)
     have htl:=o (a/64) (b/64) ha' hb' (fun l e=>by simpa[n3] using h (l+1) (AY e))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' c) (Nat.not_le_of_gt s)
  have j:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) m,fun l e=>?_⟩;cases l with
  | zero=>rw[n4,n4,n4,f]
  | succ l=>rw[n3,n3,n3,j];exact d l (ct e)
def g8:ℕ->ℕ
|0=>0
|L+1=>32+64*g8 L
def i6 (K:ℕ):W (ℕ×ℕ)->ℕ
|[]=>0
|(_,lb)::rest=>(32+K - lb)+64*i6 K rest
lemma x7:∀ (L x:ℕ),x < 64^L->(x&&&g8 L=g8 L<->∀ l < L,32<=c5 x l):=by
 intro L;induction L with
 | zero =>
  intro x j;have i:x=0:=by simp at j;omega
  subst i;simp[g8]
 | succ L s =>
  intro x j;have hx':x/64 < 64^L:=cd (by simpa[cf,cg] using j)
  have d:∀ a b:ℕ,(a&&&b=b)<->(a % 64&&&b % 64=b % 64/\(a/64)&&&(b/64)=b/64):=by
   intro a b;constructor
   . intro h;constructor
     . apply ao;intro r;have c:(64:ℕ)=2^6:=by decide
       rw[al,c,AP,AP];by_cases g:r < 6
       . simp only[g,decide_true,ai];rw[<- al,h]
       . simp[g]
     . apply ao;intro r;have c:(64:ℕ)=2^6:=by decide
       rw[al,c,AQ,AQ,<- al,h]
   . rintro ⟨o,q⟩;apply ao;intro r;by_cases g:r < 6
     . have c:(64:ℕ)=2^6:=by decide
       have f:=congrArg (fun n=>n.testBit r) o;rw[al,c,AP,AP] at f;simp only[g,decide_true,ai] at f;rw[al];exact f
     . have c:(64:ℕ)=2^6:=by decide
       have hr':r=(r - 6)+6:=by omega
       have f:=congrArg (fun n=>n.testBit (r - 6)) q;rw[al,c,AQ,AQ] at f;rw[hr',al];exact f
  rw[d];unfold g8;have t:(32+64*g8 L) % 64=32:=by omega
  have y:(32+64*g8 L)/64=g8 L:=by omega
  rw[t,y,s (x/64) hx'];have e:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw[e (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨z,m⟩ l p;cases l with
    | zero=>rw[n4];exact z
    | succ l=>rw[n3];exact m l (ct p)
  . intro h;exact ⟨by simpa[n4] using h 0 (AH L),
     fun l p=>by simpa[n3] using h (l+1) (AY p)⟩
lemma L4 (K:ℕ)(c:W (ℕ×ℕ)) (hK:K<=30) (g:∀ p ∈ c,1<=p.2/\p.2<=19+K):i6 K c < 64^c.length/\∀ l < c.length,c5 (i6 K c) l=32+K - (c.getD l (0,0)).2:=by
 induction c with
 | nil=>exact ⟨by simp[i6],fun l h=>by simp at h⟩
 | cons p d j =>
  have hp:=g p (by simp);obtain ⟨hlt,e⟩:=j (fun q m=>g q (ca _ m));have i:32+K - p.2 < 64:=by omega
  unfold i6;refine ⟨?_,fun l h=>?_⟩
  . simp only[aF,cf,cg];omega
  . cases l with
    | zero=>rw[n4];simp only[AZ];omega
    | succ l =>
     rw[n3];have f:((32+K - p.2)+64*i6 K d)/64=i6 K d:=by omega
     rw[f];simpa[BA] using e l (ct h)
lemma r7 {x y L:ℕ}(c:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left c
lemma Aj {u v:ℕ}(hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by rcases (by omega:u=0\/u=1) with rfl| rfl<;>rcases (by omega:v=0\/v=1) with rfl| rfl<;>decide
lemma R6 {u v:ℕ}(hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by rcases (by omega:u=0\/u=1) with rfl| rfl<;>rcases (by omega:v=0\/v=1) with rfl| rfl<;>decide
lemma Qa {x y:ℕ}(hx:x<=1) (hy:y<=1):(x=0/\y=0->(x&&&y)=0/\x+y=0)/\(x=1\/y=1->x+y=(x&&&y)+1):=by rcases (by omega:x=0\/x=1) with rfl| rfl<;>rcases (by omega:y=0\/y=1) with rfl| rfl<;>decide
lemma Op {f e d c:ℕ}(h1:f<=1) (h2:e<=1) (h3:d<=1) (h4:c<=1):((f|||e)&&&(d|||c))<=((f|||d)|||(e&&&c)):=by
 rcases (by omega:f=0\/f=1) with rfl| rfl<;>rcases (by omega:e=0\/e=1) with rfl| rfl <;>
 rcases (by omega:d=0\/d=1) with rfl| rfl<;>rcases (by omega:c=0\/c=1) with rfl| rfl<;>decide
lemma Pe {f e d c:ℕ}(h1:f<=1) (h2:e<=1) (h3:d<=1) (h4:c<=1):((f|||e)&&&(d|||c))<=((f&&&d)|||(e|||c)):=by
 rcases (by omega:f=0\/f=1) with rfl| rfl<;>rcases (by omega:e=0\/e=1) with rfl| rfl <;>
 rcases (by omega:d=0\/d=1) with rfl| rfl<;>rcases (by omega:c=0\/c=1) with rfl| rfl<;>decide
lemma Qb {u v x y:ℕ}(h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl| rfl<;>rcases (by omega:v=0\/v=1) with rfl| rfl <;>
 rcases (by omega:x=0\/x=1) with rfl| rfl<;>rcases (by omega:y=0\/y=1) with rfl| rfl<;>decide
lemma Qe {u v x y:ℕ}(h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl| rfl<;>rcases (by omega:v=0\/v=1) with rfl| rfl <;>
 rcases (by omega:x=0\/x=1) with rfl| rfl<;>rcases (by omega:y=0\/y=1) with rfl| rfl<;>decide
lemma q3 {x y L:ℕ}(e:x < 64^L)(d:y < 64^L):x|||y < 64^L:=by
 have c:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[c] at e d ⊢;exact Nat.or_lt_two_pow e d
def n8:ℕ->ℕ
|0=>0
|n+1=>1+64*n8 n
lemma En (L l:ℕ)(e:l < L):c5 (n8 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L d =>
  unfold n8;cases l with
  | zero=>rw[n4];omega
  | succ l =>
   rw[n3];have c:(1+64*n8 L)/64=n8 L:=by omega
   rw[c];exact d l (ct e)
lemma No (L:ℕ):g8 L=32*n8 L:=by
 induction L with
 | zero=>rfl
 | succ L c=>unfold g8 n8;rw[c];omega
lemma Ow (L:ℕ):shiftRight (g8 L) 5=n8 L:=by
 change (g8 L)>>>5=n8 L;rw[Nat.shiftRight_eq_div_pow,No];have c:(2:ℕ)^5=32:=by decide
 rw[c,Nat.mul_div_cancel_left _ (by decide)]
lemma Gr (x y l:ℕ):c5 (x^^^y) l=c5 x l^^^c5 y l:=by unfold c5;apply ao;intro r;simp only[al,aq,BD];cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Oq:∀ (L x y:ℕ),x < 64^L->y < 64^L->(∀ l < L,c5 x l=c5 y l)->x=y:=by
 intro L;induction L with
 | zero=>intro x y e d _;simp at e d;omega
 | succ L g =>
  intro x y e d c;have hx':x/64 < 64^L:=cd (by simpa[cf,cg] using e);have hy':y/64 < 64^L:=cd (by simpa[cf,cg] using d);have h0:x % 64=y % 64:=by simpa[n4] using c 0 (AH L)
  have f:x/64=y/64:=g (x/64) (y/64) hx' hy' (fun l h=>by
   simpa[n3] using c (l+1) (AY h))
  omega
lemma Qf {e g c f:ℕ}(o:e<=1) (m:g<=1) (l:c<=1) (j:f<=1) (i:¬(e=1/\g=1)) (h:¬(c=1/\f=1)):let d:=(e&&&(1^^^(c|||f)))|||(c&&&(1^^^(e|||g)))
  d<=1/\d+((e|||g)&&&(c|||f))=(e|||c)|||(g&&&f):=by
 rcases cs.mp o with rfl| rfl <;>
 rcases cs.mp m with rfl| rfl <;>
 rcases cs.mp l with rfl| rfl <;>
 rcases cs.mp j with rfl| rfl <;>
 first| exact rf (i ⟨rfl,rfl⟩)| exact rf (h ⟨rfl,rfl⟩)| decide
lemma Qq {g e f c:ℕ}(o:g<=1) (m:e<=1) (l:f<=1) (j:c<=1) (i:¬(g=1/\e=1)) (h:¬(f=1/\c=1)):let d:=(e&&&(1^^^(f|||c)))|||(c&&&(1^^^(g|||e)))
  d<=1/\d+((g|||e)&&&(f|||c))=(g&&&f)|||(e|||c):=by
 rcases cs.mp o with rfl| rfl <;>
 rcases cs.mp m with rfl| rfl <;>
 rcases cs.mp l with rfl| rfl <;>
 rcases cs.mp j with rfl| rfl <;>
 first| exact rf (i ⟨rfl,rfl⟩)| exact rf (h ⟨rfl,rfl⟩)| decide
lemma Q7 (a b:ℕ):a<=a|||b:=by
 have i:∀ k x y:ℕ,x < 2^k->y < 2^k->(x|||y)=x+(y&&&(x^^^(x|||y))):=by
  intro k;induction k with
  | zero=>intro x y e d;simp at e d;subst e d;rfl
  | succ k g =>
   intro x y e d;have hx':x/2 < 2^k:=cd (by simpa[cf,cg] using e);have hy':y/2 < 2^k:=cd (by simpa[cf,cg] using d);have hih:=g (x/2) (y/2) hx' hy'
   have hd1:(x|||y)/2=(x/2)|||(y/2):=by
    apply ao;intro r;simp only[Nat.testBit_div_two,an]
   have hd2:(y&&&(x^^^(x|||y)))/2=(y/2)&&&((x/2)^^^((x/2)|||(y/2))):=by
    apply ao;intro r;simp only[Nat.testBit_div_two,al,aq,an]
   have f:∀ n:ℕ,n % 2=(n.testBit 0).toNat:=by
    intro n;rw[Nat.testBit_zero];rcases Nat.mod_two_eq_zero_or_one n with h| h<;>simp[h]
   have hm:(x|||y) % 2=x % 2+(y&&&(x^^^(x|||y))) % 2:=by
    rw[f,f,f,an,al,aq,an];cases x.testBit 0<;>cases y.testBit 0<;>decide
   omega
 have c:max a b < 2^(max a b+1) :=
  Nat.lt_trans (Nat.lt_succ_self (max a b)) (Nat.lt_two_pow_self)
 have h:=i (max a b+1) a b
  (lt_of_le_of_lt (le_max_left a b) c)
  (lt_of_le_of_lt (le_max_right a b) c)
 omega
lemma G6 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply ao;intro r;simp only[an,al];cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact Q7 (a&&&b) a
lemma X6 (a b:ℕ):a&&&b<=b:=by rw[bf];exact G6 b a
lemma Aa {a b:ℕ}(h:∀ r,a.testBit r=true->b.testBit r=true):a<=b:=by
 have c:a|||b=b:=by
  apply ao;intro r;rw[an];cases d:a.testBit r
  . simp
  . simp[h r d]
 rw[<- c];exact Q7 a b
end BitPacked
section MaskOps
def d9 (M a b:ℕ):P ℕ:=({a&&&b,a|||b}:P ℕ).filter (fun z=>z≠0/\z≠M)
def e8 (M a:ℕ):P ℕ:=({M^^^a}:P ℕ).filter (fun z=>z≠0/\z≠M)
def g9 (M:ℕ)(av:P ℕ)(x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Rs (M a b:ℕ):d9 M a b=d9 M b a:=by simp[d9,bf,bd,Finset.pair_comm]
lemma y4 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by apply ao;intro r;simp only[al];cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma C0 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by apply ao;intro r;simp only[al,an];cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma H4 {M c:ℕ}(d:c&&&M=c) (a:ℕ):(M^^^a)&&&c=c^^^(a&&&c):=by apply ao;intro r;have e:=congrArg (fun n=>n.testBit r) d;simp only[al,aq] at e ⊢;revert e;cases c.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma M2 {M x:ℕ}(h:x&&&M=x):x|||M=M:=by apply ao;intro r;have c:=congrArg (fun n=>n.testBit r) h;simp only[al,an] at c ⊢;revert c;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Fh {M c:ℕ}(o:P ℕ){a b z:ℕ}(r:g9 c o (a&&&c)) (p:g9 c o (b&&&c)) (q:z ∈ d9 M a b):g9 c o (z&&&c)\/(∃ t ∈ o,∃ s ∈ o,t≠s/\(z&&&c) ∈ d9 c t s):=by
 simp only[d9,ba,aN,bb] at q;by_cases l:z&&&c=0
 . exact inl (inl l)
 . by_cases f:z&&&c=c
   . exact inl (inr (inl f))
   . rcases q.1 with rfl| rfl
     . rw[y4] at l f ⊢;rcases r with j| i| e
       . simp[j] at l
       . left;rw[i,bf,y4];simpa[ce] using p
       . rcases p with h| g| d
         . simp[h] at l
         . left;rw[g,be,ce];exact inr (inr e)
         . by_cases m:a&&&c=b&&&c
           . left;rw[m,ce];exact inr (inr d)
           . exact inr ⟨a&&&c,e,b&&&c,d,m,
              ba.mpr ⟨by simp,l,f⟩⟩
     . rw[C0] at l f ⊢;rcases r with j| i| e
       . left;rw[j,BW];exact p
       . rw[i,bd,M2 (by rw[be,ce])] at f;exact absurd rfl f
       . rcases p with h| g| d
         . left;rw[h,cl];exact inr (inr e)
         . rw[g,M2 (by rw[be,ce])] at f;exact absurd rfl f
         . by_cases m:a&&&c=b&&&c
           . left;rw[m,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&c,e,b&&&c,d,m,
              ba.mpr ⟨by simp,l,f⟩⟩
lemma Fi {M c:ℕ}(d:c&&&M=c) (h:P ℕ){a z:ℕ}(m:g9 c h (a&&&c)) (i:z ∈ e8 M a):g9 c h (z&&&c)\/(∃ o ∈ h,(z&&&c) ∈ e8 c o):=by
 simp only[e8,ba,bb] at i;rcases i with ⟨rfl,_⟩;rw[H4 d];rcases m with g| f| e
 . left;right;left;simp[g]
 . left;left;simp[f]
 . by_cases l:c^^^(a&&&c)=0
   . exact inl (inl l)
   . by_cases j:c^^^(a&&&c)=c
     . exact inl (inr (inl j))
     . exact inr ⟨a&&&c,e,ba.mpr ⟨cu _,l,j⟩⟩
def f9 (M' w:ℕ):Y:=decide (w&&&M'=0\/w&&&M'=M')
lemma y3 (c w:ℕ):f9 c w=true<->(w&&&c=0\/w&&&c=c):=by unfold f9;simp
lemma Z1 {d x y:ℕ}{c:P ℕ}(h:g9 d c y):g9 d (insert x c) y :=
 h.elim inl (fun f=>inr (f.elim inl (fun e=>inr (AM e))))
lemma Q4 {c a b z:ℕ}{h:P ℕ}(d:f9 c a=true) (e:g9 c h (b&&&c)) (i:z=a&&&b\/z=a|||b):g9 c h (z&&&c):=by
 rcases (y3 c a).mp d with g| f<;>rcases i with rfl| rfl
 . rw[y4,g];exact inl (by simp)
 . rw[C0,g,BW];exact e
 . rw[y4,f,bf,be,ce];exact e
 . rw[C0,f,bd,M2 (by rw[be,ce])];exact inr (inl rfl)
lemma Eh {M d f:ℕ}(c3:d&&&M=d) (h3:f&&&d≠0)(e4:f&&&d≠d):∀ (zs:W ℕ)(nu:ℕ)(s:P ℕ)(t:P ℕ),g2 (d9 M) (e8 M) f nu zs s->(∀ w ∈ s,g9 d t (w&&&d))->∃ m,m+(s.filter (fun w=>f9 d w=true)).card<=zs.length/\i1 (d9 d) (e8 d) (f&&&d) m nu t:=by
 intro zs;induction zs with
 | nil =>
  intro nu s t c2 p;change s={f} at c2;subst c2;have k3:f9 d f=false:=by cases h:f9 d f;rfl;exact ((y3 d f).mp h).elim (absurd · h3) (absurd · e4)
  have l0:({f}:P ℕ).filter (fun w=>f9 d w=true)=∅:=by ext x;simp only[ba,bb,BO,iff_false,not_and];rintro rfl;simp[k3]
  exact ⟨0,by simp[l0],(p f (cu _)).elim (absurd · h3) (fun h=>h.elim (absurd · e4) id)⟩
 | cons z zs ih =>
  intro nu s t c2 p
  have d1:∀ {c:P ℕ},(∀ w ∈ c,g9 d t (w&&&d))->∀ w ∈ insert z c,g9 d (insert (z&&&d) t) (w&&&d):=fun hr w hw =>
   (aN.mp hw).elim (fun he=>he ▸ inr (inr (bz _ _))) (fun k1=>Z1 (hr w k1))
  rcases c2 with ⟨l3,⟨⟨A,c,⟨a,b,hab,rfl,hz⟩,b0,hs,rfl⟩,a0⟩| ⟨h4,⟨A,c,⟨a,rfl,hz⟩,b0,hs,rfl⟩,a0⟩⟩
  . have d2:z ∉ c:=fun hm=>b0 (hs ▸ bn _ hm);have e:∀ w ∈ c,g9 d t (w&&&d):=fun w hw=>p w (hs ▸ bn _ hw);have o:=p a (hs ▸ bo _ (by simp));have a1:=p b (hs ▸ bo _ (by simp))
    have g:(s.filter (fun w=>f9 d w=true)).card <= (c.filter (fun w=>f9 d w=true)).card+(if f9 d a=true then 1 else 0)+(if f9 d b=true then 1 else 0):=by
     rw[hs,Finset.filter_union];have hu:=bx (({a,b}:P ℕ).filter (fun w=>f9 d w=true)) (c.filter (fun w=>f9 d w=true))
     have k2:(({a,b}:P ℕ).filter (fun w=>f9 d w=true)).card <= (if f9 d a=true then 1 else 0)+(if f9 d b=true then 1 else 0):=by
      rw[AV,Finset.filter_singleton];split_ifs;exact le_trans (cm _ _) (by simp);all_goals simp
     omega
    have hcard_s':((insert z c).filter (fun w=>f9 d w=true)).card=(c.filter (fun w=>f9 d w=true)).card+(if f9 d z=true then 1 else 0):=by
     rw[AV];split_ifs with hf;exact bm (fun hm=>d2 (ba.mp hm).1);simp
    have d3:z=a&&&b\/z=a|||b:=by simpa[d9] using (ba.mp hz).1
    have v:f9 d a=true->f9 d b=true->f9 d z=true:=fun j l=>by
     rw[y3] at j l ⊢;rcases d3 with rfl| rfl
     . rw[y4];rcases j with h1| h1<;>rcases l with h2| h2<;>simp[h1,h2]
     . rw[C0];rcases j with h1| h1<;>rcases l with h2| h2<;>simp[h1,h2]
    by_cases y:f9 d a=true\/f9 d b=true\/f9 d z=true
    . have i:g9 d t (z&&&d):=by
       rcases y with j| l| b2
       . exact Q4 j a1 d3
       . exact Q4 l o (d3.elim (fun h=>inl (by rw[h,bf])) (fun h=>inr (by rw[h,bd])))
       . exact ((y3 d z).mp b2).elim inl (inr ∘ inl)
      obtain ⟨a2,b1,r⟩:=ih nu (insert z c) t a0 (fun w hw=>(aN.mp hw).elim (fun he=>he ▸ i) (e w));refine ⟨a2,?_,r⟩;simp only[aF];cases j:f9 d a<;>cases l:f9 d b
      . simp only[j,l,ac,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ac,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ac,↓reduceIte] at g hcard_s';omega
      . have b2:=v j l;simp only[j,l,b2,↓reduceIte] at g hcard_s';omega
    . push Not at y;obtain ⟨j,l,b2⟩:=y
      simp only[cw.mpr j,cw.mpr l,cw.mpr b2,ac,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Fh t o a1 hz with i| ⟨l1,e2,l2,r,k0,e1⟩
      . obtain ⟨a2,b1,c1⟩:=ih nu (insert z c) t a0 (fun w hw=>(aN.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[aF];omega,c1⟩
      . obtain ⟨a2,b1,c1⟩:=ih nu (insert z c) (insert (z&&&d) t) a0 (d1 e);exact ⟨a2+1,by simp only[aF];omega,inr (inl ⟨l1,e2,l2,r,k0,z&&&d,e1,c1⟩)⟩
  . have d2:z ∉ c:=fun hm=>b0 (hs ▸ bn _ hm);have e:∀ w ∈ c,g9 d t (w&&&d):=fun w hw=>p w (hs ▸ bn _ hw);have o:=p a (hs ▸ bo _ (by simp));have e3:z=M^^^a:=bb.mp (ba.mp hz).1
    have q:f9 d z=f9 d a:=by
     rw[e3,Bool.eq_iff_iff,y3,y3,H4 c3];constructor
     . rintro (h0| h1);right;simpa[<- BY] using congrArg (d^^^·) h0;left;simpa[<- BY] using congrArg (d^^^·) h1
     . rintro (h0| h1);right;simp[h0];left;simp[h1]
    have g:(s.filter (fun w=>f9 d w=true)).card <= (c.filter (fun w=>f9 d w=true)).card+(if f9 d a=true then 1 else 0):=by
     rw[hs,Finset.filter_union,Finset.filter_singleton];have hu:=bx (if f9 d a=true then {a} else ∅) (c.filter (fun w=>f9 d w=true));split_ifs at hu ⊢<;>simp only[bv,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z c).filter (fun w=>f9 d w=true)).card=(c.filter (fun w=>f9 d w=true)).card+(if f9 d a=true then 1 else 0):=by
     rw[AV,q];split_ifs with hf;exact bm (fun hm=>d2 (ba.mp hm).1);simp
    by_cases j:f9 d a=true
    . have i:g9 d t (z&&&d):=((y3 d z).mp (q ▸ j)).elim inl (inr ∘ inl);obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) t a0 (fun w hw=>(aN.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[aF];omega,D7 r (by omega)⟩
    . rcases Fi c3 t o hz with i| ⟨l1,e2,e1⟩
      . obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) t a0 (fun w hw=>(aN.mp hw).elim (fun he=>he ▸ i) (e w));exact ⟨a2,by simp only[aF];omega,D7 r (by omega)⟩
      . obtain ⟨a2,b1,r⟩:=ih (nu - 1) (insert z c) (insert (z&&&d) t) a0 (d1 e);exact ⟨a2+1,by simp only[aF];omega,inr (inr ⟨h4,l1,e2,z&&&d,e1,r⟩)⟩
end MaskOps
section Encoding
def u9:W Y->ℕ
|[]=>0
|b::l=>b.toNat+2*u9 l
lemma Z6 (l:W Y)(i:ℕ):(u9 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp[u9]
 | cons b l c =>
  cases i with
  | zero=>simp only[u9,Nat.testBit_zero,AZ];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,BA,<- c i];congr 1;simp only[u9];cases b
   . simp
   . simp;omega
lemma W5 (w p:ℕ):beq (land w (CE 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases d:w.testBit p
 . simp only[ah,beq_iff_eq];apply ao;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases c:p=k
   . subst c;simp[d]
   . simp[c]
 . simp only[ag,beq_eq_false_iff_ne];intro e;have:=congrArg (·.testBit p) e;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[d] at this
def o9 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AG (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CC 2 ih)) (CC 2 ih) (beq (land w (CE 2 pq.1)) 0)) d
def o8 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AG (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (CC 2 ih)) (CC 2 ih) (beq (land w (CE 2 pq.2)) 0)) d
lemma q19 (c:W (ℕ×ℕ)) (w:ℕ):o9 c w=u9 (c.map fun d=>w.testBit d.1):=by
 induction c with
 | nil=>rfl
 | cons d e f=>change AA (motive:=fun _=>ℕ) (add 1 (CC 2 (o9 e w))) (CC 2 (o9 e w)) (beq (land w (CE 2 d.1)) 0)=_;rw[W5,f,bq,u9];cases w.testBit d.1<;>simp
lemma q18 (c:W (ℕ×ℕ)) (w:ℕ):o8 c w=u9 (c.map fun d=>w.testBit d.2):=by
 induction c with
 | nil=>rfl
 | cons d e f=>change AA (motive:=fun _=>ℕ) (add 1 (CC 2 (o8 e w))) (CC 2 (o8 e w)) (beq (land w (CE 2 d.2)) 0)=_;rw[W5,f,bq,u9];cases w.testBit d.2<;>simp
lemma Ge {α:Type}(l:W α)(f:α->Y)(r:ℕ):(l.map f).getD r false=if h:r < l.length then f l[r] else false:=by simp only[cn,BX];by_cases h:r < l.length<;>simp[h]
lemma q5 (c:W (ℕ×ℕ)) (w r:ℕ):(o9 c w).testBit r=if h:r < c.length then w.testBit c[r].1 else false:=by rw[q19,Z6,Ge]
lemma q4 (c:W (ℕ×ℕ)) (w r:ℕ):(o8 c w).testBit r=if h:r < c.length then w.testBit c[r].2 else false:=by rw[q18,Z6,Ge]
lemma Si (c:W (ℕ×ℕ)) (a b:ℕ):o9 c (a&&&b)=o9 c a&&&o9 c b:=by apply ao;intro r;rw[al,q5,q5,q5];split_ifs<;>simp
lemma jY (c:W (ℕ×ℕ)) (a b:ℕ):o9 c (a|||b)=o9 c a|||o9 c b:=by apply ao;intro r;rw[an,q5,q5,q5];split_ifs<;>simp
lemma Sg (c:W (ℕ×ℕ)) (a b:ℕ):o8 c (a&&&b)=o8 c a&&&o8 c b:=by apply ao;intro r;rw[al,q4,q4,q4];split_ifs<;>simp
lemma jX (c:W (ℕ×ℕ)) (a b:ℕ):o8 c (a|||b)=o8 c a|||o8 c b:=by apply ao;intro r;rw[an,q4,q4,q4];split_ifs<;>simp
lemma Sj {M:ℕ}{c:W (ℕ×ℕ)}(f:∀ e ∈ c,M.testBit e.1=true) (a:ℕ):o9 c (M^^^a)=(2^c.length - 1)^^^o9 c a:=by
 apply ao;intro r;rw[aq,ap,q5,q5];by_cases d:r < c.length
 . simp[d,f _ (bu d)]
 . simp[d]
lemma Sh {M:ℕ}{c:W (ℕ×ℕ)}(f:∀ e ∈ c,M.testBit e.2=true) (a:ℕ):o8 c (M^^^a)=(2^c.length - 1)^^^o8 c a:=by
 apply ao;intro r;rw[aq,ap,q4,q4];by_cases d:r < c.length
 . simp[d,f _ (bu d)]
 . simp[d]
def M9 (M d:ℕ)(cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Ac (pq:ℕ×ℕ):Y:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def o4 (M d:ℕ)(cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Ac (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Ac (p,q)).map fun q=>(p,q))
lemma Y0 (M c:ℕ)(d:W ℕ)(g:ℕ×ℕ):g ∈ o4 M c d<->g ∈ M9 M c d:=by
 simp only[o4,M9,bg,BI,ar,bs];constructor
 . rintro (⟨p,f,q,⟨e,_⟩,rfl⟩| ⟨p,f,q,⟨e,_⟩,rfl⟩)
   . exact ⟨p,f,q,e,rfl⟩
   . exact ⟨p,f,q,e,rfl⟩
 . rintro ⟨p,f,q,e,rfl⟩;cases h:Ac (p,q)
   . right;exact ⟨p,f,q,⟨e,by simp[h]⟩,rfl⟩
   . left;exact ⟨p,f,q,⟨e,h⟩,rfl⟩
lemma Q8 (M c:ℕ)(e:W ℕ):∀ f ∈ o4 M c e,M.testBit f.1=true/\c.testBit f.1=true/\M.testBit f.2=true/\c.testBit f.2=false:=by intro f d;rw[Y0] at d;simp only[M9,BI,ar,bs,af,cc] at d;rcases d with ⟨p,⟨_,j,h⟩,q,⟨_,i,g⟩,rfl⟩;exact ⟨j,h,i,g⟩
end Encoding
structure F where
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
structure g6 where
 ls:ℕ
 pz:ℕ
 ws:W F
 deriving DecidableEq
inductive V where
|nil:V
|cons:F->ℕ->ℕ->ℕ->ℕ->V->V
section FastEval
lemma g1 {α}(a b:α):(if True then a else b)=a:=rfl
lemma h7 {α}(a b:α):(if false=true then a else b)=b:=rfl
def P8 {α:Type}(b:ℕ)(a:ℕ->α):α:=a b
lemma Do {α:Type}(n:ℕ)(f:ℕ->α):P8 n f=f n:=rfl
lemma f2 (x y:Y):AA y true x=(x||y):=by cases x<;>rfl
lemma jW (x y:Y):(if x=true then true else y)=(x||y):=by cases x<;>rfl
lemma Y7 {c t:Y}(h:AA false t c=true):c=true/\t=true:=by cases c<;>simp_all
lemma Qg {c t:Y}(e:c=true)(d:t=true):AA false t c=true:=by rw[e];exact d
def i8 (a b c d:ℕ):Y:=AA (AA (AA (AA true false (ble d a)) true (beq c a)) true (beq b a)) true (beq a 0)
def A4 (a b c:ℕ):Y:=AA (AA (AA true false (ble c a)) true (beq b a)) true (beq a 0)
lemma Sl (c a b s:ℕ)(h:c=0\/c=a\/c=b\/c < s):i8 c a b s=true:=by unfold i8;simp only[k5];rcases h with rfl| h| h| hlt;{simp};{subst h;simp[beq_eq]};{subst h;simp[beq_eq]};{have d:ble s c=false:=by{cases e:ble s c;{rfl};{have:=ble_eq.mp e;omega}};split_ifs<;>simp_all}
lemma Rw (c a s:ℕ)(h:c=0\/c=a\/c < s):A4 c a s=true:=by unfold A4;simp only[k5];rcases h with rfl| h| hlt;{simp};{subst h;simp[beq_eq]};{have d:ble s c=false:=by{cases e:ble s c;{rfl};{have:=ble_eq.mp e;omega}};split_ifs<;>simp_all}
lemma R9 (c a b s:ℕ):i8 c a b s=true<->c=0\/a=c\/b=c\/c < s:=by unfold i8;simp only[k5];by_cases i:beq c 0=true;{simp[beq_eq.mp i]};{simp only[i,h7];have h0':c≠0:=fun e=>i (beq_eq.mpr e);by_cases h:beq a c=true;{simp[beq_eq.mp h]};{simp only[h,h7];have ha':a≠c:=fun e=>h (beq_eq.mpr e);by_cases g:beq b c=true;{simp[beq_eq.mp g]};{simp only[g,h7];have hb':b≠c:=fun e=>g (beq_eq.mpr e);cases d:ble s c;{have f:c < s:=by{by_contra hge;have:ble s c=true:=ble_eq.mpr (by omega);rw[this] at d;cases d};simp[h0',ha',hb',f]};{have hle:s<=c:=ble_eq.mp d;simp[h0',ha',hb',show ¬ c < s by omega]}}}}
def d8 (b:Y)(a:F):ℕ:=AA a.s0 a.s1 b
def C (c:Y)(b:W F):ℕ:=AG 0 (fun d _ a=>lor (d8 c d) a) b
lemma C2 (d:Y):C d []=0:=rfl
lemma p5 (d:Y)(w:F)(c:W F):C d (w::c)=(d8 d w)|||C d c:=rfl
lemma v6 (d:Y)(c e:W F):C d (c++e)=C d c|||C d e:=by induction c with| nil=>simp[C2]| cons x xs f=>simp[p5,f,bc]
lemma M0 (d:Y)(l:W F):C d l.reverse=C d l:=by induction l with| nil=>rfl| cons x xs c=>rw[ay,v6,c,p5,p5,C2,cl,bd]
lemma j6 (d:Y)(c:W F)(r:ℕ):(C d c).testBit r=c.any (fun w=>(d8 d w).testBit r):=by induction c with| nil=>simp[C2]| cons w c e=>simp[p5,e]
def D (b:W F):ℕ:=AG 0 (fun c _ a=>lor c.s0 a) b
def K (b:W F):ℕ:=AG 0 (fun c _ a=>lor c.s1 a) b
def K1 (a:Y):W F->W ℕ| []=>[]| _::tl=>let d:=K1 a tl;match tl,d with| [],_=>[0]| w2::_,s2::_=>lor (d8 a w2) s2::d| _,[]=>[0]
lemma Qv (d:Y):∀ c:W F,K1 d c=match c with| []=>[]| _::e=>C d e::K1 d e:=by intro c;induction c with| nil=>rfl| cons _ e f =>{cases e with| nil=>rfl| cons w2 tl2 =>{conv_lhs =>{unfold K1};simp only[f];rfl}}
lemma i9 (c:W F):D c=C false c:=by induction c with| nil=>rfl| cons w c d=>change lor w.s0 (D c)=lor w.s0 (C false c);rw[d]
lemma I2 (c:W F):K c=C true c:=by induction c with| nil=>rfl| cons w c d=>change lor w.s1 (K c)=lor w.s1 (C true c);rw[d]
def g4:W F->ℕ| []=>0| w::tl=>lor w.tt (g4 tl)
lemma L0 {w:F}{c:W F}(e:w ∈ c){r:ℕ}(g:w.tt.testBit r=true):(g4 c).testBit r=true:=by induction c with| nil=>cases e| cons x tl f =>{simp only[g4,g3,an,ad];rcases aw.mp e with rfl| d;{exact inl g};{exact inr (f d)}}
lemma Fx {w:F}{e:W F}(d:w ∈ e):w.tt<=g4 e :=
 Aa (fun _ c=>L0 d c)
lemma Ph {x:ℕ}{w:F}{f:W F}(e:w ∈ f):lor x w.tt<=lor x (g4 f) :=
 Aa fun r h=>by
  simp only[g3,an,ad] at h ⊢
  rcases h with c| d
  . exact inl c
  . exact inr (L0 e d)
lemma Pi {a b:F}{g:W F}(d:a ∈ g)(c:b ∈ g):lor a.tt b.tt<=g4 g :=
 Aa fun r h=>by
  simp only[g3,an,ad] at h
  rcases h with f| e
  . exact L0 d f
  . exact L0 c e
def e5:W F->ℕ| []=>0| w::tl=>w.s1|||e5 tl
def A:W F->ℕ| []=>0| w::tl=>(w.s1&&&e5 tl)|||A tl
lemma R2 (c d:W F):e5 (c++d)=e5 c|||e5 d:=by induction c with| nil=>simp[e5]| cons w tl e=>simp[e5,e,bc]
lemma Z5 (d c:W F):A (d++c)=(e5 d&&&e5 c)|||A d|||A c:=by induction d with| nil=>simp[e5,A]| cons w e f=>simp only[cb,A,e5,R2,f];apply ao;intro r;simp only[an,al];cases w.s1.testBit r<;>cases (e5 e).testBit r<;>cases (e5 c).testBit r<;>cases (A e).testBit r<;>cases (A c).testBit r<;>rfl
lemma Z0 (l:W F):e5 l.reverse=e5 l:=by induction l with| nil=>rfl| cons w tl c=>rw[ay,R2,c];simp[e5,bd]
lemma v4 (c:W F):e5 c=K c:=by induction c with| nil=>rfl| cons w d e=>change w.s1|||e5 d=lor w.s1 (K d);rw[e];rfl
lemma Gl (l:W F):A l.reverse=A l:=by induction l with| nil=>rfl| cons w tl c=>rw[ay,Z5,Z0,c];simp only[e5,A,cl,BR];rw[bf,bd]
lemma Z3 (c:W F)(r:ℕ):(e5 c).testBit r=c.any (fun w=>w.s1.testBit r):=by induction c with| nil=>simp[e5]| cons w tl d=>simp[e5,d]
lemma G5 (i:W F)(r:ℕ):(A i).testBit r=false->∀ e ∈ i,∀ t ∈ i,e.s1.testBit r=true->t.s1.testBit r=true->e=t:=by induction i with| nil=>intro _ _ h;cases h| cons w q s =>{intro h e l t j p o;simp only[A,an,al,BL,Bool.and_eq_false_iff] at h;rcases aw.mp l with rfl| d<;>rcases aw.mp j with rfl| c;{rfl};{exfalso;have m:(e5 q).testBit r=true:=by{rw[Z3,bp];exact⟨t,c,o⟩};rcases h.1 with g| f;{rw[p] at g;cases g};{rw[m] at f;cases f}};{exfalso;have m:(e5 q).testBit r=true:=by{rw[Z3,bp];exact⟨e,d,p⟩};rcases h.1 with g| f;{rw[o] at g;cases g};{rw[m] at f;cases f}};{exact s h.2 e d t c p o}}
def s6 (d:W F)(a b:ℕ)(f:ℕ->ℕ->Y):Y:=AG (fun a b=>f a b) (fun e _ c a b=>c (lor a e.s1) (lor b (land a e.s1))) d a b
lemma y5 (c:W F):∀ s d k,s6 c s d k=k (s|||e5 c) (d|||(s&&&e5 c)|||A c):=by induction c with| nil=>intro s d k;simp[s6,e5,A]| cons w e f =>{intro s d k;change s6 e (lor s w.s1) (lor d (land s w.s1)) k=_;rw[f];congr 1;{simp only[e5,g3,bc]};{simp only[e5,A,g3,g7];apply ao;intro r;simp only[an,al];cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (e5 e).testBit r<;>cases (A e).testBit r<;>rfl}}
def h6 (a:ℕ)(b:F):Y:=beq (land a b.s0) 0||beq (land a b.a0) 0
def w4 (a:ℕ)(b:F):ℕ:=if beq (land a b.s0) 0 then (if beq (land a b.a0) 0 then b.s1 else b.a0) else b.s0
def j2 (d:ℕ):W F->ℕ| []=>0| w::tl=>w4 d w|||j2 d tl
lemma Fv (c:ℕ)(d e:W F):j2 c (d++e)=j2 c d|||j2 c e:=by induction d with| nil=>simp[j2]| cons w tl f=>simp[j2,f,bc]
lemma Pf (c:ℕ)(l:W F):j2 c l.reverse=j2 c l:=by induction l with| nil=>rfl| cons w tl d=>rw[ay,Fv,d];simp[j2,bd]
lemma Pl (c:ℕ)(d:W F)(r:ℕ):(j2 c d).testBit r=d.any (fun w=>(w4 c w).testBit r):=by induction d with| nil=>simp[j2]| cons w tl e=>simp[j2,e]
def j1 (b:ℕ)(e:W F)(a:ℕ)(f:ℕ->Y):Y:=AG f (fun d _ c a=>AA (AA false (c (lor a d.s0)) (beq (land b d.a0) 0)) (AA (c (lor a d.a0)) (c (lor a d.s1)) (beq (land b d.a0) 0)) (beq (land b d.s0) 0)) e a
lemma Z4 (c:ℕ)(e:W F):∀ d k,j1 c e d k=(e.all (h6 c)&&k (d|||j2 c e)):=by induction e with| nil=>intro d k;simp[j1,j2]| cons w f g =>{intro d k;change AA (motive:=fun _=>Y) (AA false (j1 c f (lor d w.s0) k) (beq (land c w.a0) 0)) (AA (j1 c f (lor d w.a0) k) (j1 c f (lor d w.s1) k) (beq (land c w.a0) 0)) (beq (land c w.s0) 0)=_;simp only[k5,g,all_cons,h6,w4,j2,g3,bc];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp}
def h8 (a:ℕ)(c:W F):Y:=s6 c 0 0 fun _ e=>let b:=xor a e;j1 b c 0 fun d=>beq d a
lemma H7 (c:ℕ)(d:W F):h8 c d=(d.all (h6 (c^^^A d))&&beq (j2 (c^^^A d) d) c):=by unfold h8;rw[y5,Z4];simp
def s9 (b a h g d c:ℕ):Y:=let e:=lor a h;AA (AA (let f:=lor a g;AA (beq (lor f c) b) true (beq (lor f d) b)) true (beq (lor e c) b)) true (beq (lor e d) b)
def T (c b a:W F):W F:=c.reverse++(b.reverse++a)
def G3 (d:ℕ)(b:W F):Y:=AG false (fun c _ a=>AA a true (beq d c.tt)) b
lemma T9 (z:ℕ)(c:W F):G3 z c=(c.map F.tt).contains z:=by induction c with| nil=>rfl| cons x d e=>change AA (motive:=fun _=>Y) (G3 z d) true (beq z x.tt)=_;rw[k5,e,bq,AK];have f:beq z x.tt=(z==x.tt):=rfl;rw[f];cases z==x.tt<;>simp
def q9 (a b:ℕ)(c:W F):Y:=AA (AA (AA true false (G3 b c)) false (beq b a)) false (beq b 0)
def E1 (b:ℕ)(a:W F):Y:=AA (AA true false (G3 b a)) false (beq b 0)
def E5 (a c:ℕ)(b:W F):Y:=AA (AA true false (G3 c b)) false (beq c a)
lemma Gf {c z:ℕ}{d:W F}(g:z≠0)(f:z≠c)(e:z ∉ d.map F.tt):q9 c z d=true:=by unfold q9;simp only[k5,T9];have l:beq z 0=false:=by{cases h:beq z 0;{rfl};{exact absurd (beq_eq.mp h) g}};have j:beq z c=false:=by{cases h:beq z c;{rfl};{exact absurd (beq_eq.mp h) f}};have i:(d.map F.tt).contains z=false:=by{cases h:(d.map F.tt).contains z;{rfl};{exact absurd (bl.mp h) e}};simp only[l,j,i,h7]
lemma Nv {c z:ℕ}{d:W F}(h:q9 c z d=true):E1 z d=true:=by unfold q9 at h;unfold E1;simp only[k5] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:G3 z d<;>simp_all
lemma Od {c z:ℕ}{d:W F}(h:q9 c z d=true):E5 c z d=true:=by unfold q9 at h;unfold E5;simp only[k5] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:G3 z d<;>simp_all
def Dz (c a:W F)(d:W F->Y):Y:=AG (fun a=>d a) (fun e _ b a=>b (e::a)) c a
lemma kA (d:W F):∀ c k,Dz d c k=k (d.reverse++c):=by induction d with| nil=>intro _ _;rfl| cons x d e=>intro c k;change Dz d (x::c) k=_;rw[e];simp
def j8 (a:ℕ)(b:W F):Y:=AG false (fun c d _=>AG (beq c.tt a) (fun _ _ _=>false) d) b
lemma E3 (c:ℕ)(d:W F):j8 c d=(d.map F.tt==[c]):=by cases d with| nil=>rfl| cons a t =>{cases t with| nil=>simp[j8];rfl| cons _ _=>simp[j8]}
def u5 (d:Y)(a b:ℕ)(f:W F):Y:=AG false (fun c h _=>AG (AA (AA false (beq c.tt b) d) true (beq c.tt a)) (fun g e _=>AG (AA (beq (lor c.tt g.tt) a) true (beq (land c.tt g.tt) a)) (fun _ _ _=>false) e) h) f
def r4 (k:Y)(g a b:ℕ)(n:W F):Y:=AG false (fun d o _=>AG (AA (AA false (beq d.tt b) k) true (beq d.tt a)) (fun e l _=>AG (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA false (AA (AA (let j:=xor g d.tt;let i:=xor g e.tt;AA (AA (AA (beq (lor d.tt i) a) true (beq (land d.tt i) a)) true (beq (lor j e.tt) a)) true (beq (land j e.tt) a)) true (beq c b)) true (beq f b)) k) true (beq c a)) true (beq f a)) true (beq e.tt a)) true (beq d.tt a)) (fun h m _=>AG (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor e.tt h.tt) d.tt) a) true (beq (lor (land e.tt h.tt) d.tt) a)) true (beq (land (lor d.tt h.tt) e.tt) a)) true (beq (lor (land d.tt h.tt) e.tt) a)) true (beq (land c h.tt) a)) true (beq (lor f h.tt) a)) true (beq (lor c h.tt) a)) true (beq (land f h.tt) a)) true (beq h.tt a)) true (beq e.tt a)) true (beq d.tt a)) (fun _ _ _=>false) m) l) o) n
def W6 (b:W F):ℕ:=AG 0 (fun _ _ a=>succ a) b
lemma w6 (c:W F):W6 c=c.length:=by induction c with| nil=>rfl| cons _ _ d=>change W6 _+1=_+1;rw[d]
def o6 (a g d c e f b:ℕ)(j k:F)(n:F->Y):Y:=AD false (fun g _=>AD false (fun d _=>AD false (fun c _=>AD false (fun e _=>AD false (fun f _=>AD false (fun b _=>AD false (fun l _=>AD false (fun m _=>AD false (fun h _=>AD false (fun i _=>n ⟨g,d,c,e,f,b,l,m,h,i⟩) (add (xor a h) 1)) (add (lor l m) 1)) (add (land j.b k.b) 1)) (add (lor j.a k.a) 1)) (add b 1)) (add f 1)) (add e 1)) (add c 1)) (add d 1)) (add g 1)
def o7 (a g d c e f b:ℕ)(j k:F)(n:F->Y):Y:=AD false (fun g _=>AD false (fun d _=>AD false (fun c _=>AD false (fun e _=>AD false (fun f _=>AD false (fun b _=>AD false (fun l _=>AD false (fun m _=>AD false (fun h _=>AD false (fun i _=>n ⟨g,d,c,e,f,b,l,m,h,i⟩) (add (xor a h) 1)) (add (lor l m) 1)) (add (lor j.b k.b) 1)) (add (land j.a k.a) 1)) (add b 1)) (add f 1)) (add e 1)) (add c 1)) (add d 1)) (add g 1)
def O:W F->V| []=>.nil| w::tl=>.cons w (K tl) (D tl) (A tl) (lor w.tt (g4 tl)) (O tl)
def Ag (b:V):W F:=V.rec [] (fun c _ _ _ _ _ a=>c::a) b
lemma Ft (c:W F):Ag (O c)=c:=by induction c with| nil=>rfl| cons w d e=>change w::Ag (O d)=w::d;rw[e]
def T6 (h:W F)(b c a f:ℕ)(d:V)(i:ℕ->ℕ->ℕ->ℕ->V->Y):Y:=AG i (fun e _ g b c a f d=>g (lor e.s1 b) (lor e.s0 c) (lor a (land e.s1 b)) (lor e.tt f) (.cons e b c a (lor e.tt f) d)) h b c a f d
def Cd (b:W F)(c:ℕ->ℕ->ℕ->ℕ->V->Y):Y:=Dz b [] fun a=>T6 a 0 0 0 0 .nil c
def y6 (j:ℕ)(h:W F)(b c a f:ℕ)(e:V)(i:ℕ->ℕ->ℕ->ℕ->V->Y):Y:=AG i (fun d _ g b c a f e=>AA (g (lor d.s1 b) (lor d.s0 c) (lor a (land d.s1 b)) (lor d.tt f) (.cons d b c a (lor d.tt f) e)) false (beq j d.tt)) h b c a f e
def P4 (a:ℕ)(c:V):Y:=V.rec false (fun e _ _ _ d _ b=>AA false (AA b true (beq a e.tt)) (beq (land a d) a)) c
def L5 (k:ℕ)(f e:W F)(c:V)(m:ℕ->ℕ->ℕ->ℕ->V->Y):Y:=V.rec (y6 k e 0 0 0 0 .nil fun h g a j b=>y6 k f h g a j b m) (fun l d i a j _ _=>y6 k e (lor l.s1 d) (lor l.s0 i) (lor a (land l.s1 d)) j c fun h g a' j' b=>y6 k f h g a' j' b m) c
def r8 (b:ℕ)(e f:F)(d c:W F)(a:V)(g:ℕ->ℕ->ℕ->ℕ->V->Y):Y:=AA (AA (AA (AA (L5 b d c a g) false (P4 b a)) false (beq b f.tt)) false (beq b e.tt)) false (beq b 0)
def r9 (b c:ℕ)(f g:F)(e d:W F)(a:V)(h:ℕ->ℕ->ℕ->ℕ->V->Y):Y:=AA (AA (AA (AA (L5 c e d a h) false (P4 c a)) false (beq c g.tt)) false (beq c f.tt)) false (beq c b)
lemma Qz (d:W F):∀ c k,T6 d (K c) (D c) (A c) (g4 c) (O c) k=k (K (d.reverse++c)) (D (d.reverse++c)) (A (d.reverse++c)) (g4 (d.reverse++c)) (O (d.reverse++c)):=by induction d with| nil=>intro _ _;rfl| cons w e f =>{intro c k;have g:lor (A c) (land w.s1 (K c))=A (w::c):=by{rw[<- v4];change A c|||(w.s1&&&e5 c)=(w.s1&&&e5 c)|||A c;exact bd _ _};change T6 e (K (w::c)) (D (w::c)) (lor (A c) (land w.s1 (K c))) (g4 (w::c)) (O (w::c)) k=_;rw[g,f];simp only[ay,ax,List.singleton_append]}
lemma E4 (c:W F)(k:ℕ->ℕ->ℕ->ℕ->V->Y):Cd c k=k (K c) (D c) (A c) (g4 c) (O c):=by unfold Cd;rw[kA];simp only[AE];change T6 c.reverse (K []) (D []) (A []) (g4 []) (O []) k=_;rw[Qz];simp only[List.reverse_reverse,AE]
lemma Fz (z:ℕ)(d:W F):∀ c k,y6 z d (K c) (D c) (A c) (g4 c) (O c) k=(!(d.map F.tt).contains z&&k (K (d.reverse++c)) (D (d.reverse++c)) (A (d.reverse++c)) (g4 (d.reverse++c)) (O (d.reverse++c))):=by induction d with| nil=>intro _ _;simp[y6]| cons w e f =>{intro c k;have g:lor (A c) (land w.s1 (K c))=A (w::c):=by{rw[<- v4];change A c|||(w.s1&&&e5 c)=(w.s1&&&e5 c)|||A c;exact bd _ _};change AA (motive:=fun _=>Y) (y6 z e (K (w::c)) (D (w::c)) (lor (A c) (land w.s1 (K c))) (g4 (w::c)) (O (w::c)) k) false (beq z w.tt)=_;rw[g,f];simp only[ay,ax,List.singleton_append,bq,AK];have h:beq z w.tt=(z==w.tt):=rfl;rw[h];cases z==w.tt<;>simp}
lemma Ad (z:ℕ)(c:W F):P4 z (O c)=(c.map F.tt).contains z:=by induction c with| nil=>rfl| cons x d j =>{change AA (motive:=fun _=>Y) false (AA (P4 z (O d)) true (beq z x.tt)) (beq (land z (lor x.tt (g4 d))) z)=_;rw[j,bq,AK];cases h:beq (land z (lor x.tt (g4 d))) z;{dsimp only;cases f:(List.map F.tt (x::d)).contains z;{simp only[bq,AK] at f;exact f.symm};{exfalso;obtain⟨w,l,rfl⟩:=ar.mp (bl.mp f);have m:land w.tt (lor x.tt (g4 d))=w.tt:=ao fun r=>by{rw[g7,al];cases e:w.tt.testBit r;{simp};{have i:=L0 (c:=x::d) l e;simp only[g4,g3] at i ⊢;rw[ai];exact i}};rw[beq_eq.mpr m] at h;cases h}};{have g:beq z x.tt=(z==x.tt):=rfl;simp only[g];cases z==x.tt<;>simp}}
lemma X1 (z:ℕ)(e f c:W F)(k:ℕ->ℕ->ℕ->ℕ->V->Y):L5 z e f (O c) k=(!((e.map F.tt).contains z||(f.map F.tt).contains z)&&k (K (T e f c)) (D (T e f c)) (A (T e f c)) (g4 (T e f c)) (O (T e f c))):=by have p:∀ m o d q l,m=K c->o=D c->d=A c->q=g4 c->l=O c->(y6 z f m o d q l fun i j t r h=>y6 z e i j t r h k)=(!((e.map F.tt).contains z||(f.map F.tt).contains z)&&k (K (T e f c)) (D (T e f c)) (A (T e f c)) (g4 (T e f c)) (O (T e f c))):=by{rintro _ _ _ _ _ rfl rfl rfl rfl rfl;rw[Fz];simp only[Fz,T];cases (e.map F.tt).contains z<;>cases (f.map F.tt).contains z<;>simp};unfold L5;cases c with| nil=>exact p 0 0 0 0 .nil rfl rfl rfl rfl rfl| cons w g =>{dsimp only[O];have s:lor (A g) (land w.s1 (K g))=A (w::g):=by{rw[<- v4];change A g|||(w.s1&&&e5 g)=(w.s1&&&e5 g)|||A g;exact bd _ _};exact p (lor w.s1 (K g)) (lor w.s0 (D g)) (lor (A g) (land w.s1 (K g))) (lor w.tt (g4 g)) (O (w::g)) rfl rfl s rfl rfl}
lemma Et (z:ℕ){g d e c:W F}{a b:F}(h:g=d.reverse++a::(e.reverse++b::c)):(g.map F.tt).contains z=(beq z a.tt||beq z b.tt||(d.map F.tt).contains z||(e.map F.tt).contains z||(c.map F.tt).contains z):=by have f:∀ x y:ℕ,beq x y=(x==y):=fun _ _=>rfl;simp only[f];rw[h];simp only[AL,List.map_reverse,bq,List.contains_append,AK,List.contains_reverse];cases z==a.tt<;>cases z==b.tt<;>cases (d.map F.tt).contains z<;>cases (e.map F.tt).contains z<;>cases (c.map F.tt).contains z<;>rfl
lemma L2 (z:ℕ){f d e c:W F}{a b:F}(h:f=d.reverse++a::(e.reverse++b::c))(k:ℕ->ℕ->ℕ->ℕ->V->Y):r8 z a b d e (O c) k=(E1 z f&&k (K (T d e c)) (D (T d e c)) (A (T d e c)) (g4 (T d e c)) (O (T d e c))):=by unfold r8 E1;rw[Ad,X1,T9,Et z h];cases beq z 0<;>cases beq z a.tt<;>cases beq z b.tt<;>cases (d.map F.tt).contains z<;>cases (e.map F.tt).contains z<;>cases (c.map F.tt).contains z<;>simp
lemma L3 (f z:ℕ){g d e c:W F}{a b:F}(h:g=d.reverse++a::(e.reverse++b::c))(k:ℕ->ℕ->ℕ->ℕ->V->Y):r9 f z a b d e (O c) k=(E5 f z g&&k (K (T d e c)) (D (T d e c)) (A (T d e c)) (g4 (T d e c)) (O (T d e c))):=by unfold r9 E5;rw[Ad,X1,T9,Et z h];cases beq z f<;>cases beq z a.tt<;>cases beq z b.tt<;>cases (d.map F.tt).contains z<;>cases (e.map F.tt).contains z<;>cases (c.map F.tt).contains z<;>simp
def n9 (b:ℕ)(e:V)(a:ℕ)(f:ℕ->Y):Y:=V.rec f (fun d _ _ _ _ _ c a=>AA (AA false (c (lor a d.s0)) (beq (land b d.a0) 0)) (AA (c (lor a d.a0)) (c (lor a d.s1)) (beq (land b d.a0) 0)) (beq (land b d.s0) 0)) e a
lemma Gc (c:ℕ)(e:V):∀ d k,n9 c e d k=j1 c (Ag e) d k:=by induction e with| nil=>intro _ _;rfl| cons w _ _ _ _ f g =>{intro d k;change AA (motive:=fun _=>Y) (AA false (n9 c f (lor d w.s0) k) (beq (land c w.a0) 0)) (AA (n9 c f (lor d w.a0) k) (n9 c f (lor d w.s1) k) (beq (land c w.a0) 0)) (beq (land c w.s0) 0)=_;simp only[g];rfl}
def M5 (a:ℕ)(c:V):Y:=V.rec (beq 0 a) (fun f b _ e _ _ _=>let e':=lor e (land f.s1 b);AA (n9 (xor a e') c 0 fun d=>beq d a) (beq (lor f.s1 b) a) (beq e' a)) c
lemma Eu (c:ℕ)(d:W F)(h:A d=c):h8 c d=beq (K d) c:=by rw[H7,h,Nat.xor_self];have g:d.all (h6 0)=true:=bk.mpr fun w _=>by{simp[h6]};have f:∀ l:W F,j2 0 l=K l:=fun l=>by{induction l with| nil=>rfl| cons w tl e=>simp only[j2,w4,g7,Nat.zero_and,CD,↓reduceIte,e];rfl};rw[g,f d];simp
lemma Pq (c:ℕ)(e:W F):M5 c (O e)=h8 c e:=by cases e with| nil=>unfold M5 O;rw[H7];simp[j2]| cons w d =>{unfold M5;dsimp only[O];have h:lor (A d) (land w.s1 (K d))=A (w::d):=by{rw[<- v4];change A d|||(w.s1&&&e5 d)=(w.s1&&&e5 d)|||A d;exact bd _ _};rw[h];cases g:beq (A (w::d)) c;{change n9 (xor c (A (w::d))) (O (w::d)) 0 (fun f=>beq f c)=_;rw[Gc,Ft,Z4,H7];simp};{exact (Eu c (w::d) (beq_eq.mp g)).symm}}
def L1 (d j e h:ℕ)(g f:W F)(i:V):Y:=let b (w r:ℕ):Y:=AA (let a:=xor d r;let m (p:ℕ):Y:=j1 a g p fun t=>j1 a f t fun u=>n9 a i u fun v=>beq v d;AA (AA false (m j) (beq (land a h) 0)) (AA (m h) (m e) (beq (land a h) 0)) (beq (land a j) 0)) (beq w d) (beq r d);V.rec (s6 g e 0 fun n k=>s6 f n k fun o l=>b o l) (fun s c _ q _ _ _=>s6 g (lor e (lor s.s1 c)) (lor (lor q (land s.s1 c)) (land e (lor s.s1 c))) fun n k=>s6 f n k fun o l=>b o l) i
lemma Gz (h x:ℕ):beq (land h x) 0=decide (h&&&x=0):=by by_cases c:h&&&x=0;{simp[c]};{simp only[c,decide_false,g7];cases d:(h&&&x).beq 0 with| false=>rfl| true=>exact absurd (beq_eq.mp d) c}
lemma s5 (w:F)(c:W F):lor (A c) (land w.s1 (K c))=A (w::c):=by rw[<- v4];change A c|||(w.s1&&&e5 c)=(w.s1&&&e5 c)|||A c;exact bd _ _
lemma Gk (h f:ℕ)(d e c:W F)(g:ℕ):(j1 h d g fun l=>j1 h e l fun j=>n9 h (O c) j fun i=>beq i f)=((T d e c).all (h6 h)&&beq (g|||j2 h (T d e c)) f):=by simp only[T,Gc,Ft,Z4,all_append,all_reverse,Fv,Pf,bc,Bool.and_assoc]
lemma Q3 (c f e:ℕ)(d:W F)(g:ℕ->Y)(i:f=K d)(m:e=A d)(l:∀ h,h=c^^^A d->g h=(d.all (h6 h)&&beq (j2 h d) c)):AA (g (xor c e)) (beq f c) (beq e c)=h8 c d:=by subst i m;cases j:beq (A d) c;{rw[H7,q1,l _ rfl]};{exact (Eu c d (beq_eq.mp j)).symm}
lemma Ej (g:ℕ)(f:F)(d e c:W F):L1 g f.s0 f.s1 f.a0 d e (O c)=h8 g (f::T d e c):=by
 let i (h:ℕ):Y :=
  let s c0:=j1 h d c0 fun c1=>j1 h e c1 fun z=>n9 h (O c) z fun y=>beq y g
  AA (AA false (s f.s0) (beq (land h f.a0) 0)) (AA (s f.a0) (s f.s1) (beq (land h f.a0) 0)) (beq (land h f.s0) 0)
 have o:∀ h,h=g^^^A (f::T d e c)->i h=((f::T d e c).all (h6 h)&&beq (j2 h (f::T d e c)) g):=fun h _=>by
  dsimp only[i];simp only[Gk,Gz,h6,w4,all_cons,j2];by_cases p:h&&&f.s0=0<;>by_cases q:h&&&f.a0=0<;>simp[p,q]
 have m:∀ l t,l=e5 c->t=A c ->
   (((f.s1|||l)|||e5 d)|||e5 e)=K (f::T d e c) /\
   (((t|||(f.s1&&&l))|||((f.s1|||l)&&&e5 d)|||A d)|||(((f.s1|||l)|||e5 d)&&&e5 e)|||A e)=A (f::T d e c):=by
  rintro _ _ rfl rfl;rw[<- v4];simp only[T,A,e5,Z5,R2,Gl,Z0];constructor
  . apply ao;intro r;simp only[an];cases f.s1.testBit r<;>cases (e5 d).testBit r<;>cases (e5 e).testBit r<;>cases (e5 c).testBit r<;>rfl
  . apply ao;intro r;simp only[an,al];cases f.s1.testBit r<;>cases (e5 d).testBit r<;>cases (A d).testBit r<;>cases (e5 e).testBit r<;>cases (A e).testBit r<;>cases (e5 c).testBit r<;>cases (A c).testBit r<;>rfl
 unfold L1;cases c with
 | nil=>dsimp only[O];rw[y5,y5];have ⟨a,b⟩:=m 0 0 rfl rfl;exact Q3 g _ _ (f::T d e []) i (by simpa[cl] using a) (by simpa[cl,BR,BW] using b) o
 | cons w j=>dsimp only[O];rw[y5,y5];have v:lor w.s1 (K j)=e5 (w::j):=(v4 (w::j)).symm;have ⟨a,b⟩:=m _ _ v (s5 w j);exact Q3 g _ _ (f::T d e (w::j)) i a b o
def Q1 (c o d n:ℕ)(b:F)(g f:W F)(e:V):Y:=let h (x v:ℕ):Y:=AA (let a:=xor c v;let r (i:ℕ):Y:=AA (AA false (j1 a g (lor i b.s0) fun k=>j1 a f k fun l=>n9 a e l fun m=>beq m c) (beq (land a b.a0) 0)) (AA (j1 a g (lor i b.a0) fun k=>j1 a f k fun l=>n9 a e l fun m=>beq m c) (j1 a g (lor i b.s1) fun k=>j1 a f k fun l=>n9 a e l fun m=>beq m c) (beq (land a b.a0) 0)) (beq (land a b.s0) 0);AA (AA false (r o) (beq (land a n) 0)) (AA (r n) (r d) (beq (land a n) 0)) (beq (land a o) 0)) (beq x c) (beq v c);V.rec (s6 g (lor d b.s1) (land d b.s1) fun s p=>s6 f s p fun t q=>h t q) (fun w j _ u _ _ _=>s6 g (lor (lor d b.s1) (lor w.s1 j)) (lor (lor (land d b.s1) (lor u (land w.s1 j))) (land (lor d b.s1) (lor w.s1 j))) fun s p=>s6 f s p fun t q=>h t q) e
lemma Ek (i:ℕ)(f c:F)(e g d:W F):Q1 i f.s0 f.s1 f.a0 c e g (O d)=h8 i (f::c::T e g d):=by
 let j (h:ℕ):Y :=
  let z c0:=AA
   (AA false (j1 h e (lor c0 c.s0) fun t=>j1 h g t fun s=>n9 h (O d) s fun q=>beq q i) (beq (land h c.a0) 0))
   (AA (j1 h e (lor c0 c.a0) fun t=>j1 h g t fun s=>n9 h (O d) s fun q=>beq q i)
    (j1 h e (lor c0 c.s1) fun t=>j1 h g t fun s=>n9 h (O d) s fun q=>beq q i) (beq (land h c.a0) 0))
   (beq (land h c.s0) 0)
  AA (AA false (z f.s0) (beq (land h f.a0) 0)) (AA (z f.a0) (z f.s1) (beq (land h f.a0) 0)) (beq (land h f.s0) 0)
 have p:∀ h,h=i^^^A (f::c::T e g d)->j h=((f::c::T e g d).all (h6 h)&&beq (j2 h (f::c::T e g d)) i):=fun h _=>by
  dsimp only[j];simp only[Gk,Gz,h6,w4,all_cons,j2];by_cases v:h&&&f.s0=0<;>by_cases y:h&&&f.a0=0<;>by_cases a0:h&&&c.s0=0<;>by_cases a1:h&&&c.a0=0<;>simp[v,y,a0,a1,bc]
 have o:∀ m pd,m=e5 d->pd=A d ->
   ((((f.s1|||c.s1)|||m)|||e5 e)|||e5 g)=K (f::c::T e g d) /\
   (((((f.s1&&&c.s1)|||pd)|||((f.s1|||c.s1)&&&m))|||(((f.s1|||c.s1)|||m)&&&e5 e)|||A e)|||((((f.s1|||c.s1)|||m)|||e5 e)&&&e5 g)|||A g)=A (f::c::T e g d):=by
  rintro _ _ rfl rfl;rw[<- v4];simp only[T,A,e5,Z5,R2,Gl,Z0];constructor
  . apply ao;intro r;simp only[an];cases f.s1.testBit r<;>cases c.s1.testBit r<;>cases (e5 e).testBit r<;>cases (e5 g).testBit r<;>cases (e5 d).testBit r<;>rfl
  . apply ao;intro r;simp only[an,al];cases f.s1.testBit r<;>cases c.s1.testBit r<;>cases (e5 e).testBit r<;>cases (A e).testBit r<;>cases (e5 g).testBit r<;>cases (A g).testBit r<;>cases (e5 d).testBit r<;>cases (A d).testBit r<;>rfl
 unfold Q1;cases d with
 | nil=>dsimp only[O];rw[y5,y5];have ⟨a,b⟩:=o 0 0 rfl rfl;exact Q3 i _ _ (f::c::T e g []) j (by simpa[g3,cl] using a) (by simpa[g3,g7,cl,BR,BW] using b) p
 | cons w l=>dsimp only[O];rw[y5,y5];have hp:lor w.s1 (K l)=e5 (w::l):=(v4 (w::l)).symm;have ⟨a,b⟩:=o _ _ hp (s5 w l);exact Q3 i _ _ (f::c::T e g (w::l)) j a b p
def Q0 (a:ℕ)(c:ℕ->ℕ->Y)(d:Y)(f g:ℕ)(e:V):Y:=V.rec (c f g) (fun h _ _ _ _ _ b=>AA (AA d b (beq (land a h.a0) 0)) b (beq (land a h.s0) 0)) e
def P9 (a:ℕ)(e:ℕ->Y)(f:ℕ->ℕ->Y)(g:Y)(c:ℕ)(h:V):Y:=V.rec (e c) (fun d _ _ _ _ i b=>AA (AA (Q0 a f g c d.tt i) b (beq (land a d.a0) 0)) b (beq (land a d.s0) 0)) h
def W7 (a:ℕ)(d:Y)(e:ℕ->Y)(f:ℕ->ℕ->Y)(g:Y)(h:V):Y:=V.rec d (fun c _ _ _ _ i b=>AA (AA (P9 a e f g c.tt i) b (beq (land a c.a0) 0)) b (beq (land a c.s0) 0)) h
lemma jS (c:ℕ)(g:ℕ->ℕ->Y)(d:Y)(f e:ℕ)(h:W F):Q0 c g d f e (O h)=match h.filter (fun w=>!h6 c w) with| []=>g f e| _::_=>d:=by induction h with| nil=>rfl| cons w i j=>change AA (motive:=fun _=>Y) (AA d (Q0 c g d f e (O i)) (beq (land c w.a0) 0)) (Q0 c g d f e (O i)) (beq (land c w.s0) 0)=_;have l:(!h6 c w)=!(beq (land c w.s0) 0||beq (land c w.a0) 0):=rfl;rw[AR,j,l];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp
lemma jR (c:ℕ)(i:ℕ->Y)(g:ℕ->ℕ->Y)(f:Y)(e:ℕ)(j:W F):P9 c i g f e (O j)=match j.filter (fun w=>!h6 c w) with| []=>i e| [d]=>g e d.tt| _::_::_=>f:=by induction j with| nil=>rfl| cons w h l =>{change AA (motive:=fun _=>Y) (AA (Q0 c g f e w.tt (O h)) (P9 c i g f e (O h)) (beq (land c w.a0) 0)) (P9 c i g f e (O h)) (beq (land c w.s0) 0)=_;have m:(!h6 c w)=!(beq (land c w.s0) 0||beq (land c w.a0) 0):=rfl;rw[AR,l,jS,m];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp;cases h.filter (fun w=>!h6 c w)<;>rfl}
lemma Jt (c:ℕ)(i:Y)(g:ℕ->Y)(f:ℕ->ℕ->Y)(e:Y)(l:W F):W7 c i g f e (O l)=match l.filter (fun w=>!h6 c w) with| []=>i| [d]=>g d.tt| [d,j]=>f d.tt j.tt| _::_::_::_=>e:=by induction l with| nil=>rfl| cons w h o =>{change AA (motive:=fun _=>Y) (AA (P9 c g f e w.tt (O h)) (W7 c i g f e (O h)) (beq (land c w.a0) 0)) (W7 c i g f e (O h)) (beq (land c w.s0) 0)=_;have p:(!h6 c w)=!(beq (land c w.s0) 0||beq (land c w.a0) 0):=rfl;rw[AR,o,jR,p];cases beq (land c w.s0) 0<;>cases beq (land c w.a0) 0<;>simp;cases h.filter (fun w=>!h6 c w) with| nil=>rfl| cons a m=>cases m<;>rfl}
def E2 (a:ℕ)(b:V):Y:=V.rec false (fun c _ _ _ _ _ _=>beq c.tt a) b
lemma H2 (c:ℕ){d:W F}(h:d.length=1):E2 c (O d)=j8 c d:=by cases d with| nil=>simp at h| cons a e =>{cases e with| nil=>rfl| cons _ _=>simp at h}
def C3 (k:Y)(g a b:ℕ)(l:V):Y:=V.rec false (fun d _ _ _ _ o _=>V.rec (AA (AA false (beq d.tt b) k) true (beq d.tt a)) (fun e _ _ _ _ m _=>V.rec (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA false (AA (AA (let j:=xor g d.tt;let i:=xor g e.tt;AA (AA (AA (beq (lor d.tt i) a) true (beq (land d.tt i) a)) true (beq (lor j e.tt) a)) true (beq (land j e.tt) a)) true (beq c b)) true (beq f b)) k) true (beq c a)) true (beq f a)) true (beq e.tt a)) true (beq d.tt a)) (fun h _ _ _ _ n _=>V.rec (let f:=land d.tt e.tt;let c:=lor d.tt e.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor e.tt h.tt) d.tt) a) true (beq (lor (land e.tt h.tt) d.tt) a)) true (beq (land (lor d.tt h.tt) e.tt) a)) true (beq (lor (land d.tt h.tt) e.tt) a)) true (beq (land c h.tt) a)) true (beq (lor f h.tt) a)) true (beq (lor c h.tt) a)) true (beq (land f h.tt) a)) true (beq h.tt a)) true (beq e.tt a)) true (beq d.tt a)) (fun _ _ _ _ _ _ _=>false) n) m) o) l
lemma M4 (h:Y)(f d e:ℕ)(g:W F):C3 h f d e (O g)=r4 h f d e g:=by cases g with| nil=>rfl| cons a t =>{cases t with| nil=>rfl| cons b j =>{cases j with| nil=>rfl| cons c i=>cases i<;>rfl}}
lemma Qn (f d e:ℕ){g:W F}(h:g.length=3):r4 false f d e g=r4 true f d e g:=by cases g with| nil=>simp at h| cons a t =>{cases t with| nil=>simp at h| cons b j =>{cases j with| nil=>simp at h| cons c i =>{cases i with| nil=>rfl| cons _ _=>simp at h}}}
def R3 (m i c x y:ℕ)(f:Y)(g:ℕ->ℕ->ℕ->V->Y)(h:ℕ->ℕ->ℕ->V->Y)(b:F)(t:W F)(q r:ℕ)(n:V):Y:=let a:=xor m b.tt;AA false (let d:=sub y b.c;AA false (AA false (AA false (AA false (AA false (L5 a t [] n fun o k l w p=>let e:=lor (lor q r) b.a0;AD false (fun a _=>AD false (fun v _=>AD false (fun u _=>let s:F:=⟨a,v,u,b.a0,b.s1,b.s0,b.b,b.a,b.c,b.nc⟩;AA (AA false (let j:=sub d b.c;AA false (AA false (AD false (fun j _=>h a j (lor b.a0 (lor b.s0 k)) (.cons s (lor b.s1 o) (lor b.s0 k) (lor l (land b.s1 o)) (lor a (lor b.tt w)) (.cons b o k l (lor b.tt w) p))) (add j 1)) (beq (lor e b.s0) i)) (beq (land j c) c)) f) true (AA false (AD false (fun d _=>g a d (lor b.a0 k) (.cons s o k l (lor a w) p)) (add d 1)) (beq e i))) (add (xor i b.hi) 1)) (add (xor i b.lo) 1)) (add a 1)) (AA true false (P4 a n))) (AA true false (beq a b.tt))) (AA true false (beq a m))) (AA true false (beq a 0))) (beq (land d c) c)) (A4 x b.tt a)
def H8 (i h g f n p:ℕ)(b:Y)(c d:ℕ->ℕ->ℕ->V->Y)(q:V)(a:W F)(o:ℕ):Y:=V.rec (fun _ _=>false) (fun l _ k _ _ j m e a=>AA (m (l::e) (lor a l.s0)) (AA (m (l::e) (lor a l.s0)) true (R3 i h g n p b c d l e a k j)) (beq (lor f l.s1) h)) q a o
def r3 (f g e d h i:ℕ)(a:Y)(b c:ℕ->ℕ->ℕ->V->Y)(j:V):Y:=H8 f g e d h i a b c j [] 0
abbrev f1:=F->F->ℕ->ℕ->W F->W F->V->ℕ->Y
abbrev n2:=F->F->ℕ->ℕ->ℕ->ℕ->W F->W F->V->ℕ->Y
abbrev C9:=F->F->W F->W F->V->ℕ->Y
def B0 (i:ℕ)(m n:f1)(q:F)(h g f:ℕ)(j:W F)(l:V)(o:W F)(p:ℕ):Y:=V.rec (fun _ _=>false) (fun d b _ _ _ e k c a=>AA (AA (k (d::c) (lor a d.s1)) (AA (k (d::c) (lor a d.s1)) true (n q d a b j c e (lor h d.tt))) (beq (lor (lor a b) (xor (lor g d.lo) (lor f d.hi))) i)) true (AA false (m q d a b j c e (land h d.tt)) (beq (lor (lor a b) (xor (land g d.lo) (land f d.hi))) i))) l o p
def K4 (k h:ℕ)(n:f1)(q:F)(d j i:ℕ)(l:W F)(m:V)(o:W F)(p:ℕ):Y:=V.rec (fun _ _=>false) (fun c e _ _ r g f b a=>AA (AA (AA (f (c::b) (lor a c.s1)) (AA (f (c::b) (lor a c.s1)) true (n q c a e l b g (lor d c.tt))) (beq (lor (lor a e) (xor (lor j c.lo) (lor i c.hi))) k)) (f (c::b) (lor a c.s1)) (ble (lor d c.tt) h)) false (ble (lor d r) h)) m o p
def T8 (j:ℕ)(m:f1)(p:F)(i h g:ℕ)(k:W F)(l:V)(n:W F)(o:ℕ):Y:=V.rec (fun _ _=>false) (fun d c _ _ _ e f b a=>AA (f (d::b) (lor a d.s1)) (AA (f (d::b) (lor a d.s1)) true (m p d a c k b e (lor i d.tt))) (beq (lor (lor a c) (xor (lor h d.lo) (lor g d.hi))) j)) l n o
def K3 (i l:ℕ)(p k:f1)(m:F)(f h g:ℕ)(j:W F)(o:V)(q:W F)(r:ℕ):Y:=V.rec (fun _ _=>false) (fun e b _ _ s d n c a=>AA (AA (AA (n (e::c) (lor a e.s1)) (AA (n (e::c) (lor a e.s1)) true (k m e a b j c d (lor f e.tt))) (beq (lor (lor a b) (xor (lor h e.lo) (lor g e.hi))) i)) true (AA (AA (AA false (p m e a b j c d (land f e.tt)) (beq (lor (lor a b) (xor (land h e.lo) (land g e.hi))) i)) false (ble (land f e.tt) l)) false (ble e.tt l))) (AA (T8 i k m f h g j d (e::c) (lor a e.s1)) (AA (T8 i k m f h g j d (e::c) (lor a e.s1)) true (k m e a b j c d (lor f e.tt))) (beq (lor (lor a b) (xor (lor h e.lo) (lor g e.hi))) i)) (ble s l)) o q r
def q1n (i l:ℕ)(o k:f1)(n:F)(e h g:ℕ)(j:W F)(m:V)(q:W F)(r:ℕ):Y:=V.rec (fun _ _=>false) (fun c a _ _ _ d p f b=>AA (p (c::f) (lor b c.s1)) true (AA (AA (AA false (k n c b a j f d (lor e c.tt)) (beq (lor (lor b a) (xor (lor h c.lo) (lor g c.hi))) i)) false (ble (lor e c.tt) l)) (AA (AA false (k n c b a j f d (lor e c.tt)) (beq (lor (lor b a) (xor (lor h c.lo) (lor g c.hi))) i)) true (AA false (o n c b a j f d (land e c.tt)) (beq (lor (lor b a) (xor (land h c.lo) (land g c.hi))) i))) (beq c.tt l))) m q r
def q1m (i k:ℕ)(l o:f1)(n:F)(e h g:ℕ)(j:W F)(m:V)(q:W F)(r:ℕ):Y:=V.rec (fun _ _=>false) (fun c a _ _ _ d p f b=>AA (AA (p (c::f) (lor b c.s1)) true (AA false (o n c b a j f d (lor e c.tt)) (beq (lor (lor b a) (xor (lor h c.lo) (lor g c.hi))) i))) true (AA (AA (AA (AA false (l n c b a j f d (land e c.tt)) (beq (lor (lor b a) (xor (land h c.lo) (land g c.hi))) i)) false (ble (land e c.tt) k)) false (ble c.tt k)) (AA false (l n c b a j f d (land e c.tt)) (beq (lor (lor b a) (xor (land h c.lo) (land g c.hi))) i)) (beq c.tt k))) m q r
def Dw (f:ℕ)(g h:f1)(k:V)(c:W F)(j:ℕ):Y:=V.rec (fun _ _=>false) (fun e _ _ _ _ d i b a=>AA (i (e::b) (lor a e.s1)) true (B0 f g h e e.tt e.lo e.hi b d [] a)) k c j
def Dx (e f:ℕ)(g h:f1)(l:V)(i:W F)(k:ℕ):Y:=V.rec (fun _ _=>false) (fun b _ _ _ _ c j d a=>AA (j (b::d) (lor a b.s1)) true (AA (AA (q1m e f g h b b.tt b.lo b.hi d c [] a) (q1n e f g h b b.tt b.lo b.hi d c [] a) (ble b.tt f)) (B0 e g h b b.tt b.lo b.hi d c [] a) (beq b.tt f))) l i k
def Dy (f e:ℕ)(i h:f1)(l:V)(g:W F)(k:ℕ):Y:=V.rec (fun _ _=>false) (fun a _ _ _ m c j d b=>AA (AA (j (a::d) (lor b a.s1)) true (AA (K3 f e i h a a.tt a.lo a.hi d c [] b) (K4 f e h a a.tt a.lo a.hi d c [] b) (ble a.tt e))) false (ble m e)) l g k
def V8 (a e:ℕ)(c d:f1)(g:V):Y:=AA (V.rec false (fun f _ _ _ _ b _=>AA (Dx a e c d g [] 0) (AA (Dy a e c d b [f] f.s1) true (B0 a c d f f.tt f.lo f.hi [] b [] 0)) (beq f.tt e)) g) (Dw a c d g [] 0) (beq e 0)
def j5 (e g:f1)(i:F)(f:W F)(m:V)(k:W F)(l:ℕ):Y:=V.rec (fun _ _=>false) (fun h d _ _ _ c j a b=>AA (AA (j (h::a) (lor b h.s1)) true (g i h b d f a c (lor i.tt h.tt))) true (e i h b d f a c (land i.tt h.tt))) m k l
def Eb (j:ℕ)(h f:f1)(i:F)(e:W F)(n:V)(l:W F)(m:ℕ):Y:=V.rec (fun _ _=>false) (fun g b _ _ _ a k c d=>AA (k (g::c) (lor d g.s1)) true (AA (AA (f i g d b e c a (lor i.tt g.tt)) false (ble (lor i.tt g.tt) j)) (AA (f i g d b e c a (lor i.tt g.tt)) true (h i g d b e c a (land i.tt g.tt))) (beq g.tt j))) n l m
def Ea (i:ℕ)(e j:f1)(h:F)(g:W F)(n:V)(l:W F)(m:ℕ):Y:=V.rec (fun _ _=>false) (fun f b _ _ _ a k c d=>AA (AA (k (f::c) (lor d f.s1)) true (j h f d b g c a (lor h.tt f.tt))) true (AA (AA (AA (e h f d b g c a (land h.tt f.tt)) false (ble (land h.tt f.tt) i)) false (ble f.tt i)) (e h f d b g c a (land h.tt f.tt)) (beq f.tt i))) n l m
def m5 (g:ℕ)(c:f1)(i:F)(h:W F)(m:V)(k:W F)(l:ℕ):Y:=V.rec (fun _ _=>false) (fun f e _ _ n d j a b=>AA (AA (j (f::a) (lor b f.s1)) true (AA (c i f b e h a d (lor i.tt f.tt)) false (ble (lor i.tt f.tt) g))) false (ble (lor i.tt n) g)) m k l
def C6 (c:f1)(k:F)(f:W F)(l:V)(i:W F)(j:ℕ):Y:=V.rec (fun _ _=>false) (fun g e _ _ _ d h a b=>AA (h (g::a) (lor b g.s1)) true (c k g b e f a d (lor k.tt g.tt))) l i j
def k6 (j:ℕ)(h d:f1)(i:F)(f:W F)(n:V)(l:W F)(m:ℕ):Y:=V.rec (fun _ _=>false) (fun g e _ _ o a k b c=>AA (AA (AA (k (g::b) (lor c g.s1)) true (d i g c e f b a (lor i.tt g.tt))) true (AA (AA (h i g c e f b a (land i.tt g.tt)) false (ble (land i.tt g.tt) j)) false (ble g.tt j))) (AA (C6 d i f a (g::b) (lor c g.s1)) true (d i g c e f b a (lor i.tt g.tt))) (ble o j)) n l m
def A8 (b d:f1)(j:V)(e:W F)(i:ℕ):Y:=V.rec (fun _ _=>false) (fun g _ _ _ _ f h c a=>AA (h (g::c) (lor a g.s1)) true (j5 b d g c f [] a)) j e i
def P7 (f:ℕ)(b c:f1)(k:V)(h:W F)(j:ℕ):Y:=V.rec (fun _ _=>false) (fun g _ _ _ _ d i e a=>AA (i (g::e) (lor a g.s1)) true (AA (AA (Ea f b c g e d [] a) (Eb f b c g e d [] a) (ble g.tt f)) (j5 b c g e d [] a) (beq g.tt f))) k h j
def A9 (f:ℕ)(g e:f1)(k:V)(h:W F)(j:ℕ):Y:=V.rec (fun _ _=>false) (fun c _ _ _ l b i d a=>AA (AA (i (c::d) (lor a c.s1)) true (AA (k6 f g e c d b [] a) (m5 f e c d b [] a) (ble c.tt f))) false (ble l f)) k h j
def q6 (d:ℕ)(a b:f1)(f:V):Y:=AA (V.rec false (fun e _ _ _ _ c _=>AA (P7 d a b f [] 0) (AA (A9 d a b c [e] e.s1) true (j5 a b e [] c [] 0)) (beq e.tt d)) f) (A8 a b f [] 0) (beq d 0)
def x6 (g j:n2)(k:F)(h:W F)(p:V)(m:W F)(o n:ℕ):Y:=V.rec (fun _ _ _=>false) (fun i f e _ _ d l a c b=>AA (AA (l (i::a) (lor c i.s1) (lor b i.s0)) true (j k i c f b e h a d (lor k.tt i.tt))) true (g k i c f b e h a d (land k.tt i.tt))) p m o n
def K9 (l:ℕ)(j i:n2)(k:F)(h:W F)(q:V)(n:W F)(p o:ℕ):Y:=V.rec (fun _ _ _=>false) (fun g c b _ _ a m d f e=>AA (m (g::d) (lor f g.s1) (lor e g.s0)) true (AA (AA (i k g f c e b h d a (lor k.tt g.tt)) false (ble (lor k.tt g.tt) l)) (AA (i k g f c e b h d a (lor k.tt g.tt)) true (j k g f c e b h d a (land k.tt g.tt))) (beq g.tt l))) q n p o
def K8 (k:ℕ)(g l:n2)(j:F)(i:W F)(q:V)(n:W F)(p o:ℕ):Y:=V.rec (fun _ _ _=>false) (fun h c b _ _ a m d f e=>AA (AA (m (h::d) (lor f h.s1) (lor e h.s0)) true (l j h f c e b i d a (lor j.tt h.tt))) true (AA (AA (AA (g j h f c e b i d a (land j.tt h.tt)) false (ble (land j.tt h.tt) k)) false (ble h.tt k)) (g j h f c e b i d a (land j.tt h.tt)) (beq h.tt k))) q n p o
def D1 (i:ℕ)(d:n2)(k:F)(j:W F)(p:V)(m:W F)(o n:ℕ):Y:=V.rec (fun _ _ _=>false) (fun h g f _ q e l a c b=>AA (AA (l (h::a) (lor c h.s1) (lor b h.s0)) true (AA (d k h c g b f j a e (lor k.tt h.tt)) false (ble (lor k.tt h.tt) i))) false (ble (lor k.tt q) i)) p m o n
def C7 (d:n2)(n:F)(i:W F)(o:V)(k:W F)(m l:ℕ):Y:=V.rec (fun _ _ _=>false) (fun h g f _ _ e j a c b=>AA (j (h::a) (lor c h.s1) (lor b h.s0)) true (d n h c g b f i a e (lor n.tt h.tt))) o k m l
def D0 (l:ℕ)(j e:n2)(k:F)(i:W F)(q:V)(n:W F)(p o:ℕ):Y:=V.rec (fun _ _ _=>false) (fun h g f _ r a m b d c=>AA (AA (AA (m (h::b) (lor d h.s1) (lor c h.s0)) true (e k h d g c f i b a (lor k.tt h.tt))) true (AA (AA (j k h d g c f i b a (land k.tt h.tt)) false (ble (land k.tt h.tt) l)) false (ble h.tt l))) (AA (C7 e k i a (h::b) (lor d h.s1) (lor c h.s0)) true (e k h d g c f i b a (lor k.tt h.tt))) (ble r l)) q n p o
def D2 (c e:n2)(i:V)(a:W F)(k j:ℕ):Y:=V.rec (fun _ _ _=>false) (fun g _ _ _ _ f h d b a=>AA (h (g::d) (lor b g.s1) (lor a g.s0)) true (x6 c e g d f [] b a)) i a k j
def K5 (g:ℕ)(c d:n2)(j:V)(a:W F)(l k:ℕ):Y:=V.rec (fun _ _ _=>false) (fun h _ _ _ _ e i f b a=>AA (i (h::f) (lor b h.s1) (lor a h.s0)) true (AA (AA (K8 g c d h f e [] b a) (K9 g c d h f e [] b a) (ble h.tt g)) (x6 c d h f e [] b a) (beq h.tt g))) j a l k
def D3 (g:ℕ)(h f:n2)(j:V)(a:W F)(l k:ℕ):Y:=V.rec (fun _ _ _=>false) (fun d _ _ _ m c i e b a=>AA (AA (i (d::e) (lor b d.s1) (lor a d.s0)) true (AA (D0 g h f d e c [] b a) (D1 g f d e c [] b a) (ble d.tt g))) false (ble m g)) j a l k
def q7 (d:ℕ)(a b:n2)(e:V):Y:=AA (V.rec false (fun f _ _ _ _ c _=>AA (K5 d a b e [] 0 0) (AA (D3 d a b c [f] f.s1 f.s0) true (x6 a b f [] c [] 0 0)) (beq f.tt d)) e) (D2 a b e [] 0 0) (beq d 0)
def t1 (j t:ℕ)(m n p q:f1)(l:F)(f i h:ℕ)(g:W F)(k:V)(r:W F)(s:ℕ):Y:=V.rec (fun _ _=>false) (fun e a _ _ _ c o d b=>AA (o (e::d) (lor b e.s1)) true (AA (AA (AA false (n l e b a g d c (lor f e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) true (AA false (m l e b a g d c (land f e.tt)) (beq (lor (lor b a) (xor (land i e.lo) (land h e.hi))) j))) (AA (q l e b a g d c (lor f e.tt)) true (p l e b a g d c (land f e.tt))) (beq e.tt t))) k r s
def G1 (k h r:ℕ)(m o:f1)(s:F)(b j i:ℕ)(g:W F)(l:V)(p:W F)(q:ℕ):Y:=V.rec (fun _ _=>false) (fun f a _ _ t e n d c=>AA (AA (n (f::d) (lor c f.s1)) true (AA (AA (AA false (m s f c a g d e (lor b f.tt)) (beq (lor (lor c a) (xor (lor j f.lo) (lor i f.hi))) k)) (o s f c a g d e (lor b f.tt)) (beq f.tt r)) false (ble (lor b f.tt) h))) false (ble (lor b t) h)) l p q
def Rt (j q:ℕ)(l n:f1)(r:F)(f i h:ℕ)(g:W F)(k:V)(o:W F)(p:ℕ):Y:=V.rec (fun _ _=>false) (fun e a _ _ _ d m c b=>AA (m (e::c) (lor b e.s1)) true (AA (AA false (l r e b a g c d (lor f e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) (n r e b a g c d (lor f e.tt)) (beq e.tt q))) k o p
def A3 (j k o:ℕ)(q m s n:f1)(l:F)(d i h:ℕ)(g:W F)(p:V)(t:W F)(u:ℕ):Y:=V.rec (fun _ _=>false) (fun e a _ _ v c r f b=>AA (AA (r (e::f) (lor b e.s1)) true (AA (AA (AA false (m l e b a g f c (lor d e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) true (AA (AA (AA false (q l e b a g f c (land d e.tt)) (beq (lor (lor b a) (xor (land i e.lo) (land h e.hi))) j)) false (ble (land d e.tt) k)) false (ble e.tt k))) (AA (n l e b a g f c (lor d e.tt)) true (AA (AA (s l e b a g f c (land d e.tt)) false (ble (land d e.tt) k)) false (ble e.tt k))) (beq e.tt o))) (AA (Rt j o m n l d i h g c (e::f) (lor b e.s1)) true (AA (AA false (m l e b a g f c (lor d e.tt)) (beq (lor (lor b a) (xor (lor i e.lo) (lor h e.hi))) j)) (n l e b a g f c (lor d e.tt)) (beq e.tt o))) (ble v k)) p t u
def Dm (f e j k:ℕ)(i g m h:f1)(p:V)(l:W F)(o:ℕ):Y:=V.rec (fun _ _=>false) (fun a _ _ _ q b n d c=>AA (AA (n (a::d) (lor c a.s1)) true (AA (AA (AA (K3 f e i g a a.tt a.lo a.hi d b [] c) (K4 f e g a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (AA (A3 f e j i g m h a a.tt a.lo a.hi d b [] c) (G1 f e j g h a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (beq a.tt k)) (AA (A3 f e k i g m h a a.tt a.lo a.hi d b [] c) (G1 f e k g h a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (beq a.tt j))) false (ble q e)) p l o
def Dl (e k l:ℕ)(f g i j:f1)(o:V)(h:W F)(n:ℕ):Y:=V.rec (fun _ _=>false) (fun b _ _ _ _ c m d a=>AA (m (b::d) (lor a b.s1)) true (AA (AA (B0 e f g b b.tt b.lo b.hi d c [] a) (t1 e k f g i j b b.tt b.lo b.hi d c [] a) (beq b.tt l)) (t1 e l f g i j b b.tt b.lo b.hi d c [] a) (beq b.tt k))) o h n
def Am (e q m n:ℕ)(k l o p:f1)(r:V):Y:=AA (V.rec false (fun d _ _ _ _ j _=>AA (q6 q (fun d h b a g f c i=>AA (AA (AA false (k d h b a g f c i) (beq (lor (lor b a) (xor (land d.lo h.lo) (land d.hi h.hi))) e)) (AA (AA false (k d h b a g f c i) (beq (lor (lor b a) (xor (land d.lo h.lo) (land d.hi h.hi))) e)) (o d h b a g f c i) (beq h.tt m)) (beq d.tt n)) (AA (AA false (k d h b a g f c i) (beq (lor (lor b a) (xor (land d.lo h.lo) (land d.hi h.hi))) e)) (o d h b a g f c i) (beq h.tt n)) (beq d.tt m)) (fun d h b a g f c i=>AA (AA (AA false (l d h b a g f c i) (beq (lor (lor b a) (xor (lor d.lo h.lo) (lor d.hi h.hi))) e)) (AA (AA false (l d h b a g f c i) (beq (lor (lor b a) (xor (lor d.lo h.lo) (lor d.hi h.hi))) e)) (p d h b a g f c i) (beq h.tt m)) (beq d.tt n)) (AA (AA false (l d h b a g f c i) (beq (lor (lor b a) (xor (lor d.lo h.lo) (lor d.hi h.hi))) e)) (p d h b a g f c i) (beq h.tt n)) (beq d.tt m)) r) (AA (Dm e q m n k l o p j [d] d.s1) true (AA (AA (B0 e k l d d.tt d.lo d.hi [] j [] 0) (t1 e m k l o p d d.tt d.lo d.hi [] j [] 0) (beq d.tt n)) (t1 e n k l o p d d.tt d.lo d.hi [] j [] 0) (beq d.tt m))) (beq d.tt q)) r) (Dl e m n k l o p r [] 0) (beq q 0)
def Dk (g e h:ℕ)(l j k f:f1)(o:V)(i:W F)(n:ℕ):Y:=V.rec (fun _ _=>false) (fun a _ _ _ p b m d c=>AA (AA (m (a::d) (lor c a.s1)) true (AA (AA (A3 g e h l j k f a a.tt a.lo a.hi d b [] c) (G1 g e h j f a a.tt a.lo a.hi d b [] c) (ble a.tt e)) (AA (k6 e k f a d b [] c) (m5 e f a d b [] c) (ble a.tt e)) (beq a.tt h))) false (ble p e)) o i n
def Dj (i h:ℕ)(j k f g:f1)(n:V)(e:W F)(m:ℕ):Y:=V.rec (fun _ _=>false) (fun d _ _ _ _ c l b a=>AA (l (d::b) (lor a d.s1)) true (AA (t1 i h j k f g d d.tt d.lo d.hi b c [] a) (j5 f g d b c [] a) (beq d.tt h))) n e m
def Al (h p g:ℕ)(n o l m:f1)(q:V):Y:=AA (V.rec false (fun d _ _ _ _ j _=>AA (q6 p (fun d k c a f e b i=>AA (AA (AA false (n d k c a f e b i) (beq (lor (lor c a) (xor (land d.lo k.lo) (land d.hi k.hi))) h)) (l d k c a f e b i) (beq k.tt g)) (l d k c a f e b i) (beq d.tt g)) (fun d k c a f e b i=>AA (AA (AA false (o d k c a f e b i) (beq (lor (lor c a) (xor (lor d.lo k.lo) (lor d.hi k.hi))) h)) (m d k c a f e b i) (beq k.tt g)) (m d k c a f e b i) (beq d.tt g)) q) (AA (Dk h p g n o l m j [d] d.s1) true (AA (t1 h g n o l m d d.tt d.lo d.hi [] j [] 0) (j5 l m d [] j [] 0) (beq d.tt g))) (beq d.tt p)) q) (Dj h g n o l m q [] 0) (beq p 0)
def W4 (g:ℕ)(l m:C9)(q:F)(j f i:ℕ)(h:W F)(k:V)(o:W F)(p:ℕ):Y:=V.rec (fun _ _=>false) (fun a _ e _ _ d n b c=>AA (AA (n (a::b) (lor c a.s0)) true (AA false (m q a h b d (lor j a.tt)) (beq (lor (lor c e) (land (lor f a.lo) (xor (lor f a.lo) (lor i a.hi)))) g))) true (AA false (l q a h b d (land j a.tt)) (beq (lor (lor c e) (land (land f a.lo) (xor (land f a.lo) (land i a.hi)))) g))) k o p
def Dq (j h:ℕ)(m:C9)(q:F)(e i p:ℕ)(k:W F)(l:V)(n:W F)(o:ℕ):Y:=V.rec (fun _ _=>false) (fun c _ g _ r f d a b=>AA (AA (AA (d (c::a) (lor b c.s0)) (AA (d (c::a) (lor b c.s0)) true (m q c k a f (lor e c.tt))) (beq (lor (lor b g) (land (lor i c.lo) (xor (lor i c.lo) (lor p c.hi)))) j)) (d (c::a) (lor b c.s0)) (ble (lor e c.tt) h)) false (ble (lor e r) h)) l n o
def Ak (h:ℕ)(k:C9)(p:F)(o g n:ℕ)(i:W F)(j:V)(l:W F)(m:ℕ):Y:=V.rec (fun _ _=>false) (fun c _ e _ _ d f a b=>AA (f (c::a) (lor b c.s0)) (AA (f (c::a) (lor b c.s0)) true (k p c i a d (lor o c.tt))) (beq (lor (lor b e) (land (lor g c.lo) (xor (lor g c.lo) (lor n c.hi)))) h)) j l m
def Dp (g l:ℕ)(o k:C9)(n:F)(i e j:ℕ)(h:W F)(m:V)(q:W F)(r:ℕ):Y:=V.rec (fun _ _=>false) (fun a _ f _ s b p c d=>AA (AA (AA (p (a::c) (lor d a.s0)) true (AA false (k n a h c b (lor i a.tt)) (beq (lor (lor d f) (land (lor e a.lo) (xor (lor e a.lo) (lor j a.hi)))) g))) true (AA (AA (AA false (o n a h c b (land i a.tt)) (beq (lor (lor d f) (land (land e a.lo) (xor (land e a.lo) (land j a.hi)))) g)) false (ble (land i a.tt) l)) false (ble a.tt l))) (AA (Ak g k n i e j h b (a::c) (lor d a.s0)) true (AA false (k n a h c b (lor i a.tt)) (beq (lor (lor d f) (land (lor e a.lo) (xor (lor e a.lo) (lor j a.hi)))) g))) (ble s l)) m q r
def Ds (f e:ℕ)(h g:C9)(j:V)(b:W F)(k:ℕ):Y:=V.rec (fun _ _=>false) (fun a _ _ _ l c i d b=>AA (AA (i (a::d) (lor b a.s0)) true (AA (Dp f e h g a a.tt a.lo a.hi d c [] b) (Dq f e g a a.tt a.lo a.hi d c [] b) (ble a.tt e))) false (ble l e)) j b k
def Dr (e:ℕ)(f g:C9)(i:V)(a:W F)(j:ℕ):Y:=V.rec (fun _ _=>false) (fun d _ _ _ _ c h b a=>AA (h (d::b) (lor a d.s0)) true (W4 e f g d d.tt d.lo d.hi b c [] a)) i a j
def M6 (o d b s:ℕ)(a:ℕ->ℕ->ℕ->V->Y):C9:=fun k l q p j m=>let c:=sub s (lor (land k.a l.nc) (land l.a k.nc));AA false (r8 m k l q p j fun u t n v r=>let e:=land k.lo l.lo;let g:=land k.hi l.hi;let f:=xor e g;let h:=land e f;o6 b m e g h f (xor f h) k l fun i=>AD false (fun c _=>a i.tt c o (.cons i u t n (lor i.tt v) r)) (add c 1)) (beq (land c d) d)
def M8 (j p d b t:ℕ)(a:ℕ->ℕ->ℕ->V->Y):C9:=fun l m r q k n=>let c:=sub t (lor (land l.b m.nc) (land m.b l.nc));AA false (r9 j n l m r q k fun v u o w s=>let e:=lor l.lo m.lo;let g:=lor l.hi m.hi;let f:=xor e g;let h:=land e f;o7 b n e g h f (xor f h) l m fun i=>AD false (fun c _=>a i.tt c p (.cons i v u o (lor i.tt w) s)) (add c 1)) (beq (land c d) d)
def Y1 (r b g c o s:ℕ)(a:ℕ->ℕ->ℕ->V->Y)(p:V):Y:=let m:=M6 b g c s a;let n:=M8 r b g c s a;AA (V.rec false (fun d _ _ _ _ k _=>AA (q7 o (fun d l _ _ i f j h e q=>AA false (m d l j h e q) (beq (lor (lor i f) (land (land d.lo l.lo) (xor (land d.lo l.lo) (land d.hi l.hi)))) b)) (fun d l _ _ i f j h e q=>AA false (n d l j h e q) (beq (lor (lor i f) (land (lor d.lo l.lo) (xor (lor d.lo l.lo) (lor d.hi l.hi)))) b)) p) (AA (Ds b o m n k [d] d.s0) true (W4 b m n d d.tt d.lo d.hi [] k [] 0)) (beq d.tt o)) p) (Dr b m n p [] 0) (beq o 0)
def N2 (c a t:ℕ)(g:ℕ->ℕ->ℕ->ℕ->V->Y):f1:=fun l m _ _ r q k p=>let b:=sub t (lor (land l.a m.nc) (land m.a l.nc));AA false (r8 p l m r q k fun o n h u s=>let e:=land l.lo m.lo;let i:=land l.hi m.hi;let f:=xor e i;let j:=land e f;o6 a p e i j f (xor f j) l m fun d=>AD false (fun b _=>g d.tt b (lor d.s0 n) (lor h (land d.s1 o)) (.cons d o n h (lor d.tt u) s)) (add b 1)) (beq (land b c) c)
def O2 (k c a u:ℕ)(g:ℕ->ℕ->ℕ->ℕ->V->Y):f1:=fun m n _ _ s r l q=>let b:=sub u (lor (land m.b n.nc) (land n.b m.nc));AA false (r9 k q m n s r l fun p o h v t=>let e:=lor m.lo n.lo;let i:=lor m.hi n.hi;let f:=xor e i;let j:=land e f;o7 a q e i j f (xor f j) m n fun d=>AD false (fun b _=>g d.tt b (lor d.s0 o) (lor h (land d.s1 p)) (.cons d p o h (lor d.tt v) t)) (add b 1)) (beq (land b c) c)
def Z7 (n f b:ℕ)(i:ℕ->ℕ->ℕ->V->Y)(a0 b0 a:F)(j:ℕ)(p o:W F)(h:V)(v x q z e:ℕ):Y:=let c:=sub x a.c;AA false (let d:=land q e;let g:=xor e d;AA false (AA false (r8 v a0 b0 p o h fun r u l c0 y=>o6 b v q z d e g a0 b0 fun k=>let w:=lor a.s1 r;let m:=lor a.s0 u;let s:=lor l (land a.s1 r);let t:=lor a.tt c0;AD false (fun c _=>i k.tt c (lor k.s0 m) (.cons k w m s (lor k.tt t) (.cons a r u l t y))) (add c 1)) (Q1 n d e g a p o h)) (s9 n j d g a.s0 a.a0)) (beq (land c f) f)
def Ab (s n f b:ℕ)(i:ℕ->ℕ->ℕ->V->Y)(b0 c0 a:F)(j:ℕ)(p o:W F)(h:V)(w y q a0 e:ℕ):Y:=let c:=sub y a.c;AA false (let d:=land q e;let g:=xor e d;AA false (AA false (r9 s w b0 c0 p o h fun r v l d0 z=>o7 b w q a0 d e g b0 c0 fun k=>let x:=lor a.s1 r;let m:=lor a.s0 v;let t:=lor l (land a.s1 r);let u:=lor a.tt d0;AD false (fun c _=>i k.tt c (lor k.s0 m) (.cons k x m t (lor k.tt u) (.cons a r v l u z))) (add c 1)) (Q1 n d e g a p o h)) (s9 n j d g a.s0 a.a0)) (beq (land c f) f)
def Gi (f d c:ℕ)(b:ℕ->ℕ->ℕ->V->Y)(k l:F)(z y:W F)(u:V)(x a0 p c0 h:ℕ):Y:=let a:=sub (sub a0 k.c) l.c;AA false (let g:=land p h;AA false (r8 x k l z y u fun r w o d0 b0=>o6 c x p c0 g h (xor h g) k l fun q=>let e:=lor l.s1 r;let n:=lor l.s0 w;let i:=lor o (land l.s1 r);let v:=lor l.tt d0;let t:=lor k.s1 e;let s:=lor k.s0 n;let j:=lor i (land k.s1 e);let m:=lor k.tt v;AD false (fun a _=>b q.tt a f (.cons q t s j (lor q.tt m) (.cons k e n i m (.cons l r w o v b0)))) (add a 1)) (beq (lor f g) f)) (beq (land a d) d)
def Gn (u f d c:ℕ)(b:ℕ->ℕ->ℕ->V->Y)(k l:F)(a0 z:W F)(v:V)(y b0 p d0 h:ℕ):Y:=let a:=sub (sub b0 k.c) l.c;AA false (let g:=land p h;AA false (r9 u y k l a0 z v fun r x o e0 c0=>o7 c y p d0 g h (xor h g) k l fun q=>let e:=lor l.s1 r;let n:=lor l.s0 x;let i:=lor o (land l.s1 r);let w:=lor l.tt e0;let t:=lor k.s1 e;let s:=lor k.s0 n;let j:=lor i (land k.s1 e);let m:=lor k.tt w;AD false (fun a _=>b q.tt a f (.cons q t s j (lor q.tt m) (.cons k e n i m (.cons l r x o w c0)))) (add a 1)) (beq (lor f g) f)) (beq (land a d) d)
def H1 (f b a b0:ℕ)(o:Y)(l:ℕ->ℕ->ℕ->V->Y)(k:ℕ->ℕ->ℕ->V->Y)(t:ℕ->ℕ->ℕ->ℕ->V->Y):f1:=fun p q z w n m h s=>let c:=sub b0 (lor (land p.a q.nc) (land q.a p.nc));AA false (let g:=land p.lo q.lo;let j:=land p.hi q.hi;let d:=xor g j;let e:=lor z w;let i:=lor e d;AA (AA (AA (AA false (Gi f b a l p q n m h s c g j d) o) true (AA false (Z7 f b a k p q q e n m h s c g j d) (beq (lor i q.s1) f))) true (AA false (Z7 f b a k p q p e n m h s c g j d) (beq (lor i p.s1) f))) true (AA false (r8 s p q n m h fun y x u c0 a0=>let v:=land g d;o6 a s g j v d (xor d v) p q fun r=>AD false (fun c _=>t r.tt c (lor r.s0 x) (lor u (land r.s1 y)) (.cons r y x u (lor r.tt c0) a0)) (add c 1)) (beq i f))) (beq (land c b) b)
def H3 (h f b a c0:ℕ)(p:Y)(m:ℕ->ℕ->ℕ->V->Y)(l:ℕ->ℕ->ℕ->V->Y)(u:ℕ->ℕ->ℕ->ℕ->V->Y):f1:=fun q r a0 x o n i t=>let c:=sub c0 (lor (land q.b r.nc) (land r.b q.nc));AA false (let g:=lor q.lo r.lo;let k:=lor q.hi r.hi;let d:=xor g k;let e:=lor a0 x;let j:=lor e d;AA (AA (AA (AA false (Gn h f b a m q r o n i t c g k d) p) true (AA false (Ab h f b a l q r r e o n i t c g k d) (beq (lor j r.s1) f))) true (AA false (Ab h f b a l q r q e o n i t c g k d) (beq (lor j q.s1) f))) true (AA false (r9 h t q r o n i fun z y v d0 b0=>let w:=land g d;o7 a t g k w d (xor d w) q r fun s=>AD false (fun c _=>u s.tt c (lor s.s0 y) (lor v (land s.s1 z)) (.cons s z y v (lor s.tt d0) b0)) (add c 1)) (beq j f))) (beq (land c b) b)
def Aq (h e c b u g t k i:ℕ)(a:ℕ->ℕ->ℕ->V->Y)(m:ℕ->ℕ->ℕ->ℕ->V->Y)(f:ℕ->ℕ->ℕ->V->Y)(d:ℕ->ℕ->ℕ->ℕ->V->Y)(j:V):Y:=let n:=N2 c b i d;let o:=O2 h c b i d;let l (k' i' s0' j'):=m k' i' u s0' j';AA (let p:=H1 e c b i false a f d;let q:=H3 h e c b i false a f d;AD false (fun s _=>W7 s (AA (r3 h e c g k i true l a j) true (q6 k p q j)) (fun r=>AA (r3 h e c g k i true l a j) true (Al e k r n o p q j)) (fun r v=>Am e k r v n o p q j) (V8 e k n o j) j) (add (xor e t) 1)) (AA (r3 h e c g k i true l a j) true (q6 k (H1 e c b i true a f d) (H3 h e c b i true a f d) j)) (beq g e)
def An (g f b x:ℕ)(k:ℕ->ℕ->ℕ->V->Y):f1:=fun q r v p n m j t=>let c:=sub x (lor (land q.a r.nc) (land r.a q.nc));AA false (let i:=land q.lo r.lo;let o:=land q.hi r.hi;let e:=xor i o;let d:=land i e;let h:=xor e d;let a:=lor v p;AA false (AA false (r8 t q r n m j fun y s u z w=>o6 b t i o d e h q r fun l=>AD false (fun c _=>k l.tt c (lor l.s0 s) (.cons l y s u (lor l.tt z) w)) (add c 1)) (L1 g d e h n m j)) (AA (beq (lor a h) g) true (beq (lor a d) g))) (beq (land c f) f)
def Cb (p g f b y:ℕ)(k:ℕ->ℕ->ℕ->V->Y):f1:=fun r s w q n m j u=>let c:=sub y (lor (land r.b s.nc) (land s.b r.nc));AA false (let i:=lor r.lo s.lo;let o:=lor r.hi s.hi;let e:=xor i o;let d:=land i e;let h:=xor e d;let a:=lor w q;AA false (AA false (r9 p u r s n m j fun z t v a0 x=>o7 b u i o d e h r s fun l=>AD false (fun c _=>k l.tt c (lor l.s0 t) (.cons l z t v (lor l.tt a0) x)) (add c 1)) (L1 g d e h n m j)) (AA (beq (lor a h) g) true (beq (lor a d) g))) (beq (land c f) f)
def Q9 (j0 h a t s0 n0:ℕ)(k:ℕ->ℕ->ℕ->V->Y)(f0:ℕ->ℕ->ℕ->V->Y)(t0:V):Y:=let b0 (k0:Y)(m n:F)(x r w q:ℕ)(p o:W F)(e:V)(v c a0 e0:ℕ):Y:=let j:=xor a0 e0;let i:=land a0 j;let c0:=lor (lor w q) i;let d0 (u:ℕ)(u0:F->ℕ->ℕ->ℕ->ℕ->V->Y):Y:=AA (r8 v m n p o e fun g l b g0 f=>o6 t v a0 e0 i j u m n fun d=>u0 d g l b g0 f) (r9 j0 v m n p o e fun g l b g0 f=>o7 t v a0 e0 i j u m n fun d=>u0 d g l b g0 f) k0;AA (AA (AA false (let z:=sub c n.c;AA false (d0 (xor j i) fun d g l b g0 f=>let r0:=lor n.s1 g;let q0:=lor n.s0 l;let i0:=lor b (land n.s1 g);let m0:=lor n.tt g0;AD false (fun z _=>k d.tt z h (.cons d r0 q0 i0 (lor d.tt m0) (.cons n g l b m0 f))) (add z 1)) (beq (land z a) a)) (beq (lor c0 n.s0) h)) true (AA false (let y:=sub c m.c;AA false (d0 (xor j i) fun d g l b g0 f=>let p0:=lor m.s1 g;let o0:=lor m.s0 l;let h0:=lor b (land m.s1 g);let l0:=lor m.tt g0;AD false (fun y _=>k d.tt y h (.cons d p0 o0 h0 (lor d.tt l0) (.cons m g l b l0 f))) (add y 1)) (beq (land y a) a)) (beq (lor c0 m.s0) h))) true (let s:=lor x r;AA false (let u:=xor j i;AA false (AA false (d0 u fun d g l b g0 f=>AD false (fun c _=>f0 d.tt c (lor d.s0 l) (.cons d g l b (lor d.tt g0) f)) (add c 1)) (L1 h i j u p o e)) (AA (beq (lor s u) h) true (beq (lor s i) h))) (beq (lor s j) h));q7 s0 (fun m n x r w q p o e v=>let c:=sub n0 (lor (land m.a n.nc) (land n.a m.nc));AA false (b0 false m n x r w q p o e v c (land m.lo n.lo) (land m.hi n.hi)) (beq (land c a) a)) (fun m n x r w q p o e v=>let c:=sub n0 (lor (land m.b n.nc) (land n.b m.nc));AA false (b0 true m n x r w q p o e v c (lor m.lo n.lo) (lor m.hi n.hi)) (beq (land c a) a)) t0
def Ap (g e c b f i h:ℕ)(a:ℕ->ℕ->ℕ->V->Y)(d:ℕ->ℕ->ℕ->V->Y)(j:V):Y:=AA (r3 g e c f i h false a a j) true (AA (V8 e i (An e c b h d) (Cb g e c b h d) j) (Q9 g e c b i h a d j) (beq f e))
def V7 (s0 y e m l0:ℕ)(s t0:Y)(k0:ℕ->ℕ->ℕ->V->Y)(l:ℕ->ℕ->ℕ->ℕ->V->Y)(h:ℕ->ℕ->ℕ->ℕ->V->Y)(u0:Y)(t u:F)(x0 v0:ℕ)(q0 p0:W F)(j0:V)(m0 p a0 f0:ℕ):Y:=let x:=xor a0 f0;let r:=lor (lor x0 v0) x;let z (y0:F->ℕ->ℕ->ℕ->ℕ->V->Y):Y:=let g0:=land a0 x;let r0:=xor x g0;AA (r8 m0 t u q0 p0 j0 fun c g b c0 d=>o6 m m0 a0 f0 g0 x r0 t u fun a=>y0 a c g b c0 d) (r9 s0 m0 t u q0 p0 j0 fun c g b c0 d=>o7 m m0 a0 f0 g0 x r0 t u fun a=>y0 a c g b c0 d) u0;AA (AA (AA (let i:=sub (sub p t.c) u.c;AA false (z fun a c g b c0 d=>let o:=lor u.s1 c;let n:=lor u.s0 g;let j:=lor b (land u.s1 c);let d0:=lor u.tt c0;let h0:=lor t.s1 o;let q:=lor t.s0 n;let b0:=lor j (land t.s1 o);let n0:=lor t.tt d0;let k:=lor b0 (land a.s1 h0);let f:=V.cons a h0 q b0 (lor a.tt n0) (.cons t o n j n0 (.cons u c g b d0 d));AD false (fun i _=>AA (AA (h a.tt i (succ l0) (lor a.s0 q) f) (l a.tt i (lor a.s0 q) k f) t0) (AA false (k0 a.tt i (lor a.s0 q) f) (M5 y f)) s) (add i 1)) (beq (land i e) e)) true (AA false (let w:=sub p u.c;AA false (z fun a c g b c0 d=>let o:=lor u.s1 c;let n:=lor u.s0 g;let j:=lor b (land u.s1 c);let d0:=lor u.tt c0;let k:=lor j (land a.s1 o);let f:=V.cons a o n j (lor a.tt d0) (.cons u c g b d0 d);AD false (fun w _=>AA (h a.tt w l0 (lor a.s0 n) f) (l a.tt w (lor a.s0 n) k f) s) (add w 1)) (beq (land w e) e)) (beq (lor r u.s1) y))) true (AA false (let v:=sub p t.c;AA false (z fun a c g b c0 d=>let o0:=lor t.s1 c;let e0:=lor t.s0 g;let i0:=lor b (land t.s1 c);let w0:=lor t.tt c0;let k:=lor i0 (land a.s1 o0);let f:=V.cons a o0 e0 i0 (lor a.tt w0) (.cons t c g b w0 d);AD false (fun v _=>AA (h a.tt v l0 (lor a.s0 e0) f) (l a.tt v (lor a.s0 e0) k f) s) (add v 1)) (beq (land v e) e)) (beq (lor r t.s1) y))) true (AA false (z fun a c g b c0 d=>AD false (fun p _=>h a.tt p (sub l0 1) (lor a.s0 g) (.cons a c g b (lor a.tt c0) d)) (add p 1)) (beq r y))
def N3 (j s a b d p x n i:ℕ)(c:ℕ->ℕ->ℕ->ℕ->V->Y)(f:ℕ->ℕ->ℕ->V->Y)(g:ℕ->ℕ->ℕ->ℕ->V->Y)(h:ℕ->ℕ->ℕ->ℕ->V->Y)(o:V):Y:=let m:=beq (succ (succ p)) d;let w:=beq (succ (succ (succ p))) d;AA (r3 j s a x n i true (fun n' i' y' o'=>c n' i' p y' o') (fun n' i' y' o'=>c n' i' (succ p) y' o') o) true (q6 n (fun q r u l v t k z=>let e:=sub i (lor (land q.a r.nc) (land r.a q.nc));AA false (V7 j s a b p m w f g h false q r u l v t k z e (land q.lo r.lo) (land q.hi r.hi)) (beq (land e a) a)) (fun q r u l v t k z=>let e:=sub i (lor (land q.b r.nc) (land r.b q.nc));AA false (V7 j s a b p m w f g h true q r u l v t k z e (lor q.lo r.lo) (lor q.hi r.hi)) (beq (land e a) a)) o)
def H0 (u0 n a r m c0 a1 x0:ℕ)(h:ℕ->ℕ->ℕ->V->Y)(d:ℕ->ℕ->ℕ->ℕ->V->Y)(b1:V):Y:=let u:=beq c0 m;let j0:=beq (succ c0) m;let i0 (v0:Y)(i j:F)(z q:ℕ)(t s:W F)(l:V)(x e f0 m0:ℕ):Y:=let h0:=xor f0 m0;let g0:=land f0 h0;let w:=lor (lor z q) g0;let e0 (c1:F->ℕ->ℕ->ℕ->ℕ->V->Y):Y:=let r0:=xor h0 g0;AA (r8 x i j t s l fun f k c k0 g=>o6 r x f0 m0 g0 h0 r0 i j fun b=>c1 b f k c k0 g) (r9 u0 x i j t s l fun f k c k0 g=>o7 r x f0 m0 g0 h0 r0 i j fun b=>c1 b f k c k0 g) v0;AA (AA (AA (AA false (let p:=sub (sub e i.c) j.c;AA false (e0 fun b f k c k0 g=>let y:=lor j.s1 f;let d0:=lor j.s0 k;let v:=lor c (land j.s1 f);let l0:=lor j.tt k0;let s0:=lor i.s1 y;let n0:=lor i.s0 d0;let o0:=lor v (land i.s1 y);let p0:=lor i.tt l0;let o:=V.cons b s0 n0 o0 (lor b.tt p0) (.cons i y d0 v p0 (.cons j f k c l0 g));let q0:=lor b.s0 n0;AD false (fun p _=>AA (d b.tt p (succ c0) q0 o) (h b.tt p q0 o) j0) (add p 1)) (beq (land p a) a)) (ble (succ c0) m)) true (AA false (let b0:=sub e j.c;AA false (e0 fun b f k c k0 g=>let y:=lor j.s1 f;let d0:=lor j.s0 k;let v:=lor c (land j.s1 f);let l0:=lor j.tt k0;let o:=V.cons b y d0 v (lor b.tt l0) (.cons j f k c l0 g);AD false (fun b0 _=>AA (d b.tt b0 c0 n o) (h b.tt b0 n o) u) (add b0 1)) (beq (land b0 a) a)) (beq (lor w j.s0) n))) true (AA false (let a0:=sub e i.c;AA false (e0 fun b f k c k0 g=>let z0:=lor i.s1 f;let y0:=lor i.s0 k;let t0:=lor c (land i.s1 f);let w0:=lor i.tt k0;let o:=V.cons b z0 y0 t0 (lor b.tt w0) (.cons i f k c w0 g);AD false (fun a0 _=>AA (d b.tt a0 c0 n o) (h b.tt a0 n o) u) (add a0 1)) (beq (land a0 a) a)) (beq (lor w i.s0) n))) true (AA false (e0 fun b f k c k0 g=>AD false (fun e _=>d b.tt e (sub c0 1) n (.cons b f k c (lor b.tt k0) g)) (add e 1)) (beq w n));q7 a1 (fun i j _ _ z q t s l x=>let e:=sub x0 (lor (land i.a j.nc) (land j.a i.nc));AA false (i0 false i j z q t s l x e (land i.lo j.lo) (land i.hi j.hi)) (beq (land e a) a)) (fun i j _ _ z q t s l x=>let e:=sub x0 (lor (land i.b j.nc) (land j.b i.nc));AA false (i0 true i j z q t s l x e (lor i.lo j.lo) (lor i.hi j.hi)) (beq (land e a) a)) b1
structure q17 where
 fTight:ℕ->ℕ->ℕ->V->Y
 fMono :ℕ->ℕ->ℕ->ℕ->V->Y
 fD0 :ℕ->ℕ->ℕ->V->Y
 fD1 :ℕ->ℕ->ℕ->ℕ->V->Y
 fD2 :ℕ->ℕ->ℕ->ℕ->V->Y
def e9 (e b g i f:ℕ):ℕ->q17:=let c:=shiftRight f 5;AD ⟨fun _ _ _ d=>C3 false e b g d,fun _ _ _ _ d=>C3 false e b g d,fun _ _ _ d=>C3 true e b g d,fun _ _ _ _ d=>C3 true e b g d,fun _ _ _ _ d=>C3 true e b g d⟩ (fun p h=>let n:=succ (succ p);let j:=succ n;⟨fun k l a d=>AA false (Y1 e i f c k l h.fTight d) (beq a i),fun k l m a d=>AA (AA false (H0 e i f c j m k l h.fTight h.fMono d) (beq a i)) true (AA false (E2 b d) (beq m 1)),fun k l a d=>Ap e i f c a k l h.fTight h.fD0 d,fun k l a o d=>Aq e i f c n a o k l h.fTight h.fMono h.fD0 h.fD1 d,fun k l m a d=>AA (N3 e i f c j m a k l h.fMono h.fD0 h.fD1 h.fD2 d) true (AA false (E2 b d) (beq m 1))⟩)
def d6 (m j l o n:ℕ)(k:ℕ)(nb:Y)(ls pz:ℕ)(ws:W F):Y:=AD (j8 j ws) (fun g _=>AD (u5 nb j l ws) (fun h _=>AD (r4 nb m j l ws) (fun i _=>let d:=e9 m j l o n (succ i);let c:=W6 ws;let b:=succ (succ (succ i));AA (AA false (Cd ws fun _ a f _ e=>AA (AA (d.fMono ls pz c a e) (d.fTight ls pz a e) (beq c (succ b))) (AA (AA (AA (d.fD2 ls pz c a e) (d.fD1 ls pz a f e) (beq (succ c) b)) (d.fD0 ls pz a e) (beq c b)) (d.fTight ls pz a e) (beq c (succ b))) nb) (ble c (succ b))) true (j8 j ws)) h) g) k
def w5 (a:ℕ)(e d:Y)(b c:ℕ)(f:W F):W g6:=if e then (if beq (C false f) a then [⟨b,c,f⟩] else []) else if d then (if h8 a f then [⟨b,c,f⟩] else []) else [⟨b,c,f⟩]
def m7 (x c b:ℕ)(n:Y)(a d e0 z:ℕ)(a0:W F)(g h:F)(f0 g0 t:ℕ)(d0 y:W F)(e:Y):W g6:=let k:=if e then lor g.tt h.tt else land g.tt h.tt;if !i8 e0 g.tt h.tt k then [] else let l:=if e then sub z (lor (land g.b h.nc) (land h.b g.nc)) else sub z (lor (land g.a h.nc) (land h.a g.nc));if !beq (land l b) b then [] else if !(if e then E5 x k a0 else E1 k a0) then [] else let h0:=if e then land g.a h.a else lor g.a h.a;let i0:=if e then lor g.b h.b else land g.b h.b;let b0:=lor h0 i0;let m:=shiftRight b 5;let c0:=xor m b0;let q:=if e then lor g.lo h.lo else land g.lo h.lo;let w:=if e then lor g.hi h.hi else land g.hi h.hi;let p:=xor q w;let i:=land q p;let o:=xor p i;let s:F:=⟨k,q,w,i,p,o,h0,i0,b0,c0⟩;let f:=lor t (C n y);let j:=lor f (if n then p else i);(if ble (sub d 1) a&&beq j c&&(!(n&&beq d a)||(beq (lor f i) c||beq (lor f o) c)) then w5 c false (n&&beq d a) k l (s::d0) else [])++(let u:=sub l g.c;if ble d a&&beq (land u b) b&&((n&&beq d a)||beq (lor j f0) c)&&(!(n&&beq (succ d) a)||s9 c f i o g.s0 g.a0) then w5 c (n&&beq d a) (n&&beq (succ d) a) k u (s::g::d0) else [])++(let v:=sub l h.c;if ble d a&&beq (land v b) b&&((n&&beq d a)||beq (lor j g0) c)&&(!(n&&beq (succ d) a)||s9 c f i o h.s0 h.a0) then w5 c (n&&beq d a) (n&&beq (succ d) a) k v (s::h::d0) else [])++(let r:=sub (sub l g.c) h.c;if ble (succ d) a&&beq (land r b) b then w5 c (n&&beq (succ d) a) (n&&beq (succ (succ d)) a) k r (s::g::h::d0) else [])
def C1 (h i f:ℕ)(d:Y)(e sz ls pz:ℕ)(ws:W F)(a:F)(sa:ℕ)(j:W F) :
  W F->W F->ℕ->W g6
|[],_,_=>[]
|b::g,k,pmCut =>
  let sb:=d8 d b
  let r:=T j k g
  m7 h i f d e sz ls pz ws a b sa sb pmCut r g false ++
  m7 h i f d e sz ls pz ws a b sa sb pmCut r g true ++
  C1 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def l9 (g i f:ℕ)(d:Y)(e sz ls pz:ℕ)(ws:W F):W F->W F->ℕ->W g6
|[],_,_=>[]
|a::rest,h,preCut =>
  let sa:=d8 d a
  C1 g i f d e sz ls pz ws a sa h rest [] preCut ++
  l9 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def E6 (i e a:ℕ)(b m p q:ℕ)(r:W F)(d:F)(f:ℕ)(s k:W F):W g6:=let g:=xor i d.tt;if !A4 p d.tt g then [] else let h:=sub q d.c;if !beq (land h a) a then [] else if !q9 i g r then [] else let o:=xor e d.lo;let n:=xor e d.hi;let l:F:=⟨g,o,n,d.a0,d.s1,d.s0,d.b,d.a,d.c,d.nc⟩;let c:=lor (lor f (C false k)) d.a0;(if ble m b&&beq c e then [⟨g,h,l::s⟩] else [])++(let j:=sub h d.c;if ble (succ m) b&&beq (land j a) a&&beq (lor c d.s0) e then [⟨g,j,l::d::s⟩] else [])
def o5 (h j g:ℕ)(f sz ls pz:ℕ)(ws:W F):W F->W F->ℕ->W g6
|[],_,_=>[]
|a::post,i,e =>
  E6 h j g f sz ls pz ws a e (i.reverse++post) post ++
  o5 h j g f sz ls pz ws post (a::i) (lor e a.s0)
def z6 (d e b g:ℕ)(c:Y×g6):W (Y×g6):=let f:=W6 c.2.ws;let a:=succ g;if !c.1||beq f (succ a) then if beq (C false c.2.ws) e then (l9 d e b false a f c.2.ls c.2.pz c.2.ws c.2.ws [] 0).map (fun s=>(false,s)) else [] else (l9 d e b true a f c.2.ls c.2.pz c.2.ws c.2.ws [] 0).map (fun s=>(true,s))++(o5 d e b a f c.2.ls c.2.pz c.2.ws c.2.ws [] 0).map (fun s=>(false,s))
lemma Gq {α:Type}(c:Y)(l:W α)(f:α->Y):(if c=true then l else []).any f=(c&&l.any f):=by cases c<;>simp
lemma Qs (d:ℕ)(e g:Y)(i h:ℕ)(c:W F)(f:g6->Y):(w5 d e g i h c).any f=if e then (beq (C false c) d&&f ⟨i,h,c⟩) else if g then (h8 d c&&f ⟨i,h,c⟩) else f ⟨i,h,c⟩:=by unfold w5;cases e<;>cases g<;>cases beq (C false c) d<;>cases h8 d c<;>simp
lemma X3 (f a b:F)(d e c:W F):C false (f::a::b::T d e c)=lor (D (d.reverse++a::(e.reverse++b::c))) f.s0:=by
 simp only[T,i9,p5,v6,M0,d8,g3];apply ao;intro r;simp only[an];cases f.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (C false d).testBit r<;>cases (C false e).testBit r<;>cases (C false c).testBit r<;>rfl
lemma Q5 (f a:F)(d e c:W F):C false (f::a::T d e c)=lor (lor (lor (lor (D d) (D e)) (D c)) f.s0) a.s0:=by
 simp only[T,i9,p5,v6,M0,d8,g3];apply ao;intro r;simp only[an];cases f.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (C false d).testBit r<;>cases (C false e).testBit r<;>cases (C false c).testBit r<;>rfl
lemma B7 {x:F}{c m r:W F}(h:x::c=m.reverse++r):(m=[]/\x::c=r)\/∃ e,m=e++[x]/\c=e.reverse++r:=by cases d:m.reverse with| nil=>left;have f:m=[]:=(by simpa using congrArg List.reverse d);exact⟨f,by simpa[f] using h⟩| cons y g=>rw[d] at h;simp only[cb,ck] at h;exact inr ⟨g.reverse,by have:=congrArg List.reverse d;simpa[ay,h.1] using this,by simpa using h.2⟩
lemma q2 {c a b z:ℕ}(h:i8 c a b z=true)(g:c≠0)(f:a≠c)(e:b≠c):c < z:=by rcases (R9 ..).mp h with rfl| rfl| rfl| d;{exact absurd rfl g};{exact absurd rfl f};{exact absurd rfl e};{exact d}
lemma I6 {c a b z:ℕ}(h:c < z):i8 c a b z=true:=(R9 ..).mpr (inr (inr (inr h)))
lemma Hb {c a b z:ℕ}(h:b=c):i8 c a b z=true:=(R9 ..).mpr (inr (inr (inl h)))
lemma Nm (q v i:ℕ)(d:Y)(e sz ls pz:ℕ)(ws:W F)(a:F)(l:W F)(P:g6->Y):∀ j g,(C1 q v i d e sz ls pz ws a (d8 d a) l j g (lor (C d l) (C d g))).any P=true<->∃ o b c,j=o.reverse++b::c/\∃ t:Y,(m7 q v i d e sz ls pz ws a b (d8 d a) (d8 d b) (lor (C d l) (C d (o++g))) (T l (o++g) c) c t).any P=true:=by have z:∀ (p m:W F)(b:F),lor (lor (C d p) (C d m)) (d8 d b)=lor (C d p) (C d (b::m)):=fun p m b=>by{change (C d p|||C d m)|||d8 d b=C d p|||(d8 d b|||C d m);rw[bc,bd (C d m) (d8 d b)]};intro j;induction j with| nil=>intro _;simp only[C1,any_nil,ac,false_iff,not_exists,not_and];intro o _ _ h;cases o.reverse<;>simp at h| cons b c ih =>{intro g;simp only[C1,any_append,ad,z,ih (b::g)];constructor;{rintro ((h1| h2)| ⟨o,a0,f,s,t,y⟩);{exact⟨[],b,c,rfl,false,by simpa using h1⟩};{exact⟨[],b,c,rfl,true,by simpa using h2⟩};{exact⟨o++[b],a0,f,by simpa[List.reverse_append,ax] using s,t,by simpa[ax] using y⟩}};{rintro⟨o,a0,f,s,t,y⟩;rcases B7 s with ⟨rfl,h0⟩| ⟨a1,rfl,r⟩;{simp only[ck] at h0;rcases h0 with ⟨rfl,rfl⟩;cases t;{exact inl (inl (by simpa using y))};{exact inl (inr (by simpa using y))}};{exact inr ⟨a1,a0,f,r,t,by simpa[ax] using y⟩}}}
lemma B2 (p r j:ℕ)(d:Y)(i sz ls pz:ℕ)(ws:W F)(P:g6->Y):∀ l f,(l9 p r j d i sz ls pz ws l f (C d f)).any P=true<->∃ m a g b c,l=m.reverse++a::(g.reverse++b::c)/\∃ o:Y,(m7 p r j d i sz ls pz ws a b (d8 d a) (d8 d b) (lor (C d (m++f)) (C d g)) (T (m++f) g c) c o).any P=true:=by have q:∀ (x:F)(v:W F),lor (C d v) (d8 d x)=C d (x::v):=fun x v=>bd _ _;have h0:∀ f:W F,C d f=lor (C d f) (C d []):=fun f=>by{change C d f=C d f|||0;simp};intro l;induction l with| nil=>intro _;simp only[l9,any_nil,ac,false_iff,not_exists,not_and];intro m _ _ _ _ h;cases m.reverse<;>simp at h| cons a a0 ih =>{intro f;simp only[l9,any_append,ad,q,ih (a::f)];rw[h0 f,Nm];constructor;{rintro (⟨g,b,c,e,o,t⟩| ⟨m,z,g,b,c,e,o,h2⟩);{exact⟨[],a,g,b,c,by simpa using congrArg (a::·) e,o,by simpa using t⟩};{exact⟨m++[a],z,g,b,c,by simpa[List.reverse_append,ax] using congrArg (a::·) e,o,by simpa[ax] using h2⟩}};{rintro⟨m,z,g,b,c,y,o,t⟩;rcases B7 y with ⟨rfl,s⟩| ⟨a1,rfl,e⟩;{simp only[ck] at s;rcases s with ⟨rfl,e⟩;exact inl ⟨g,b,c,e,o,by simpa using t⟩};{exact inr ⟨a1,z,g,b,c,e,o,by simpa[ax] using t⟩}}}
lemma W2 (x:F)(c:W F):lor (K c) x.s1=K (x::c):=bd _ _
lemma K2 (x:F)(c:W F):lor (D c) x.s0=D (x::c):=bd _ _
lemma w8 (p m:W F)(x:F):lor (lor (K p) (K m)) x.s1=lor (K p) (K (x::m)):=by change (K p|||K m)|||x.s1=K p|||(x.s1|||K m);rw[bc,bd (K m) x.s1]
lemma w7 (p m:W F)(x:F):lor (lor (D p) (D m)) x.s0=lor (D p) (D (x::m)):=by change (D p|||D m)|||x.s0=D p|||(x.s0|||D m);rw[bc,bd (D m) x.s0]
lemma W1 (p:W F):K p=lor (K p) (K []):=by change K p=K p|||0;simp
lemma W0 (p:W F):D p=lor (D p) (D []):=by change D p=D p|||0;simp
lemma yQ (a:F):a.s1=K [a]:=by change a.s1=a.s1|||0;simp
lemma yP (a:F):a.s0=D [a]:=by change a.s0=a.s0|||0;simp
lemma E7 {x y:ℕ}(h:ble x y=false):y < x:=by by_contra d;rw[ble_eq.mpr (cp d)] at h;cases h
lemma y9 {x y:ℕ}(h:y < x):ble x y=false:=by cases c:ble x y with| false=>rfl| true=>have:=ble_eq.mp c;omega
lemma j9 {x y:ℕ}(h:x≠y):beq x y=false:=by cases c:beq x y with| false=>rfl| true=>exact absurd (beq_eq.mp c) h
lemma N1 {x y:ℕ}(h:x<=y):ble (sub x 1) y=true:=ble_eq.mpr (by change x - 1<=y;omega)
abbrev d7 (d:ℕ)(a:Y)(b c:F):F:=let m:=if a then lor b.tt c.tt else land b.tt c.tt;let e:=if a then lor b.lo c.lo else land b.lo c.lo;let g:=if a then lor b.hi c.hi else land b.hi c.hi;let f:=xor e g;let h:=land e f;let l:=xor f h;let i:=if a then land b.a c.a else lor b.a c.a;let j:=if a then lor b.b c.b else land b.b c.b;let k:=lor i j;⟨m,e,g,h,f,l,i,j,k,xor (shiftRight d 5) k⟩
lemma B3 (e c d i f m l j:ℕ)(g:W F)(h:g.length=m+3):(e9 e c d i f m).fTight l j (D g) (O g)=d6 e c d i f (m+2) false l j g/\(e9 e c d i f m).fTight l j (D g) (O g)=d6 e c d i f (m+2) true l j g:=by cases m with| zero =>{change C3 false e c d (O g)=r4 false e c d g/\C3 false e c d (O g)=r4 true e c d g;rw[M4];exact⟨rfl,Qn e c d h⟩}| succ m =>{have r:j8 c g=false:=by{rw[E3];cases g with| nil=>simp at h| cons _ q =>{cases q with| nil=>simp at h| cons _ _=>simp}};have o:ble g.length (succ (succ (succ (succ m))))=true:=ble_eq.mpr (by omega);have p:beq g.length (succ (succ (succ (succ m))))=true:=beq_eq.mpr (by omega);constructor<;>(unfold d6;dsimp only;rw[E4,w6,r,o,p])}
lemma B6 (g c e i f m r q:ℕ)(d:W F)(h:d.length<=m+2):(e9 g c e i f m).fMono r q d.length (D d) (O d)=d6 g c e i f (m+2) false r q d:=by cases m with| zero=>exact M4 false g c e d| succ m =>{have p:ble d.length (succ (succ (succ (succ m))))=true:=ble_eq.mpr (by omega);have o:beq d.length (succ (succ (succ (succ m))))=false:=j9 (by omega);unfold d6;dsimp only;rw[E4,w6,p,o];dsimp only;by_cases l:d.length=1;{have j:beq d.length 1=true:=beq_eq.mpr l;change AA (motive:=fun _=>Y) _ true (AA (motive:=fun _=>Y) false (E2 c (O d)) (beq d.length 1))=AA (motive:=fun _=>Y) (AA (motive:=fun _=>Y) _ true (AA (motive:=fun _=>Y) false (E2 c (O d)) (beq d.length 1))) true (j8 c d);rw[j];dsimp only;rw[H2 c l];cases j8 c d<;>rfl};{have j:beq d.length 1=false:=j9 l;have t:j8 c d=false:=by{rw[E3];cases d with| nil=>rfl| cons _ s =>{cases s with| nil=>exact absurd rfl l| cons _ _=>simp}};rw[t]}}
lemma M3 (f c d i e m q p:ℕ)(g:W F)(h:g.length=m+2):(e9 f c d i e m).fD0 q p (D g) (O g)=d6 f c d i e (m+2) true q p g:=by cases m with| zero=>exact M4 true f c d g| succ m =>{have s:j8 c g=false:=by{rw[E3];cases g with| nil=>simp at h| cons _ r=>cases r with| nil=>simp at h| cons _ _=>simp};have l:ble g.length (succ (succ (succ (succ m))))=true:=ble_eq.mpr (by omega);have j:beq g.length (succ (succ (succ (succ m))))=false:=j9 (by omega);have o:beq g.length (succ (succ (succ m)))=true:=beq_eq.mpr (by omega);unfold d6;dsimp only;rw[E4,w6,s,l,j,o]}
lemma Z2 (g c d i f m r q:ℕ)(e:W F)(h:e.length=m+1):(e9 g c d i f m).fD1 r q (D e) (A e) (O e)=d6 g c d i f (m+2) true r q e:=by cases m with| zero=>exact M4 true g c d e| succ m =>{have t:j8 c e=false:=by{rw[E3];cases e with| nil=>simp at h| cons _ s=>cases s with| nil=>simp at h| cons _ _=>simp};have o:ble e.length (succ (succ (succ (succ m))))=true:=ble_eq.mpr (by omega);have l:beq e.length (succ (succ (succ (succ m))))=false:=j9 (by omega);have j:beq e.length (succ (succ (succ m)))=false:=j9 (by omega);have p:beq (succ e.length) (succ (succ (succ m)))=true:=beq_eq.mpr (by omega);unfold d6;dsimp only;rw[E4,w6,t,o,l,j,p]}
lemma Gm (g c e i f m t s:ℕ)(d:W F)(h:d.length<=m):(e9 g c e i f m).fD2 t s d.length (D d) (O d)=d6 g c e i f (m+2) true t s d:=by cases m with| zero=>exact M4 true g c e d| succ m =>{have r:ble d.length (succ (succ (succ (succ m))))=true:=ble_eq.mpr (by omega);have o:beq d.length (succ (succ (succ (succ m))))=false:=j9 (by omega);have l:beq d.length (succ (succ (succ m)))=false:=j9 (by omega);have j:beq (succ d.length) (succ (succ (succ m)))=false:=j9 (by omega);unfold d6;dsimp only;rw[E4,w6,r,o,l,j];dsimp only;by_cases q:d.length=1;{have p:beq d.length 1=true:=beq_eq.mpr q;change AA (motive:=fun _=>Y) _ true (AA (motive:=fun _=>Y) false (E2 c (O d)) (beq d.length 1))=AA (motive:=fun _=>Y) (AA (motive:=fun _=>Y) _ true (AA (motive:=fun _=>Y) false (E2 c (O d)) (beq d.length 1))) true (j8 c d);rw[p];dsimp only;rw[H2 c q];cases j8 c d<;>rfl};{have p:beq d.length 1=false:=j9 q;have y:j8 c d=false:=by{rw[E3];cases d with| nil=>rfl| cons _ v =>{cases v with| nil=>exact absurd rfl q| cons _ _=>simp}};rw[y]}}
lemma v3 (o:ℕ)(k2:W F)(y v:n2):let S1 p m:=lor (K p) (K m);let S0 p m:=lor (D p) (D m);let Hit a b e c d:=(i8 o a.tt b.tt (land a.tt b.tt)=true/\y a b (S1 e c) (K d) (S0 e c) (D d) e c (O d) (land a.tt b.tt)=true)\/(i8 o a.tt b.tt (lor a.tt b.tt)=true/\v a b (S1 e c) (K d) (S0 e c) (D d) e c (O d) (lor a.tt b.tt)=true);let Ex:=∃ e a c b d,k2=e.reverse++a::(c.reverse++b::d)/\Hit a b e c d;(q7 o y v (O k2)=true->Ex)/\((k2.map F.tt).Nodup->Ex->q7 o y v (O k2)=true):=by intro S1 S0 Hit Ex;let InEx a e f c:=∃ m1 b d,f=m1.reverse++b::d/\Hit a b e (m1++c) d;let OutEx f r:=∃ p1 a c b d,f=p1.reverse++a::(c.reverse++b::d)/\Hit a b (p1++r) c d;have d2:∀ a e c,¬ InEx a e [] c:=fun _ _ _ h=>by{rcases h with ⟨m1,_,_,hr,_⟩;cases m1<;>simp at hr};have d1:∀ r,¬ OutEx [] r:=fun _ h=>by{rcases h with ⟨p1,_,_,_,_,hr,_⟩;cases p1<;>simp at hr};have s:∀ a e b d c,InEx a e (b::d) c<->Hit a b e c d\/InEx a e d (b::c):=by{intro a e b d c;constructor;{rintro⟨m1,c2,j,hr,hh⟩;rcases B7 hr with ⟨rfl,h0⟩| ⟨l3,rfl,c1⟩;{simp only[ck] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl hh};{exact inr ⟨l3,c2,j,c1,by simpa[ax] using hh⟩}};{rintro (hh| ⟨l3,c2,j,c1,hh⟩);{exact⟨[],b,d,rfl,hh⟩};{exact⟨l3++[b],c2,j,by simpa[ay,ax] using c1,by simpa[ax] using hh⟩}}};have b0:∀ a a1 r,OutEx (a::a1) r<->InEx a r a1 []\/OutEx a1 (a::r):=by{intro a a1 r;constructor;{rintro⟨p1,r1,c,b,d,hr,hh⟩;rcases B7 hr with ⟨rfl,h0⟩| ⟨u1,rfl,c1⟩;{simp only[ck] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl ⟨c,b,d,rfl,by simpa using hh⟩};{exact inr ⟨u1,r1,c,b,d,c1,by simpa[ax] using hh⟩}};{rintro (⟨c,b,d,c1,hh⟩| ⟨u1,r1,c,b,d,c1,hh⟩);{exact⟨[],a,c,b,d,by simpa using congrArg (a::·) c1,by simpa using hh⟩};{exact⟨u1++[a],r1,c,b,d,by simpa[ay,ax] using c1,by simpa[ax] using hh⟩}}};have hF:∀ a e f c,(o=0\/a.tt=o)->(x6 y v a e (O f) c (S1 e c) (S0 e c)=true<->InEx a e f c):=by{intro a e f;induction f with| nil=>intro c _;simp[x6,O,d2]| cons b d ih =>{intro c o0;unfold x6 at ih ⊢;dsimp only[O];rw[f2,f2,ad,ad,s];dsimp only[S1,S0];rw[w8,w7,ih (b::c) o0];have hp:∀ t,i8 o a.tt b.tt t=true:=fun t=>(R9 ..).mpr (by tauto);simp only[Hit,S1,S0,hp,true_and,or_assoc]}};have hL:∀ a e f c,o≠0->a.tt≠o->a.tt<=o->(K9 o y v a e (O f) c (S1 e c) (S0 e c)=true<->InEx a e f c):=by{intro a e f;induction f with| nil=>intro c _ _ _;simp[K9,O,d2]| cons b d ih =>{intro c g l e1;unfold K9 at ih ⊢;dsimp only[O];rw[f2,ad,s];dsimp only[S1,S0];rw[w8,w7,ih (b::c) g l e1];apply or_congr_left;simp only[k5,jW,Hit,S1,S0];by_cases e4:beq b.tt o=true;{simp only[e4,g1,ad,Hb (beq_eq.mp e4),true_and]};{simp only[e4,h7];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases q:ble (lor a.tt b.tt) o;{simp only[h7,I6 (E7 q),true_and];constructor;{exact inr};{rintro (⟨i,_⟩| h2);exact absurd (q2 i g l e2) (rd.mpr (le_trans (G6 a.tt b.tt) e1));exact h2}};{simp only[g1,ac,false_iff];rintro (⟨i,_⟩| ⟨i,_⟩);{exact absurd (q2 i g l e2) (rd.mpr (le_trans (G6 a.tt b.tt) e1))};{exact absurd (q2 i g l e2) (rd.mpr (ble_eq.mp q))}}}}};have hG:∀ a e f c,o≠0->a.tt≠o->o < a.tt->(K8 o y v a e (O f) c (S1 e c) (S0 e c)=true<->InEx a e f c):=by{intro a e f;induction f with| nil=>intro c _ _ _;simp[K8,O,d2]| cons b d ih =>{intro c g l e3;unfold K8 at ih ⊢;dsimp only[O];rw[f2,f2,ad,ad,s];dsimp only[S1,S0];rw[w8,w7,ih (b::c) g l e3];rw[<- or_assoc];apply or_congr_left;have d3:i8 o a.tt b.tt (lor a.tt b.tt)=true:=I6 (lt_of_lt_of_le e3 (Q7 a.tt b.tt));simp only[Hit,S1,S0,d3,true_and];apply or_congr_left;simp only[k5];by_cases e4:beq b.tt o=true;{simp only[e4,g1,Hb (beq_eq.mp e4),true_and]};{simp only[e4,h7];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases p2:ble b.tt o;{simp only[h7];cases l1:ble (land a.tt b.tt) o;{simp only[h7,I6 (E7 l1),true_and]};{simp only[g1,ac,false_iff];rintro⟨i,_⟩;exact absurd (q2 i g l e2) (rd.mpr (ble_eq.mp l1))}};{simp only[g1,ac,false_iff];rintro⟨i,_⟩;exact absurd (q2 i g l e2) (rd.mpr (le_trans (X6 a.tt b.tt) (ble_eq.mp p2)))}}}};have t2:∀ a e f c,(D1 o v a e (O f) c (S1 e c) (S0 e c)=true->InEx a e f c)/\(o≠0->a.tt≠o->a.tt<=o->(∀ x ∈ f,x.tt≠o)->InEx a e f c->D1 o v a e (O f) c (S1 e c) (S0 e c)=true):=by{intro a e f;induction f with| nil=>intro c;exact⟨fun h=>(by cases h),fun _ _ _ _ h=>(d2 a e c h).elim⟩| cons b d ih =>{intro c;have ⟨ih1,ih2⟩:=ih (b::c);unfold D1;simp only[O];constructor;{intro h;cases c3:ble (lor a.tt (lor b.tt (g4 d))) o;{simp only[c3,f2,ad,s] at h ⊢;rcases h with h1| h2;{left;simp only[k5] at h1;cases q:ble (lor a.tt b.tt) o;{simp only[q,h7] at h1;exact inr ⟨I6 (E7 q),h1⟩};{simp only[q,g1,ac] at h1}};{dsimp only[S1,S0] at h2 ⊢;rw[w8,w7] at h2;exact inr (ih1 h2)}};{simp only[c3,k5,ac] at h}};{intro g l e1 b1 l0;obtain⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by{rw[hr];simp};have m0:o < lor a.tt c2.tt:=by{rcases hh with ⟨i,_⟩| ⟨i,_⟩;{exact absurd (q2 i g l (b1 c2 b2)) (rd.mpr (le_trans (G6 a.tt c2.tt) e1))};{exact q2 i g l (b1 c2 b2)}};have c3:ble (lor a.tt (lor b.tt (g4 d))) o=false:=y9 (lt_of_lt_of_le m0 (Ph b2));simp only[c3,f2,ad];rcases (s a e b d c).mp ⟨m1,c2,j,hr,hh⟩ with u3| l2;{left;simp only[k5];rcases u3 with ⟨i,_⟩| ⟨i,h2⟩;{exact absurd (q2 i g l (b1 b (by simp))) (rd.mpr (le_trans (G6 a.tt b.tt) e1))};{simp only[y9 (q2 i g l (b1 b (by simp))),h7];exact h2}};{right;dsimp only[S1,S0];rw[w8,w7];exact ih2 g l e1 (fun z hz=>b1 z (by simp[hz])) l2}}}};have r2:∀ a e f c,o < a.tt->(C7 v a e (O f) c (S1 e c) (S0 e c)=true<->∃ m1 b d,f=m1.reverse++b::d/\v a b (S1 e (m1++c)) (K d) (S0 e (m1++c)) (D d) e (m1++c) (O d) (lor a.tt b.tt)=true):=by{intro a e f;induction f with| nil=>intro c _;simp only[C7,O,ac,false_iff];rintro⟨m1,_,_,h,_⟩;cases m1.reverse<;>simp at h| cons b d ih =>{intro c e3;unfold C7 at ih ⊢;dsimp only[O];rw[f2,ad];dsimp only[S1,S0];rw[w8,w7,ih (b::c) e3];constructor;{rintro (h1| ⟨l3,c2,j,c1,h2⟩);{exact⟨[],b,d,rfl,h1⟩};{exact⟨l3++[b],c2,j,by simpa[ay,ax] using c1,by simpa[S1,S0,ax] using h2⟩}};{rintro⟨m1,c2,j,hr,h2⟩;rcases B7 hr with ⟨rfl,h0⟩| ⟨l3,rfl,c1⟩;{simp only[ck] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl h2};{exact inr ⟨l3,c2,j,c1,by simpa[S1,S0,ax] using h2⟩}}}};have t3:∀ a e f c,o≠0->a.tt≠o->o < a.tt->(D0 o y v a e (O f) c (S1 e c) (S0 e c)=true->InEx a e f c)/\((∀ x ∈ f,x.tt≠o)->InEx a e f c->D0 o y v a e (O f) c (S1 e c) (S0 e c)=true):=by{intro a e f;induction f with| nil=>intro c _ _ _;exact⟨fun h=>(by cases h),fun _ h=>(d2 a e c h).elim⟩| cons b d ih =>{intro c g l e3;have ⟨ih1,ih2⟩:=ih (b::c) g l e3;have d3:∀ x:F,i8 o a.tt x.tt (lor a.tt x.tt)=true:=fun x=>I6 (lt_of_lt_of_le e3 (Q7 a.tt x.tt));unfold D0;simp only[O];constructor;{intro h;cases c3:ble (lor b.tt (g4 d)) o;{simp only[c3,f2,ad,s] at h ⊢;rcases h with h1| h2| h3;{left;simp only[k5] at h1;cases p2:ble b.tt o;{simp only[p2,h7] at h1;cases l1:ble (land a.tt b.tt) o;{simp only[l1,h7] at h1;exact inl ⟨I6 (E7 l1),h1⟩};{simp only[l1,g1,ac] at h1}};{simp only[p2,g1,ac] at h1}};{exact inl (inr ⟨d3 b,h2⟩)};{dsimp only[S1,S0] at h3 ⊢;rw[w8,w7] at h3;exact inr (ih1 h3)}};{simp only[c3,f2,ad,s] at h ⊢;rcases h with h1| h2;{exact inl (inr ⟨d3 b,h1⟩)};{dsimp only[S1,S0] at h2 ⊢;rw[w8,w7] at h2;obtain⟨m1,c2,j,hr,o1⟩:=(r2 a e d (b::c) e3).mp h2;exact inr ⟨m1,c2,j,hr,inr ⟨d3 c2,o1⟩⟩}}};{intro b1 l0;cases c3:ble (lor b.tt (g4 d)) o;{simp only[f2,ad];rcases (s a e b d c).mp l0 with hh| l2;{rcases hh with ⟨i,h1⟩| ⟨_,h2⟩;{left;simp only[k5];have s1:=q2 i g l (b1 b (by simp));simp only[y9 (lt_of_lt_of_le s1 (X6 a.tt b.tt)),y9 s1,h7];exact h1};{exact inr (inl h2)}};{right;right;dsimp only[S1,S0];rw[w8,w7];exact ih2 (fun z hz=>b1 z (by simp[hz])) l2}};{obtain⟨m1,c2,j,hr,hh⟩:=l0;have b2:c2 ∈ b::d:=by{rw[hr];simp};have hble_b':c2.tt<=o:=le_trans (Fx b2) (ble_eq.mp c3);have o1:v a c2 (S1 e (m1++c)) (K j) (S0 e (m1++c)) (D j) e (m1++c) (O j) (lor a.tt c2.tt)=true:=by{rcases hh with ⟨i,_⟩| ⟨_,h2⟩;{exact absurd (q2 i g l (b1 c2 b2)) (rd.mpr (le_trans (X6 a.tt c2.tt) hble_b'))};{exact h2}};simp only[f2,ad];rcases B7 hr with ⟨rfl,h0⟩| ⟨l3,rfl,c1⟩;{simp only[ck] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl o1};{right;dsimp only[S1,S0];rw[w8,w7];exact (r2 a e d (b::c) e3).mpr ⟨l3,c2,j,c1,by simpa[ax] using o1⟩}}}}};have w0:∀ f r,o=0->(D2 y v (O f) r (K r) (D r)=true<->OutEx f r):=by{intro f;induction f with| nil=>intro r _;simp[D2,O,d1]| cons a a1 ih=>intro r o0;unfold D2 at ih ⊢;dsimp only[O];rw[f2,ad,b0,W2,K2,ih (a::r) o0,W1 r,W0 r,hF a r a1 [] (inl o0)]};have v2:∀ f r,o≠0->(K5 o y v (O f) r (K r) (D r)=true<->OutEx f r):=by{intro f;induction f with| nil=>intro r _;simp[K5,O,d1]| cons a a1 ih =>{intro r g;unfold K5 at ih ⊢;dsimp only[O];rw[f2,ad,b0,W2,K2,ih (a::r) g,W1 r,W0 r,k5];apply or_congr_left;by_cases h4:beq a.tt o=true;{simp only[h4,g1];exact hF a r a1 [] (inr (beq_eq.mp h4))};{simp only[h4,h7];have l:a.tt≠o:=fun he=>h4 (beq_eq.mpr he);cases q:ble a.tt o;{exact hG a r a1 [] g l (E7 q)};{exact hL a r a1 [] g l (ble_eq.mp q)}}}};have v1:∀ f r,o≠0->(D3 o y v (O f) r (K r) (D r)=true->OutEx f r)/\((∀ z ∈ f,z.tt≠o)->OutEx f r->D3 o y v (O f) r (K r) (D r)=true):=by{intro f;induction f with| nil=>intro r _;exact⟨fun h=>(by cases h),fun _ h=>(d1 r h).elim⟩| cons a2 a0 ih =>{intro r g;have ⟨ih1,ih2⟩:=ih (a2::r) g;unfold D3;simp only[O];constructor;{intro h;cases c3:ble (lor a2.tt (g4 a0)) o;{simp only[c3,f2,ad,b0] at h ⊢;rcases h with h1| h2;{left;rw[W1 r,W0 r] at h1;cases q:ble a2.tt o;{rw[q] at h1;exact (t3 a2 r a0 [] g (fun he=>by rw[he,ble_eq.mpr (le_refl _)] at q;cases q) (E7 q)).1 h1};{rw[q] at h1;exact (t2 a2 r a0 []).1 h1}};{rw[W2,K2] at h2;exact inr (ih1 h2)}};{simp only[c3,k5,ac] at h}};{intro b1 l0;obtain⟨p1,r1,c,c2,j,hr,hh⟩:=l0;have k0:r1 ∈ a2::a0:=by{rw[hr];simp};have k3:c2 ∈ a2::a0:=by{rw[hr];simp};have c3:ble (lor a2.tt (g4 a0)) o=false:=by{apply y9;rcases hh with ⟨i,_⟩| ⟨i,_⟩;{exact lt_of_lt_of_le (q2 i g (b1 r1 k0) (b1 c2 k3)) (le_trans (G6 r1.tt c2.tt) (Fx k0))};{exact lt_of_lt_of_le (q2 i g (b1 r1 k0) (b1 c2 k3)) (Pi k0 k3)}};simp only[c3,f2,ad];rcases (b0 a2 a0 r).mp ⟨p1,r1,c,c2,j,hr,hh⟩ with s2| s0;{left;rw[W1 r,W0 r];cases q:ble a2.tt o;{exact (t3 a2 r a0 [] g (b1 a2 (by simp)) (E7 q)).2 (fun z hz=>b1 z (by simp[hz])) s2};{exact (t2 a2 r a0 []).2 g (b1 a2 (by simp)) (ble_eq.mp q) (fun z hz=>b1 z (by simp[hz])) s2}};{right;rw[W2,K2];exact ih2 (fun z hz=>b1 z (by simp[hz])) s0}}}};have r0:OutEx k2 []<->Ex:=by{simp only[OutEx,Ex,AE]};unfold q7;rw[k5];by_cases h0:beq o 0=true;{simp only[h0,g1];have k1:=(w0 k2 [] (beq_eq.mp h0)).trans r0;exact⟨k1.mp,fun _=>k1.mpr⟩};{simp only[h0,h7];have g:o≠0:=fun he=>h0 (beq_eq.mpr he);cases k2 with| nil=>exact⟨fun h=>(by cases h),fun _ h=>(d1 [] (r0.mpr h)).elim⟩| cons a a1 =>{dsimp only[O];rw[k5];by_cases h4:beq a.tt o=true;{simp only[h4,g1];rw[f2,ad,<- r0,b0,yQ,yP];have hF':=hF a [] a1 [] (inr (beq_eq.mp h4));have ⟨n,k⟩:=v1 a1 [a] g;refine⟨fun h=>h.elim (inl ∘ hF'.mp) (inr ∘ n),fun u2 h=>h.elim (inl ∘ hF'.mpr) (fun h2=>inr (k (fun z hz a3=>(az.mp u2).1 (ar.mpr ⟨z,hz,a3.trans (beq_eq.mp h4).symm⟩)) h2))⟩};{simp only[h4,h7];have k1:=(v2 (a::a1) [] g).trans r0;exact⟨k1.mp,fun _=>k1.mpr⟩}}}
lemma p3 (j:ℕ)(p o:f1)(z:W F):q6 j p o (O z)=q7 j (fun a b e t _ _ c l h s=>p a b e t c l h s) (fun a b e t _ _ c l h s=>o a b e t c l h s) (O z):=by let v:n2:=fun a b e t _ _ c l h s=>p a b e t c l h s;let r:n2:=fun a b e t _ _ c l h s=>o a b e t c l h s;have hF:∀ a c d m e i,j5 p o a c (O d) m e=x6 v r a c (O d) m e i:=fun a c d=>by{induction d with| nil=>intros;rfl| cons b g f=>intros;dsimp only[j5,x6,O] at f ⊢;rw[f]};have hL:∀ a c d m e i,Eb j p o a c (O d) m e=K9 j v r a c (O d) m e i:=fun a c d=>by{induction d with| nil=>intros;rfl| cons b g f=>intros;dsimp only[Eb,K9,O] at f ⊢;rw[f]};have hG:∀ a c d m e i,Ea j p o a c (O d) m e=K8 j v r a c (O d) m e i:=fun a c d=>by{induction d with| nil=>intros;rfl| cons b g f=>intros;dsimp only[Ea,K8,O] at f ⊢;rw[f]};have a3:∀ a c d m e i,m5 j o a c (O d) m e=D1 j r a c (O d) m e i:=fun a c d=>by{induction d with| nil=>intros;rfl| cons b g f=>intros;dsimp only[m5,D1,O] at f ⊢;rw[f]};have y:∀ a c d m e i,C6 o a c (O d) m e=C7 r a c (O d) m e i:=fun a c d=>by{induction d with| nil=>intros;rfl| cons b g f=>intros;dsimp only[C6,C7,O] at f ⊢;rw[f]};have a4:∀ a c d m e i,k6 j p o a c (O d) m e=D0 j v r a c (O d) m e i:=fun a c d=>by{induction d with| nil=>intros;rfl| cons b g f=>intros;dsimp only[k6,D0,O] at f ⊢;rw[f,y]};have a2:∀ d c e i,A8 p o (O d) c e=D2 v r (O d) c e i:=fun d=>by{induction d with| nil=>intros;rfl| cons a g f=>intros;dsimp only[A8,D2,O] at f ⊢;rw[f,hF]};have a1:∀ d c e i,P7 j p o (O d) c e=K5 j v r (O d) c e i:=fun d=>by{induction d with| nil=>intros;rfl| cons a g f=>intros;dsimp only[P7,K5,O] at f ⊢;rw[f,hG,hL,hF]};have a0:∀ d c e i,A9 j p o (O d) c e=D3 j v r (O d) c e i:=fun d=>by{induction d with| nil=>intros;rfl| cons a g f=>intros;dsimp only[A9,D3,O] at f ⊢;rw[f,a4,a3]};unfold q6 q7;cases beq j 0;{cases z with| nil=>rfl| cons a q=>dsimp only[O];cases beq a.tt j;exact a1 (a::q) [] 0 0;dsimp only;rw[a0 q [a] a.s1 a.s0,hF a [] q [] 0 0]};{exact a2 z [] 0 0}
lemma B4 (e c d:Y):AA (motive:=fun _=>Y) e (AA e true d) c=AA (motive:=fun _=>Y) e true (AA false d c):=by cases c<;>cases d<;>cases e<;>rfl
lemma Fk (d b c:Y):AA (motive:=fun _=>Y) (AA d true c) d b=AA (motive:=fun _=>Y) d true (AA c false b):=by cases b<;>cases c<;>cases d<;>rfl
abbrev h5 (d:ℕ)(c:Y)(e:f1):f1:=fun a b p1 s1 pre mid post tt=>AA false (e a b p1 s1 pre mid post tt) (beq (lor (lor p1 s1) (xor (AA (land a.lo b.lo) (lor a.lo b.lo) c) (AA (land a.hi b.hi) (lor a.hi b.hi) c))) d)
abbrev u7 (e d:ℕ)(c:Y)(g f:f1):f1:=fun a b p1 s1 pre mid post tt=>AA (AA (h5 e c g a b p1 s1 pre mid post tt) (f a b p1 s1 pre mid post tt) (beq b.tt d)) (f a b p1 s1 pre mid post tt) (beq a.tt d)
abbrev r6 (d e f:ℕ)(c:Y)(g h:f1):f1:=fun a b p1 s1 pre mid post tt=>AA (AA (h5 d c g a b p1 s1 pre mid post tt) (AA (h5 d c g a b p1 s1 pre mid post tt) (h a b p1 s1 pre mid post tt) (beq b.tt e)) (beq a.tt f)) (AA (h5 d c g a b p1 s1 pre mid post tt) (h a b p1 s1 pre mid post tt) (beq b.tt f)) (beq a.tt e)
lemma O3 (v:ℕ)(a:F)(r j o i:f1)(f d m:W F)(h:ℕ)(h1:∀ b p s e c q t,r a b p s e c q t=o a b p s e c q t)(z:∀ b p s e c q t,j a b p s e c q t=i a b p s e c q t):(j5 r j a f (O d) m h=j5 o i a f (O d) m h)/\(m5 v j a f (O d) m h=m5 v i a f (O d) m h)/\(k6 v r j a f (O d) m h=k6 v o i a f (O d) m h):=by have cF:∀ d m h,j5 r j a f (O d) m h=j5 o i a f (O d) m h:=fun d=>by{induction d with| nil=>intros;rfl| cons b g l=>intros;dsimp only[j5,O] at l ⊢;rw[l,h1,z]};have a0:∀ d m h,m5 v j a f (O d) m h=m5 v i a f (O d) m h:=fun d=>by{induction d with| nil=>intros;rfl| cons b g l=>intros;dsimp only[m5,O] at l ⊢;rw[l,z]};have y:∀ d m h,C6 j a f (O d) m h=C6 i a f (O d) m h:=fun d=>by{induction d with| nil=>intros;rfl| cons b g l=>intros;dsimp only[C6,O] at l ⊢;rw[l,z]};have a1:∀ d m h,k6 v r j a f (O d) m h=k6 v o i a f (O d) m h:=fun d=>by{induction d with| nil=>intros;rfl| cons b g l=>intros;dsimp only[k6,O] at l ⊢;rw[l,y,h1,z]};exact⟨cF d m h,a0 d m h,a1 d m h⟩
lemma H6 (c j:ℕ)(l h:f1)(a:F)(e d m:W F)(f:ℕ):(B0 c l h a a.tt a.lo a.hi e (O d) m f=j5 (h5 c false l) (h5 c true h) a e (O d) m f)/\(K4 c j h a a.tt a.lo a.hi e (O d) m f=m5 j (h5 c true h) a e (O d) m f)/\(K3 c j l h a a.tt a.lo a.hi e (O d) m f=k6 j (h5 c false l) (h5 c true h) a e (O d) m f):=by have r:∀ d m f,B0 c l h a a.tt a.lo a.hi e (O d) m f=j5 (h5 c false l) (h5 c true h) a e (O d) m f:=fun d=>by{induction d with| nil=>intros;rfl| cons b g i=>intros;dsimp only[B0,j5,O,h5] at i ⊢;rw[i,B4]};have p:∀ d m f,K4 c j h a a.tt a.lo a.hi e (O d) m f=m5 j (h5 c true h) a e (O d) m f:=fun d=>by{induction d with| nil=>intros;rfl| cons b g i=>intros;dsimp only[K4,m5,O,h5] at i ⊢;rw[i,B4,Fk]};have o:∀ d m f,T8 c h a a.tt a.lo a.hi e (O d) m f=C6 (h5 c true h) a e (O d) m f:=fun d=>by{induction d with| nil=>intros;rfl| cons b g i=>intros;dsimp only[T8,C6,O,h5] at i ⊢;rw[i,B4]};have q:∀ d m f,K3 c j l h a a.tt a.lo a.hi e (O d) m f=k6 j (h5 c false l) (h5 c true h) a e (O d) m f:=fun d=>by{induction d with| nil=>intros;rfl| cons b g i=>intros;dsimp only[K3,k6,O,h5] at i ⊢;rw[i,o,B4,B4]};exact⟨r d m f,p d m f,q d m f⟩
lemma R7 (c f:ℕ)(i h:f1)(m:W F):V8 c f i h (O m)=q6 f (h5 c false i) (h5 c true h) (O m):=by have r:∀ d e j,Dw c i h (O d) e j=A8 (h5 c false i) (h5 c true h) (O d) e j:=fun d=>by{induction d with| nil=>intros;rfl| cons a g l=>intros;dsimp only[Dw,A8,O] at l ⊢;rw[l,(H6 c f i h a _ g [] _).1]};have p:∀ d e j,Dx c f i h (O d) e j=P7 f (h5 c false i) (h5 c true h) (O d) e j:=fun d=>by{induction d with| nil=>intros;rfl| cons a g l=>intros;dsimp only[Dx,P7,O] at l ⊢;rw[l,(H6 c f i h a _ g [] _).1];rfl};have o:∀ d e j,Dy c f i h (O d) e j=A9 f (h5 c false i) (h5 c true h) (O d) e j:=fun d=>by{induction d with| nil=>intros;rfl| cons a g l=>intros;dsimp only[Dy,A9,O] at l ⊢;rw[l,(H6 c f i h a _ g [] _).2.1,(H6 c f i h a _ g [] _).2.2]};unfold V8 q6;cases beq f 0;{cases m with| nil=>rfl| cons a q=>dsimp only[O];cases beq a.tt f;exact p (a::q) [] 0;dsimp only;rw[o q [a] a.s1,(H6 c f i h a [] q [] 0).1]};{exact r m [] 0}
lemma Y4 (h j v:ℕ)(hA r z p:f1)(a:F)(f d m:W F)(i:ℕ):let o:f1:=fun x b y s e c q t=>AA (h5 h false hA x b y s e c q t) (z x b y s e c q t) (beq b.tt v);let l:f1:=fun x b y s e c q t=>AA (h5 h true r x b y s e c q t) (p x b y s e c q t) (beq b.tt v);(t1 h v hA r z p a a.tt a.lo a.hi f (O d) m i=j5 o l a f (O d) m i)/\(G1 h j v r p a a.tt a.lo a.hi f (O d) m i=m5 j l a f (O d) m i)/\(A3 h j v hA r z p a a.tt a.lo a.hi f (O d) m i=k6 j o l a f (O d) m i):=by intro o l;have hF:∀ d m i,t1 h v hA r z p a a.tt a.lo a.hi f (O d) m i=j5 o l a f (O d) m i:=fun d=>by{induction d with| nil=>intros;rfl| cons b g ih=>intros;dsimp only[t1,j5,O,o,l,h5] at ih ⊢;rw[ih];cases beq b.tt v<;>simp only[f2,Bool.or_assoc]};have a0:∀ d m i,A3 h j v hA r z p a a.tt a.lo a.hi f (O d) m i=k6 j o l a f (O d) m i:=fun d=>by{induction d with| nil=>intros;rfl| cons b g ih=>intros;dsimp only[A3,k6,O,o,l,h5] at ih ⊢;rw[ih];cases ble (lor b.tt (g4 g)) j;cases beq b.tt v<;>cases ble b.tt j<;>cases ble (land a.tt b.tt) j<;>simp only[f2,Bool.or_assoc];rfl};exact⟨hF d m i,rfl,a0 d m i⟩
lemma Gp (e h j o:ℕ)(r l y t:f1)(ws:W F):Am e h j o r l y t (O ws)=q6 h (r6 e j o false r y) (r6 e j o true l t) (O ws):=by set s:=r6 e j o false r y;set m:=r6 e j o true l t;have v:∀ a c d f,(beq a.tt j=false->beq a.tt o=false->B0 e r l a a.tt a.lo a.hi c (O d) [] f=j5 s m a c (O d) [] f/\K4 e h l a a.tt a.lo a.hi c (O d) [] f=m5 h m a c (O d) [] f/\K3 e h r l a a.tt a.lo a.hi c (O d) [] f=k6 h s m a c (O d) [] f)/\(beq a.tt j=false->beq a.tt o=true->t1 e j r l y t a a.tt a.lo a.hi c (O d) [] f=j5 s m a c (O d) [] f/\G1 e h j l t a a.tt a.lo a.hi c (O d) [] f=m5 h m a c (O d) [] f/\A3 e h j r l y t a a.tt a.lo a.hi c (O d) [] f=k6 h s m a c (O d) [] f)/\(beq a.tt j=true->t1 e o r l y t a a.tt a.lo a.hi c (O d) [] f=j5 s m a c (O d) [] f/\G1 e h o l t a a.tt a.lo a.hi c (O d) [] f=m5 h m a c (O d) [] f/\A3 e h o r l y t a a.tt a.lo a.hi c (O d) [] f=k6 h s m a c (O d) [] f):=fun a c d f=>⟨fun i p=>let z:=H6 e h r l a c d [] f;let hc:=O3 h a _ _ s m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[s,r6];rw[i,p]) (fun _ _ _ _ _ _ _=>by dsimp only[m,r6];rw[i,p]);⟨z.1.trans hc.1,z.2.1.trans hc.2.1,z.2.2.trans hc.2.2⟩,fun i p=>let z:=Y4 e h j r l y t a c d [] f;let hc:=O3 h a _ _ s m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[s,r6];rw[i,p]) (fun _ _ _ _ _ _ _=>by dsimp only[m,r6];rw[i,p]);⟨z.1.trans hc.1,z.2.1.trans hc.2.1,z.2.2.trans hc.2.2⟩,fun i=>let z:=Y4 e h o r l y t a c d [] f;let hc:=O3 h a _ _ s m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[s,r6];rw[i]) (fun _ _ _ _ _ _ _=>by dsimp only[m,r6];rw[i]);⟨z.1.trans hc.1,z.2.1.trans hc.2.1,z.2.2.trans hc.2.2⟩⟩;have a1:∀ d c f,Dl e j o r l y t (O d) c f=A8 s m (O d) c f:=fun d=>by{induction d with| nil=>intros;rfl| cons a g ih=>intros;dsimp only[Dl,A8,O] at ih ⊢;rw[ih];cases i:beq a.tt j;cases p:beq a.tt o;rw[(v a _ g _).1 i p |>.1];rw[(v a _ g _).2.1 i p |>.1];rw[(v a _ g _).2.2 i |>.1]};have a0:∀ d c f,Dm e h j o r l y t (O d) c f=A9 h s m (O d) c f:=fun d=>by{induction d with| nil=>intros;rfl| cons a g ih=>intros;dsimp only[Dm,A9,O] at ih ⊢;rw[ih];cases i:beq a.tt j;cases p:beq a.tt o;rw[((v a _ g _).1 i p).2.1,((v a _ g _).1 i p).2.2];rw[((v a _ g _).2.1 i p).2.1,((v a _ g _).2.1 i p).2.2];rw[((v a _ g _).2.2 i).2.1,((v a _ g _).2.2 i).2.2]};unfold Am q6;cases beq h 0;{cases ws with| nil=>rfl| cons a q=>dsimp only[O];cases beq a.tt h;rfl;dsimp only;rw[a0 q [a] a.s1];cases i:beq a.tt j;cases p:beq a.tt o;rw[(v a [] q 0).1 i p |>.1];rw[(v a [] q 0).2.1 i p |>.1];rw[(v a [] q 0).2.2 i |>.1]};{exact a1 ws [] 0}
lemma Go (e h i:ℕ)(t r o l:f1)(y:W F):Al e h i t r o l (O y)=q6 h (u7 e i false t o) (u7 e i true r l) (O y):=by set p:=u7 e i false t o;set m:=u7 e i true r l;have s:∀ a c d f,(beq a.tt i=false->t1 e i t r o l a a.tt a.lo a.hi c (O d) [] f=j5 p m a c (O d) [] f/\G1 e h i r l a a.tt a.lo a.hi c (O d) [] f=m5 h m a c (O d) [] f/\A3 e h i t r o l a a.tt a.lo a.hi c (O d) [] f=k6 h p m a c (O d) [] f)/\(beq a.tt i=true->j5 o l a c (O d) [] f=j5 p m a c (O d) [] f/\m5 h l a c (O d) [] f=m5 h m a c (O d) [] f/\k6 h o l a c (O d) [] f=k6 h p m a c (O d) [] f):=fun a c d f=>⟨fun j=>let z:=Y4 e h i t r o l a c d [] f;let hc:=O3 h a _ _ p m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[p,u7];rw[j]) (fun _ _ _ _ _ _ _=>by dsimp only[m,u7];rw[j]);⟨z.1.trans hc.1,z.2.1.trans hc.2.1,z.2.2.trans hc.2.2⟩,fun j=>O3 h a o l p m c d [] f (fun _ _ _ _ _ _ _=>by dsimp only[p,u7];rw[j]) (fun _ _ _ _ _ _ _=>by dsimp only[m,u7];rw[j])⟩;have a1:∀ d c f,Dj e i t r o l (O d) c f=A8 p m (O d) c f:=fun d=>by{induction d with| nil=>intros;rfl| cons a g v=>intros;dsimp only[Dj,A8,O] at v ⊢;rw[v];cases j:beq a.tt i;rw[(s a _ g _).1 j |>.1];rw[(s a _ g _).2 j |>.1]};have a0:∀ d c f,Dk e h i t r o l (O d) c f=A9 h p m (O d) c f:=fun d=>by{induction d with| nil=>intros;rfl| cons a g v=>intros;dsimp only[Dk,A9,O] at v ⊢;rw[v];cases j:beq a.tt i;rw[((s a _ g _).1 j).2.1,((s a _ g _).1 j).2.2];rw[((s a _ g _).2 j).2.1,((s a _ g _).2 j).2.2]};unfold Al q6;cases beq h 0;{cases y with| nil=>rfl| cons a q=>dsimp only[O];cases beq a.tt h;rfl;dsimp only;rw[a0 q [a] a.s1];cases j:beq a.tt i;rw[(s a [] q 0).1 j |>.1];rw[(s a [] q 0).2 j |>.1]};{exact a1 y [] 0}
lemma Fd (v h l f y pz:ℕ)(e:ℕ->ℕ->ℕ->V->Y)(ws:W F):Y1 v h l f y pz e (O ws)=q7 y (fun a b _ _ r i c s j z=>AA false (M6 h l f pz e a b c s j z) (beq (lor (lor r i) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) h)) (fun a b _ _ r i c s j z=>AA false (M8 v h l f pz e a b c s j z) (beq (lor (lor r i) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) h)) (O ws):=by let dA:=M6 h l f pz e;let dO:=M8 v h l f pz e;let fA:n2:=fun a b _ _ r i c s j z=>AA false (dA a b c s j z) (beq (lor (lor r i) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) h);let fO:n2:=fun a b _ _ r i c s j z=>AA false (dO a b c s j z) (beq (lor (lor r i) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) h);have hF:∀ a c d m t o,W4 h dA dO a a.tt a.lo a.hi c (O d) m o=x6 fA fO a c (O d) m t o:=fun a c d=>by{induction d with| nil=>intros;rfl| cons b g p=>intros;dsimp only[W4,x6,O] at p ⊢;rw[p]};have a3:∀ a c d m t o,Dq h y dO a a.tt a.lo a.hi c (O d) m o=D1 y fO a c (O d) m t o:=fun a c d=>by{induction d with| nil=>intros;rfl| cons b g p=>intros;dsimp only[Dq,D1,O] at p ⊢;rw[p,B4,Fk]};have a0:∀ a c d m t o,Ak h dO a a.tt a.lo a.hi c (O d) m o=C7 fO a c (O d) m t o:=fun a c d=>by{induction d with| nil=>intros;rfl| cons b g p=>intros;dsimp only[Ak,C7,O] at p ⊢;rw[p,B4]};have a4:∀ a c d m t o,Dp h y dA dO a a.tt a.lo a.hi c (O d) m o=D0 y fA fO a c (O d) m t o:=fun a c d=>by{induction d with| nil=>intros;rfl| cons b g p=>intros;dsimp only[Dp,D0,O] at p ⊢;rw[p,a0]};have a2:∀ d c t o,Dr h dA dO (O d) c o=D2 fA fO (O d) c t o:=fun d=>by{induction d with| nil=>intros;rfl| cons a g p=>intros;dsimp only[Dr,D2,O] at p ⊢;rw[p,hF]};have a1:∀ d c t o,Ds h y dA dO (O d) c o=D3 y fA fO (O d) c t o:=fun d=>by{induction d with| nil=>intros;rfl| cons a g p=>intros;dsimp only[Ds,D3,O] at p ⊢;rw[p,a4,a3]};unfold Y1 q7;cases beq y 0;{cases ws with| nil=>rfl| cons a q=>dsimp only[O];cases beq a.tt y;rfl;dsimp only;rw[a1 q [a] a.s1 a.s0,hF a [] q [] 0 0]};{exact a2 ws [] 0 0}
lemma Fu (o p m j y v:ℕ)(e:Y)(g f:ℕ->ℕ->ℕ->V->Y):∀ l i,H8 o p m j y v e g f (O l) i (D i)=true<->∃ d a c,l=d.reverse++a::c/\beq (lor j a.s1) p=true/\R3 o p m y v e g f a (d++i) (D (d++i)) (D c) (O c)=true:=by intro l;induction l with| nil=>intro i;simp only[H8,O,ac,false_iff];rintro⟨d,_,_,h,_⟩;cases d.reverse<;>simp at h| cons a tl z =>{intro i;unfold H8 at z ⊢;dsimp only[O];rw[B4,f2,ad,K2,z (a::i)];constructor;{rintro (h1| ⟨d,t,c,s,r,q⟩);{obtain⟨r,q⟩:=Y7 h1;exact⟨[],a,tl,rfl,r,q⟩};{exact⟨d++[a],t,c,by simpa[ay,ax] using s,r,by simpa[ax] using q⟩}};{rintro⟨d,t,c,s,r,q⟩;rcases B7 s with ⟨rfl,h0⟩| ⟨l3,rfl,c1⟩;{simp only[ck] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl (Qg r q)};{exact inr ⟨l3,t,c,c1,r,by simpa[ax] using q⟩}}}
lemma Ga (d m f ls t:ℕ)(g:Y)(j i:ℕ->ℕ->ℕ->V->Y){ws e c:W F}{a:F}(h:ws=e.reverse++a::c):R3 d m f ls t g j i a e (D e) (D c) (O c)=(let q:=xor d a.tt;let p:=sub t a.c;let o:=lor (lor (D e) (D c)) a.a0;let r:=e.reverse++c;let v:F:=⟨q,xor m a.lo,xor m a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩;A4 ls a.tt q&&beq (land p f) f&&q9 d q ws&&((beq o m&&j q p (D (v::r)) (O (v::r)))||(g&&beq (land (sub p a.c) f) f&&beq (lor o a.s0) m&&i q (sub p a.c) (D (v::a::r)) (O (v::a::r))))):=by
 have hc:(ws.map F.tt).contains (xor d a.tt)=(beq (xor d a.tt) a.tt||(e.map F.tt).contains (xor d a.tt)||(c.map F.tt).contains (xor d a.tt)):=by
  have a2:∀ x y:ℕ,beq x y=(x==y):=fun _ _=>rfl;simp only[a2];rw[h];simp only[AL,List.map_reverse,bq,List.contains_append,AK,List.contains_reverse];cases (xor d a.tt)==a.tt<;>cases (e.map F.tt).contains (xor d a.tt)<;>cases (c.map F.tt).contains (xor d a.tt)<;>rfl
 unfold R3 q9;dsimp only;rw[Ad,X1,T9,hc];simp only[T,BJ,ci,List.map_nil,List.contains_nil,BZ];cases A4 ls a.tt (xor d a.tt)<;>cases beq (land (sub t a.c) f) f <;>
 cases beq (xor d a.tt) 0<;>cases beq (xor d a.tt) d<;>cases beq (xor d a.tt) a.tt <;>
 cases (e.map F.tt).contains (xor d a.tt)<;>cases (c.map F.tt).contains (xor d a.tt)<;>simp only[BE,ai,ak,aj,ag,ah]
 . have a0:lor a.s1 (K (e.reverse++c))=K (a::(e.reverse++c)):=rfl;have a1:lor a.s0 (D (e.reverse++c))=D (a::(e.reverse++c)):=rfl
   have s:lor (A (e.reverse++c)) (land a.s1 (K (e.reverse++c)))=A (a::(e.reverse++c)):=by
    rw[<- v4];change A _|||(a.s1&&&e5 _)=(a.s1&&&e5 _)|||A _;exact bd _ _
   have hq:lor a.tt (g4 (e.reverse++c))=g4 (a::(e.reverse++c)):=rfl;simp only[a0,a1,s,hq];have a3:∀ (z c2:Y),AA false c2 z=(z&&c2):=fun z c2=>by cases z<;>rfl
   simp only[f2,a3];have a4:∀ (w:F)(l:W F),lor w.s0 (D l)=D (w::l):=fun _ _=>rfl;change _=_;cases beq (lor (lor (D e) (D c)) a.a0) m<;>cases g<;>cases beq (land (sub (sub t a.c) a.c) f) f<;>cases beq (lor (lor (lor (D e) (D c)) a.a0) a.s0) m<;>simp only[ai,BE,ak,BZ,CA,bh,Bool.or_comm]<;>rfl
lemma v7 {d e c:W F}:lor (lor (K d) (K e)) (K c)=K (T d e c):=by simp only[T,I2,v6,M0,g3,bc]
lemma t5 {d e c:W F}:lor (lor (D d) (D e)) (D c)=D (T d e c):=by simp only[T,i9,v6,M0,g3,bc]
def i5 (b:ℕ)(a:Y)(c d:F):ℕ:=if a then sub b (lor (land c.b d.nc) (land d.b c.nc)) else sub b (lor (land c.a d.nc) (land d.a c.nc))
def i3 (c b:ℕ)(a:Y)(e f:F)(d:W F):Y:=if a then E5 c (d7 b a e f).tt d else E1 (d7 b a e f).tt d
lemma C4 (c t:Y):AA false t c=(c&&t):=by cases c<;>rfl
lemma Nh (j i h g f e d c:Y)(p:j=f)(o:i=e)(m:h=d)(l:g=c):(j||(i||(h||g)))=(((f||e)||d)||c):=by subst p o m l;ac_rfl
lemma x9 (w:F)(r:W F):V.cons w (K r) (D r) (A r) (lor w.tt (g4 r)) (O r)=O (w::r):=rfl
lemma Gd (w x:F)(r:W F):lor (lor (A r) (land x.s1 (K r))) (land w.s1 (lor x.s1 (K r)))=A (w::x::r):=by change lor (lor (A r) (land x.s1 (K r))) (land w.s1 (K (x::r)))=_;rw[s5,s5]
lemma Qc (w a b:F)(r:W F):lor (lor (lor (A r) (land b.s1 (K r))) (land a.s1 (lor b.s1 (K r)))) (land w.s1 (lor a.s1 (lor b.s1 (K r))))=A (w::a::b::r):=by change lor (lor (lor (A r) (land b.s1 (K r))) (land a.s1 (K (b::r)))) (land w.s1 (K (a::b::r)))=_;rw[s5,s5,s5]
lemma E8 {f d e c:W F}{a b:F}(h:f=d.reverse++a::(e.reverse++b::c)):(T d e c).length+2=f.length:=by rw[h];unfold T;simp only[length_append,List.length_reverse,aF];omega
lemma B8 (c x:F)(r:W F):V.cons c (lor x.s1 (K r)) (lor x.s0 (D r)) (lor (A r) (land x.s1 (K r))) (lor c.tt (lor x.tt (g4 r))) (V.cons x (K r) (D r) (A r) (lor x.tt (g4 r)) (O r))=O (c::x::r):=by simp only[O,s5];rfl
lemma Y3 (c a b:F)(r:W F):V.cons c (lor a.s1 (lor b.s1 (K r))) (lor a.s0 (lor b.s0 (D r))) (lor (lor (A r) (land b.s1 (K r))) (land a.s1 (lor b.s1 (K r)))) (lor c.tt (lor a.tt (lor b.tt (g4 r)))) (V.cons a (lor b.s1 (K r)) (lor b.s0 (D r)) (lor (A r) (land b.s1 (K r))) (lor a.tt (lor b.tt (g4 r))) (V.cons b (K r) (D r) (A r) (lor b.tt (g4 r)) (O r)))=O (c::a::b::r):=by have e:lor (A r) (land b.s1 (K r))=A (b::r):=s5 b r;have d:lor (A (b::r)) (land a.s1 (lor b.s1 (K r)))=A (a::b::r):=s5 a (b::r);simp only[e,d];rfl
lemma Ey {c:ℕ}{w x:F}{r:W F}(h:beq (lor (lor (D r) w.s0) x.s0) c=true):D (w::x::r)=c:=by rw[<- beq_eq.mp h];change _|||(x.s0|||D _)=(D _|||_)|||x.s0;rw[bd x.s0 (D _),<- bc,bd _ (D _)]
lemma Fq {f c d g e m l j i:ℕ}{r:W F}(p:r.length=i)(hle:i<=m+3):AA ((e9 f c d g e m).fMono l j i (D r) (O r)) ((e9 f c d g e m).fTight l j (D r) (O r)) (beq i (succ (succ (succ m))))=d6 f c d g e (m+2) false l j r:=by cases o:beq i (succ (succ (succ m)));{have:i≠m+3:=fun h=>by{rw[beq_eq.mpr h] at o;cases o};rw[<- p];exact B6 f c d g e m l j r (by omega)};{have:=beq_eq.mp o;exact (B3 f c d g e m l j r (by omega)).1}
lemma Z9 {f c d g e m l j i:ℕ}{r:W F}(p:r.length=i)(hle:i<=m+1):AA ((e9 f c d g e m).fD2 l j i (D r) (O r)) ((e9 f c d g e m).fD1 l j (D r) (A r) (O r)) (beq (succ (succ i)) (succ (succ (succ m))))=d6 f c d g e (m+2) true l j r:=by cases o:beq (succ (succ i)) (succ (succ (succ m)));{have:succ (succ i)≠m+3:=fun h=>by{rw[beq_eq.mpr h] at o;cases o};rw[<- p];exact Gm f c d g e m l j r (by omega)};{have:=beq_eq.mp o;exact Z2 f c d g e m l j r (by omega)}
lemma Dn (j e:ℕ)(d:Y){ws f g c:W F}{a b:F}(s:ws=f.reverse++a::(g.reverse++b::c))(k:F->ℕ->ℕ->ℕ->ℕ->V->Y):(let i:=if d then lor a.lo b.lo else land a.lo b.lo;let m:=if d then lor a.hi b.hi else land a.hi b.hi;let h:=xor i m;let l:=land i h;let r:=xor h l;let t:=if d then lor a.tt b.tt else land a.tt b.tt;AA (r8 t a b f g (O c) fun v y p q o=>o6 (shiftRight e 5) t i m l h r a b fun z=>k z v y p q o) (r9 j t a b f g (O c) fun v y p q o=>o7 (shiftRight e 5) t i m l h r a b fun z=>k z v y p q o) d)=(i3 j e d a b ws&&k (d7 e d a b) (K (T f g c)) (D (T f g c)) (A (T f g c)) (g4 (T f g c)) (O (T f g c))):=by cases d;{simp only[i3,d7,o6,h7];rw[L2 _ s]};{simp only[i3,d7,o7,g1];rw[L3 _ _ s]}
lemma Fb (l:ℕ)(i:W F)(y v:n2)(P:Y->F->F->W F->Y)(h:∀ f d a e b c,i=d.reverse++a::(e.reverse++b::c)->(if f then v else y) a b (lor (K d) (K e)) (K c) (lor (D d) (D e)) (D c) d e (O c) (if f then lor a.tt b.tt else land a.tt b.tt)=P f a b (T d e c)):let Ex:=∃ d a e b c,i=d.reverse++a::(e.reverse++b::c)/\∃ f:Y,i8 l a.tt b.tt (if f then lor a.tt b.tt else land a.tt b.tt)=true/\P f a b (T d e c)=true;(q7 l y v (O i)=true->Ex)/\((i.map F.tt).Nodup->Ex->q7 l y v (O i)=true):=by intro Ex;have ⟨h1,h2⟩:=v3 l i y v;constructor;{intro m;obtain⟨d,a,e,b,c,g,r⟩:=h1 m;refine⟨d,a,e,b,c,g,?_⟩;rcases r with ⟨j,p⟩| ⟨j,q⟩;{exact⟨false,j,(h false d a e b c g).symm.trans p⟩};{exact⟨true,j,(h true d a e b c g).symm.trans q⟩}};{intro o ⟨d,a,e,b,c,g,f,j,m⟩;apply h2 o;refine⟨d,a,e,b,c,g,?_⟩;cases f;{exact inl ⟨j,(h false d a e b c g).trans m⟩};{exact inr ⟨j,(h true d a e b c g).trans m⟩}}
def N0 (c d e f a n k:ℕ)(b:Y)(i j:F)(l m:W F):Y:=let h:=d7 a b i j;let g:=i5 k b i j;beq (lor (D m) h.s0) f&&beq (land g a) a&&i3 c a b i j l&&d6 c d e f a (n+2) false h.tt g (h::m)
def I3 (f b d e a m p o:ℕ)(h:Y)(i j:F)(q n:W F):Y:=let g:=d7 a h i j;let c:=i5 o h i j;let l:=lor (D n) g.s0;let k:=i3 f a h i j q;beq (land c a) a&&((beq l e&&k&&d6 f b d e a (m+2) false g.tt c (g::n))||(beq (lor l i.s0) e&&beq (land (sub c i.c) a) a&&k&&d6 f b d e a (m+2) false g.tt (sub c i.c) (g::i::n))||(beq (lor l j.s0) e&&beq (land (sub c j.c) a) a&&k&&d6 f b d e a (m+2) false g.tt (sub c j.c) (g::j::n))||(ble (succ p) (succ (succ (succ m)))&&beq (land (sub (sub c i.c) j.c) a) a&&k&&d6 f b d e a (m+2) false g.tt (sub (sub c i.c) j.c) (g::i::j::n)))
def D8 (e f g b a o m:ℕ)(c:Y)(j k:F)(n l:W F):Y:=let d:=d7 a c j k;let h:=i5 m c j k;let i:=K l;beq (lor i d.s1) b&&beq (land h a) a&&(beq (lor i d.s0) b||beq (lor i d.a0) b)&&h8 b (d::l)&&i3 e a c j k n&&d6 e f g b a (o+2) true d.tt h (d::l)
def v8 (f d g b a o p:ℕ)(h:Y)(i j:F)(q m:W F):Y:=let c:=d7 a h i j;let e:=i5 p h i j;let l:=K m;let n:=lor (D m) c.s0;let k:=i3 f a h i j q;beq (land e a) a&&((beq (lor l c.s1) b&&(beq (lor l c.s0) b||beq (lor l c.a0) b)&&h8 b (c::m)&&k&&d6 f d g b a (o+2) true c.tt e (c::m))||(beq (lor n i.s0) b&&beq (land (sub e i.c) a) a&&k&&d6 f d g b a (o+2) true c.tt (sub e i.c) (c::i::m))||(beq (lor n j.s0) b&&beq (land (sub e j.c) a) a&&k&&d6 f d g b a (o+2) true c.tt (sub e j.c) (c::j::m)))
def n5 (c d e f a n k:ℕ)(b:Y)(i j:F)(l m:W F):Y:=let h:=d7 a b i j;let g:=i5 k b i j;beq (lor (K m) h.s1) f&&beq (land g a) a&&i3 c a b i j l&&d6 c d e f a (n+2) true h.tt g (h::m)
def l8 (g d f b a p q:ℕ)(k h:Y)(i j:F)(r m:W F):Y:=let c:=d7 a h i j;let e:=i5 q h i j;let o:=K m;let n:=lor o c.s1;let l:=i3 g a h i j r;beq (land e a) a&&((beq n b&&l&&d6 g d f b a (p+2) true c.tt e (c::m))||(beq (lor n i.s1) b&&beq (land (sub e i.c) a) a&&s9 b o c.s0 c.a0 i.s0 i.a0&&h8 b (c::i::m)&&l&&d6 g d f b a (p+2) true c.tt (sub e i.c) (c::i::m))||(beq (lor n j.s1) b&&beq (land (sub e j.c) a) a&&s9 b o c.s0 c.a0 j.s0 j.a0&&h8 b (c::j::m)&&l&&d6 g d f b a (p+2) true c.tt (sub e j.c) (c::j::m))||(k&&beq (land (sub (sub e i.c) j.c) a) a&&beq (lor b c.s0) b&&l&&d6 g d f b a (p+2) true c.tt (sub (sub e i.c) j.c) (c::i::j::m)))
def U0 (f b e c a n p o:ℕ)(h:Y)(i j:F)(q l:W F):Y:=let g:=d7 a h i j;let d:=i5 o h i j;let m:=lor (K l) g.s1;let k:=i3 f a h i j q;beq (land d a) a&&((beq m c&&k&&d6 f b e c a (n+2) true g.tt d (g::l))||(beq (lor m i.s1) c&&beq (land (sub d i.c) a) a&&k&&d6 f b e c a (n+2) true g.tt (sub d i.c) (g::i::l))||(beq (lor m j.s1) c&&beq (land (sub d j.c) a) a&&k&&d6 f b e c a (n+2) true g.tt (sub d j.c) (g::j::l))||(beq (land (sub (sub d i.c) j.c) a) a&&k&&(if beq (succ (succ p)) (succ (succ (succ n))) then h8 c (g::i::j::l)&&d6 f b e c a (n+2) true g.tt (sub (sub d i.c) j.c) (g::i::j::l) else d6 f b e c a (n+2) true g.tt (sub (sub d i.c) j.c) (g::i::j::l))))
lemma Y5 {l f i g c m r:ℕ}(d:Y){s h j e:W F}{a b:F}(hsz:s.length=m+4)(o:s=h.reverse++a::(j.reverse++b::e)):AA false ((if d then M8 l g c (shiftRight c 5) r (e9 l f i g c m).fTight else M6 g c (shiftRight c 5) r (e9 l f i g c m).fTight) a b h j (O e) (if d then lor a.tt b.tt else land a.tt b.tt)) (beq (lor (lor (lor (D h) (D j)) (D e)) (land (if d then lor a.lo b.lo else land a.lo b.lo) (xor (if d then lor a.lo b.lo else land a.lo b.lo) (if d then lor a.hi b.hi else land a.hi b.hi)))) g)=N0 l f i g c m r d a b s (T h j e):=by have hr:=E8 o;have p:=(B3 l f i g c m (d7 c d a b).tt (i5 r d a b) (d7 c d a b::T h j e) (by simp;omega)).1;cases d;{simp only[N0,i3,i5,d7,M6,h7] at p ⊢;rw[t5];cases t:beq (lor (D (T h j e)) _) g;simp;cases beq (land _ c) c;simp;rw[L2 _ o];dsimp only[o6,Nat.add];have q:D (d7 c false a b::T h j e)=g:=(bd _ _).trans (beq_eq.mp t);simp only[d7,h7] at q;rw[q] at p;rw[x9,p];simp};{simp only[N0,i3,i5,d7,M8,g1] at p ⊢;rw[t5];cases t:beq (lor (D (T h j e)) _) g;simp;cases beq (land _ c) c;simp;rw[L3 _ _ o];dsimp only[o7,Nat.add];have q:D (d7 c true a b::T h j e)=g:=(bd _ _).trans (beq_eq.mp t);simp only[d7,g1] at q;rw[q] at p;rw[x9,p];simp}
lemma L8 {j f i l c m p:ℕ}(d:Y){t g h e:W F}{a b:F}(hsz:t.length=m+2)(o:t=g.reverse++a::(h.reverse++b::e)):AA false ((if d then O2 j c (shiftRight c 5) p (e9 j f i l c m).fD1 else N2 c (shiftRight c 5) p (e9 j f i l c m).fD1) a b (lor (K g) (K h)) (K e) g h (O e) (if d then lor a.tt b.tt else land a.tt b.tt)) (beq (lor (lor (lor (K g) (K h)) (K e)) (xor (if d then lor a.lo b.lo else land a.lo b.lo) (if d then lor a.hi b.hi else land a.hi b.hi))) l)=n5 j f i l c m p d a b t (T g h e):=by have hr:=E8 o;have r:=s5 (d7 c d a b) (T g h e);have s:lor (d7 c d a b).s0 (D (T g h e))=D (d7 c d a b::T g h e):=rfl;have q:=Z2 j f i l c m (d7 c d a b).tt (i5 p d a b) (d7 c d a b::T g h e) (by simp;omega);cases d;{simp only[n5,i3,i5,d7,N2,h7] at r s q ⊢;rw[v7];cases beq (lor (K (T g h e)) _) l;simp;cases beq (land _ c) c;simp;rw[L2 _ o];dsimp only[o6,Nat.add];rw[r,s,x9,q];simp};{simp only[n5,i3,i5,d7,O2,g1] at r s q ⊢;rw[v7];cases beq (lor (K (T g h e)) _) l;simp;cases beq (land _ c) c;simp;rw[L3 _ _ o];dsimp only[o7,Nat.add];rw[r,s,x9,q];simp}
lemma B5 {g d e f c m pz:ℕ}(h i:Y){ws o p j:W F}{a b:F}(hsz:ws.length=m+2)(a3:ws=o.reverse++a::(p.reverse++b::j))(b4:h=true->D ws=f):(if i then H3 g f c (shiftRight c 5) pz h (e9 g d e f c m).fTight (e9 g d e f c m).fD0 (e9 g d e f c m).fD1 else H1 f c (shiftRight c 5) pz h (e9 g d e f c m).fTight (e9 g d e f c m).fD0 (e9 g d e f c m).fD1) a b (lor (K o) (K p)) (K j) o p (O j) (if i then lor a.tt b.tt else land a.tt b.tt)=l8 g d e f c m pz h i a b ws (T o p j):=by have hrl:=E8 a3;set w:=d7 c i a b;set r:=T o p j;set l:=i5 pz i a b;have a1:=Ek f w a o p j;have a0:=Ek f w b o p j;have a4:=s5 w r;have b1:lor w.s0 (D r)=D (w::r):=rfl;have b3:lor w.s0 (lor a.s0 (D r))=D (w::a::r):=rfl;have b2:lor w.s0 (lor b.s0 (D r))=D (w::b::r):=rfl;have z:=Z2 g d e f c m w.tt l (w::r) (by simp;omega);have y:=M3 g d e f c m w.tt (sub l a.c) (w::a::r) (by simp;omega);have v:=M3 g d e f c m w.tt (sub l b.c) (w::b::r) (by simp;omega);have a2:=x9 w r;have s:=B8 w a r;have q:=B8 w b r;have t:=Y3 w a b r;have b0:(h&&(beq (land (sub (sub l a.c) b.c) c) c&&(beq (lor f w.s0) f&&(i3 g c i a b ws&&(e9 g d e f c m).fTight w.tt (sub (sub l a.c) b.c) f (O (w::a::b::r))))))=(h&&beq (land (sub (sub l a.c) b.c) c) c&&beq (lor f w.s0) f&&i3 g c i a b ws&&d6 g d e f c (m+2) true w.tt (sub (sub l a.c) b.c) (w::a::b::r)):=by{cases c1:h;simp;cases c0:beq (lor f w.s0) f;simp;have hm:D (w::a::b::r)=f:=by{rw[i9,X3,<- a3,b4 c1];exact beq_eq.mp c0};have hf:=(B3 g d e f c m w.tt (sub (sub l a.c) b.c) (w::a::b::r) (by simp;omega)).2;rw[hm] at hf;rw[hf];ac_rfl};cases i;{simp only[w,r,l,l8,i3,i5,d7,H1,Z7,Gi,h7] at a1 a0 a4 b1 b3 b2 z y v a2 s q t b0 ⊢;rw[v7];cases beq (land (sub pz _) c) c;simp;simp only[ai,f2,C4,L2 _ a3,o6,a2,s,q,t,a1,a0,a4,b1,b3,b2,z,y,v];exact Nh _ _ _ _ _ _ _ _ (by ac_rfl) (by ac_rfl) (by ac_rfl) b0};{simp only[w,r,l,l8,i3,i5,d7,H3,Ab,Gn,g1] at a1 a0 a4 b1 b3 b2 z y v a2 s q t b0 ⊢;rw[v7];cases beq (land (sub pz _) c) c;simp;simp only[ai,f2,C4,L3 _ _ a3,o7,a2,s,q,t,a1,a0,a4,b1,b3,b2,z,y,v];exact Nh _ _ _ _ _ _ _ _ (by ac_rfl) (by ac_rfl) (by ac_rfl) b0}
lemma Y2 {l f i j c m s:ℕ}(d:Y){v g h e:W F}{a b:F}(hsz:v.length=m+3)(r:v=g.reverse++a::(h.reverse++b::e)):AA false ((if d then Cb l j c (shiftRight c 5) s (e9 l f i j c m).fD0 else An j c (shiftRight c 5) s (e9 l f i j c m).fD0) a b (lor (K g) (K h)) (K e) g h (O e) (if d then lor a.tt b.tt else land a.tt b.tt)) (beq (lor (lor (lor (K g) (K h)) (K e)) (xor (if d then lor a.lo b.lo else land a.lo b.lo) (if d then lor a.hi b.hi else land a.hi b.hi))) j)=D8 l f i j c m s d a b v (T g h e):=by have hr:=E8 r;have q:=Ej j (d7 c d a b) g h e;have t:lor (d7 c d a b).s0 (D (T g h e))=D (d7 c d a b::T g h e):=rfl;have p:=x9 (d7 c d a b) (T g h e);have o:=M3 l f i j c m (d7 c d a b).tt (i5 s d a b) (d7 c d a b::T g h e) (by simp;omega);cases d;{simp only[D8,i3,i5,d7,An,h7] at q t p o ⊢;rw[v7,q,L2 _ r];simp only[o6,t,p,o,f2,C4];ac_rfl};{simp only[D8,i3,i5,d7,Cb,g1] at q t p o ⊢;rw[v7,q,L3 _ _ r];simp only[o7,t,p,o,f2,C4];ac_rfl}
lemma Fj {e d f g c m ls pz:ℕ}{t:W F}(hsz:t.length=m+3):let Ex:=∃ q a s b i,t=q.reverse++a::(s.reverse++b::i)/\∃ h:Y,i8 ls a.tt b.tt (d7 c h a b).tt=true/\v8 e d f g c m pz h a b t (T q s i)=true;(Q9 e g c (shiftRight c 5) ls pz (e9 e d f g c m).fTight (e9 e d f g c m).fD0 (O t)=true->Ex)/\((t.map F.tt).Nodup->Ex->Q9 e g c (shiftRight c 5) ls pz (e9 e d f g c m).fTight (e9 e d f g c m).fD0 (O t)=true):=by unfold Q9;apply Fb ls t _ _ (fun h a b r=>v8 e d f g c m pz h a b t r);intro h q a s b i a2;have:=E8 a2;set w:=d7 c h a b;set r:=T q s i;set p:=i5 pz h a b;set fr:=i3 e c h a b t;have a3:∀ (x:F)(px:ℕ),AA false (AA false (fr&&(e9 e d f g c m).fTight w.tt px g (O (w::x::r))) (beq (land px c) c)) (beq (lor (lor (D r) w.s0) x.s0) g)=(beq (lor (lor (D r) w.s0) x.s0) g&&beq (land px c) c&&fr&&d6 e d f g c (m+2) true w.tt px (w::x::r)):=fun x px=>by{cases hb:beq (lor (lor (D r) w.s0) x.s0) g;simp;cases beq (land px c) c;simp;have hf:=(B3 e d f g c m w.tt px (w::x::r) (by simp;omega)).2;rw[Ey hb] at hf;rw[hf];simp};have a1:=Ej g w q s i;have a0:=a3 a (sub p a.c);have z:=a3 b (sub p b.c);have o:=M3 e d f g c m w.tt p (w::r) (by simp;omega);have v:=x9 w r;have l:=B8 w a r;have j:=B8 w b r;have h0:lor w.s0 (D r)=D (w::r):=rfl;have y:=Dn e c h a2;cases h;{simp only[v8,w,r,p,fr,i3,i5,d7,h7] at a1 a0 z o v l j h0 y ⊢;rw[v7,t5];cases beq (land (sub pz _) c) c;simp;simp only[ai,f2,y,v,l,j];rw[h0,a0,z,a1,o];simp only[C4];ac_rfl};{simp only[v8,w,r,p,fr,i3,i5,d7,g1] at a1 a0 z o v l j h0 y ⊢;rw[v7,t5];cases beq (land (sub pz _) c) c;simp;simp only[ai,f2,y,v,l,j];rw[h0,a0,z,a1,o];simp only[C4];ac_rfl}
lemma Es {f d e g c m ls pz:ℕ}{j:W F}(b0:j.length<=m+3):let Ex:=∃ v a y b l,j=v.reverse++a::(y.reverse++b::l)/\∃ h:Y,i8 ls a.tt b.tt (d7 c h a b).tt=true/\I3 f d e g c m j.length pz h a b j (T v y l)=true;(H0 f g c (shiftRight c 5) (succ (succ (succ m))) j.length ls pz (e9 f d e g c m).fTight (e9 f d e g c m).fMono (O j)=true->Ex)/\((j.map F.tt).Nodup->Ex->H0 f g c (shiftRight c 5) (succ (succ (succ m))) j.length ls pz (e9 f d e g c m).fTight (e9 f d e g c m).fMono (O j)=true):=by unfold H0;apply Fb ls j _ _ (fun h a b r=>I3 f d e g c m j.length pz h a b j r);intro h v a y b l a3;have:=E8 a3;set w:=d7 c h a b;set r:=T v y l;set i:=i5 pz h a b;set fr:=i3 f c h a b j;have hD:AA false (fr&&(e9 f d e g c m).fMono w.tt i (sub j.length 1) g (O (w::r))) (beq (lor (D r) w.s0) g)=(beq (lor (D r) w.s0) g&&fr&&d6 f d e g c (m+2) false w.tt i (w::r)):=by{cases hb:beq (lor (D r) w.s0) g;simp;have hm:D (w::r)=g:=(bd _ _).trans (beq_eq.mp hb);have hf:=B6 f d e g c m w.tt i (w::r) (by simp;omega);rw[hm,(by change _=j.length - 1;simp;omega:(w::r).length=sub j.length 1)] at hf;rw[hf];simp};have a4:∀ (x:F)(px:ℕ),AA false (AA false (fr&&AA ((e9 f d e g c m).fMono w.tt px j.length g (O (w::x::r))) ((e9 f d e g c m).fTight w.tt px g (O (w::x::r))) (beq j.length (succ (succ (succ m))))) (beq (land px c) c)) (beq (lor (lor (D r) w.s0) x.s0) g)=(beq (lor (lor (D r) w.s0) x.s0) g&&beq (land px c) c&&fr&&d6 f d e g c (m+2) false w.tt px (w::x::r)):=fun x px=>by{cases hb:beq (lor (lor (D r) w.s0) x.s0) g;simp;cases beq (land px c) c;simp;rw[<- Ey hb,Fq (by simp;omega) b0];simp};have s:AA false (AA false (fr&&AA ((e9 f d e g c m).fMono w.tt (sub (sub i a.c) b.c) (succ j.length) (D (w::a::b::r)) (O (w::a::b::r))) ((e9 f d e g c m).fTight w.tt (sub (sub i a.c) b.c) (D (w::a::b::r)) (O (w::a::b::r))) (beq (succ j.length) (succ (succ (succ m))))) (beq (land (sub (sub i a.c) b.c) c) c)) (ble (succ j.length) (succ (succ (succ m))))=(ble (succ j.length) (succ (succ (succ m)))&&beq (land (sub (sub i a.c) b.c) c) c&&fr&&d6 f d e g c (m+2) false w.tt (sub (sub i a.c) b.c) (w::a::b::r)):=by{cases b1:ble (succ j.length) (succ (succ (succ m)));simp;cases beq (land (sub (sub i a.c) b.c) c) c;simp;rw[Fq (by simp;omega) (ble_eq.mp b1)];simp};have a2:=a4 a (sub i a.c);have a1:=a4 b (sub i b.c);have z:=x9 w r;have p:=B8 w a r;have o:=B8 w b r;have q:=Y3 w a b r;have t:lor w.s0 (lor a.s0 (lor b.s0 (D r)))=D (w::a::b::r):=rfl;have a0:=Dn f c h a3;cases h;{simp only[I3,w,r,i,fr,i3,i5,d7,h7] at hD a2 a1 s z p o q t a0 ⊢;rw[t5];cases beq (land (sub pz _) c) c;simp;simp only[ai,f2,a0,z,p,o,q,t];rw[hD,a2,a1,s];ac_rfl};{simp only[I3,w,r,i,fr,i3,i5,d7,g1] at hD a2 a1 s z p o q t a0 ⊢;rw[t5];cases beq (land (sub pz _) c) c;simp;simp only[ai,f2,a0,z,p,o,q,t];rw[hD,a2,a1,s];ac_rfl}
lemma Z8 {f d e i c m o pz:ℕ}(g:Y){ws p q l:W F}{a b:F}(hsz:ws.length=o)(hlt:succ o < m+3)(a2:ws=p.reverse++a::(q.reverse++b::l)):(let p0:=i5 pz g a b;let r5:=e9 f d e i c m;AA false (V7 f i c (shiftRight c 5) o (beq (succ (succ o)) (succ (succ (succ m)))) (beq (succ (succ (succ o))) (succ (succ (succ m)))) r5.fD0 r5.fD1 r5.fD2 g a b (lor (K p) (K q)) (K l) p q (O l) (if g then lor a.tt b.tt else land a.tt b.tt) p0 (if g then lor a.lo b.lo else land a.lo b.lo) (if g then lor a.hi b.hi else land a.hi b.hi)) (beq (land p0 c) c))=U0 f d e i c m o pz g a b ws (T p q l):=by have hrl:=E8 a2;set w:=d7 c g a b;set r:=T p q l;set j:=i5 pz g a b;set fr:=i3 f c g a b ws;have hD:=Gm f d e i c m w.tt j (w::r) (by simp;omega);rw[(by change _=o - 1;simp;omega:(w::r).length=sub o 1)] at hD;have b1:=@Z9 f d e i c m w.tt (sub j a.c) o (w::a::r) (by simp;omega) (by omega);have b0:=@Z9 f d e i c m w.tt (sub j b.c) o (w::b::r) (by simp;omega) (by omega);have z:AA (AA ((e9 f d e i c m).fD2 w.tt (sub (sub j a.c) b.c) (succ o) (D (w::a::b::r)) (O (w::a::b::r))) ((e9 f d e i c m).fD1 w.tt (sub (sub j a.c) b.c) (D (w::a::b::r)) (A (w::a::b::r)) (O (w::a::b::r))) (beq (succ (succ (succ o))) (succ (succ (succ m))))) (AA false ((e9 f d e i c m).fD0 w.tt (sub (sub j a.c) b.c) (D (w::a::b::r)) (O (w::a::b::r))) (M5 i (O (w::a::b::r)))) (beq (succ (succ o)) (succ (succ (succ m))))=(if beq (succ (succ o)) (succ (succ (succ m))) then h8 i (w::a::b::r)&&d6 f d e i c (m+2) true w.tt (sub (sub j a.c) b.c) (w::a::b::r) else d6 f d e i c (m+2) true w.tt (sub (sub j a.c) b.c) (w::a::b::r)):=by{cases hc:beq (succ (succ o)) (succ (succ (succ m)));{have:succ (succ o)≠m+3:=fun h=>by{rw[beq_eq.mpr h] at hc;cases hc};simp only[h7];exact Z9 (by simp;omega) (by omega)};{have:=beq_eq.mp hc;simp only[↓reduceIte];rw[Pq,C4,M3 f d e i c m _ _ _ (by simp;omega)]}};dsimp only[U0,V7];rw[v7];cases beq (land j c) c;simp;simp only[ai,f2,Dn f c g a2];have a1:=x9 w r;have t:=B8 w a r;have s:=B8 w b r;have v:=Y3 w a b r;have b2:lor w.s0 (D r)=D (w::r):=rfl;have b4:lor w.s0 (lor a.s0 (D r))=D (w::a::r):=rfl;have b3:lor w.s0 (lor b.s0 (D r))=D (w::b::r):=rfl;have a0:lor w.s0 (lor a.s0 (lor b.s0 (D r)))=D (w::a::b::r):=rfl;have a4:=Gd w a r;have a3:=Gd w b r;have y:=Qc w a b r;dsimp only[w,r,j,fr,d7] at hD b1 b0 z a1 t s v b2 b4 b3 a0 a4 a3 y ⊢;simp only[a1,t,s,v,b2,b4,b3,a0,a4,a3,y];rw[hD,b1,b0,z];simp only[C4];ac_rfl
lemma Qw (d:Y){e f c:W F}:lor (lor (C d e) (C d f)) (C d c)=C d (T e f c):=by cases d;rw[<- i9,<- i9,<- i9,<- i9];exact t5;rw[<- I2,<- I2,<- I2,<- I2];exact v7
lemma D5 (t m j:ℕ)(d:Y)(f p ls pz:ℕ)(ws v y s:W F)(a b:F)(q:Y)(P:g6->Y):(m7 t m j d f p ls pz ws a b (d8 d a) (d8 d b) (lor (C d v) (C d y)) (T v y s) s q).any P=true<->let w:=d7 j q a b;let o:=i5 pz q a b;let r:=T v y s;let z:=C d r;let bD:=lor z (d8 d w);i8 ls a.tt b.tt w.tt=true/\beq (land o j) j=true/\i3 t j q a b ws=true/\((ble (sub p 1) f=true/\beq bD m=true/\(!(d&&beq p f)||(beq (lor z w.s0) m||beq (lor z w.a0) m))=true/\(if d&&beq p f then h8 m (w::r)=true/\P ⟨w.tt,o,w::r⟩=true else P ⟨w.tt,o,w::r⟩=true))\/(ble p f=true/\beq (land (sub o a.c) j) j=true/\((d&&beq p f)||beq (lor bD (d8 d a)) m)=true/\(!(d&&beq (succ p) f)||s9 m z w.s0 w.a0 a.s0 a.a0)=true/\(if d&&beq p f then beq (C false (w::a::r)) m=true/\P ⟨w.tt,sub o a.c,w::a::r⟩=true else if d&&beq (succ p) f then h8 m (w::a::r)=true/\P ⟨w.tt,sub o a.c,w::a::r⟩=true else P ⟨w.tt,sub o a.c,w::a::r⟩=true))\/(ble p f=true/\beq (land (sub o b.c) j) j=true/\((d&&beq p f)||beq (lor bD (d8 d b)) m)=true/\(!(d&&beq (succ p) f)||s9 m z w.s0 w.a0 b.s0 b.a0)=true/\(if d&&beq p f then beq (C false (w::b::r)) m=true/\P ⟨w.tt,sub o b.c,w::b::r⟩=true else if d&&beq (succ p) f then h8 m (w::b::r)=true/\P ⟨w.tt,sub o b.c,w::b::r⟩=true else P ⟨w.tt,sub o b.c,w::b::r⟩=true))\/(ble (succ p) f=true/\beq (land (sub (sub o a.c) b.c) j) j=true/\(if d&&beq (succ p) f then beq (C false (w::a::b::r)) m=true/\P ⟨w.tt,sub (sub o a.c) b.c,w::a::b::r⟩=true else if d&&beq (succ (succ p)) f then h8 m (w::a::b::r)=true/\P ⟨w.tt,sub (sub o a.c) b.c,w::a::b::r⟩=true else P ⟨w.tt,sub (sub o a.c) b.c,w::a::b::r⟩=true))):=by dsimp only;unfold m7;have h1:∀ (c:Y)(l:W g6),(if !c then [] else l).any P=true<->c=true/\l.any P=true:=fun c l=>by{cases c<;>simp};have h2:∀ (c e g:Y)(i h:ℕ)(l:W F),(if c then w5 m e g i h l else []).any P=true<->c=true/\(if e then beq (C false l) m=true/\P ⟨i,h,l⟩=true else if g then h8 m l=true/\P ⟨i,h,l⟩=true else P ⟨i,h,l⟩=true):=fun c e g i h l=>by{cases c<;>cases e<;>cases g<;>simp[Qs]};cases q<;>(simp only[d7,i5,i3,ac,↓reduceIte,h1,any_append,ad,h2,Qw];cases d<;>simp only[d8,ac,↓reduceIte,BE,ai,ah,aj,ak,af,ad,true_and,true_or,false_or,and_assoc,or_assoc])
lemma Eq {h d f o c m q p:ℕ}{i j l e:W F}{a b:F}(g:Y)(r:i.length=m+4):(i8 q a.tt b.tt (d7 c g a b).tt=true/\N0 h d f o c m p g a b i (T j l e)=true)<->(m7 h o c false (succ (succ (succ m))) i.length q p i a b (d8 false a) (d8 false b) (lor (C false j) (C false l)) (T j l e) e g).any (fun s=>d6 h d f o c (m+2) false s.ls s.pz s.ws)=true:=by rw[D5];dsimp only;simp only[N0,ble_eq.mpr (by change i.length - 1<=m+3;omega:sub i.length 1<=succ (succ (succ m))),y9 (by omega:succ (succ (succ m)) < i.length),y9 (by omega:succ (succ (succ m)) < succ i.length),d8,i9,ac,↓reduceIte,BE,ah,aj,true_and,false_and,or_false,af];tauto
lemma Fa {h d f l c m r q:ℕ}{o i j e:W F}{a b:F}(g:Y)(p:o.length<=m+3):(i8 r a.tt b.tt (d7 c g a b).tt=true/\I3 h d f l c m o.length q g a b o (T i j e)=true)<->(m7 h l c false (succ (succ (succ m))) o.length r q o a b (d8 false a) (d8 false b) (lor (C false i) (C false j)) (T i j e) e g).any (fun s=>d6 h d f l c (m+2) false s.ls s.pz s.ws)=true:=by rw[D5];dsimp only;simp only[I3,N1 (by omega:o.length<=succ (succ (succ m))),ble_eq.mpr p,d8,i9,ac,↓reduceIte,BE,ah,aj,ak,true_and,af,ad];tauto
lemma Fl {i d g o c m q p:ℕ}{e j l f:W F}{a b:F}(h:Y)(r:succ e.length < m+3):(i8 q a.tt b.tt (d7 c h a b).tt=true/\U0 i d g o c m e.length p h a b e (T j l f)=true)<->(m7 i o c true (succ (succ (succ m))) e.length q p e a b (d8 true a) (d8 true b) (lor (C true j) (C true l)) (T j l f) f h).any (fun s=>d6 i d g o c (m+2) true s.ls s.pz s.ws)=true:=by rw[D5];dsimp only;simp only[U0,N1 (by omega:e.length<=succ (succ (succ m))),ble_eq.mpr (by omega:e.length<=succ (succ (succ m))),ble_eq.mpr (by omega:succ e.length<=succ (succ (succ m))),j9 (by omega:e.length≠succ (succ (succ m))),j9 (by omega:succ e.length≠succ (succ (succ m))),d8,I2,ac,↓reduceIte,ai,ah,aj,ak,true_and,af,ad];cases beq (succ (succ e.length)) (succ (succ (succ m)))<;>(simp only[ac,↓reduceIte,af];tauto)
lemma D6 {g c d j e m p:ℕ}{i f:Y}{a b:F}{o r:W F}(h:n5 g c d j e m p f a b o r=true):l8 g c d j e m p i f a b o r=true:=by unfold n5 at h;unfold l8;simp only[af,ad] at h ⊢;obtain⟨⟨⟨t,l⟩,q⟩,s⟩:=h;exact⟨l,inl (inl (inl ⟨⟨t,q⟩,s⟩))⟩
lemma Ov {g c d i e m o:ℕ}{f:Y}{a b:F}{l r:W F}(h:D8 g c d i e m o f a b l r=true):v8 g c d i e m o f a b l r=true:=by unfold D8 at h;unfold v8;simp only[af,ad] at h ⊢;obtain⟨⟨⟨⟨⟨t,j⟩,v⟩,s⟩,p⟩,q⟩:=h;exact⟨j,inl (inl ⟨⟨⟨⟨t,v⟩,s⟩,p⟩,q⟩)⟩
lemma Y8 {h d f i c m o z:ℕ}(e:Y){q j l g:W F}{a b:F}(r:q.length=m+2)(s:q=j.reverse++a::(l.reverse++b::g)):(let p:=e9 h d f i c m;let t:=shiftRight c 5;u7 i z e (if e then O2 h c t o p.fD1 else N2 c t o p.fD1) (if e then H3 h i c t o false p.fTight p.fD0 p.fD1 else H1 i c t o false p.fTight p.fD0 p.fD1) a b (lor (K j) (K l)) (K g) j l (O g) (if e then lor a.tt b.tt else land a.tt b.tt))=AA (AA (n5 h d f i c m o e a b q (T j l g)) (l8 h d f i c m o false e a b q (T j l g)) (beq b.tt z)) (l8 h d f i c m o false e a b q (T j l g)) (beq a.tt z):=by have y:=@L8 h d f i c m o e q j l g a b r s;have v:=@B5 h d f i c m o false e q j l g a b r s (by simp);cases e;{simp only[h7] at y v ⊢;dsimp only[u7,h5];rw[y,v]};{simp only[g1] at y v ⊢;dsimp only[u7,h5];rw[y,v]}
lemma Y9 {h d f i c m o v1 z:ℕ}(e:Y){p j l g:W F}{a b:F}(r:p.length=m+2)(s:p=j.reverse++a::(l.reverse++b::g)):(let q:=e9 h d f i c m;let t:=shiftRight c 5;r6 i v1 z e (if e then O2 h c t o q.fD1 else N2 c t o q.fD1) (if e then H3 h i c t o false q.fTight q.fD0 q.fD1 else H1 i c t o false q.fTight q.fD0 q.fD1) a b (lor (K j) (K l)) (K g) j l (O g) (if e then lor a.tt b.tt else land a.tt b.tt))=AA (AA (n5 h d f i c m o e a b p (T j l g)) (AA (n5 h d f i c m o e a b p (T j l g)) (l8 h d f i c m o false e a b p (T j l g)) (beq b.tt v1)) (beq a.tt z)) (AA (n5 h d f i c m o e a b p (T j l g)) (l8 h d f i c m o false e a b p (T j l g)) (beq b.tt z)) (beq a.tt v1):=by have y:=@L8 h d f i c m o e p j l g a b r s;have v:=@B5 h d f i c m o false e p j l g a b r s (by simp);cases e;{simp only[h7] at y v ⊢;dsimp only[r6,h5];rw[y,v]};{simp only[g1] at y v ⊢;dsimp only[r6,h5];rw[y,v]}
lemma Em (j l i e r t s:ℕ)(q:W F)(P:g6->Y):∀ g f,(o5 j l i e r t s q g f (D f)).any P=true<->∃ d a c,g=d.reverse++a::c/\(E6 j l i e r t s q a (D (d++f)) ((d++f).reverse++c) c).any P=true:=by intro g;induction g with| nil=>intro f;simp only[o5,any_nil,ac,false_iff];rintro⟨d,_,_,h,_⟩;cases d.reverse<;>simp at h| cons a y ih =>{intro f;simp only[o5,any_append,ad,K2,ih (a::f)];constructor;{rintro (h1| ⟨d,p,c,o,m⟩);{exact⟨[],a,y,rfl,by simpa using h1⟩};{exact⟨d++[a],p,c,by simpa[ay,ax] using o,by simpa[ax] using m⟩}};{rintro⟨d,p,c,o,m⟩;rcases B7 o with ⟨rfl,v⟩| ⟨z,rfl,c1⟩;{simp only[ck] at v;rcases v with ⟨rfl,rfl⟩;exact inl (by simpa using m)};{exact inr ⟨z,p,c,c1,by simpa[ax] using m⟩}}}
lemma Rk (i g l t c m:ℕ)(p:Y×g6):d6 i g l t c (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws=true->(j8 g p.2.ws||(z6 i t c (succ (succ m)) p).any (fun q=>d6 i g l t c (succ (succ m)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by rcases p with ⟨nb,⟨ls,pz,z⟩⟩;intro h;unfold d6 at h;dsimp only at h;rw[E4,w6] at h;rw[ad];cases d0:j8 g z;swap;left;exact rfl;right;rw[d0] at h;dsimp only at h;cases k1:ble z.length (succ (succ (succ (succ m))));rw[k1] at h;cases h;rw[k1] at h;dsimp only at h;have v1:z.length<=m+4:=ble_eq.mp k1;set r5:=e9 i g l t c m;have c1:∀ (a1:Y)(nD nK:ℕ->ℕ->ℕ->V->Y),z.length<=m+3->(a1=true->succ z.length<=m+3)->(∀ c0 b4 r,r.length=z.length->nD c0 b4 (D r) (O r)=d6 i g l t c (m+2) false c0 b4 r)->(a1=true->∀ c0 b4 r,r.length=succ z.length->nK c0 b4 (D r) (O r)=d6 i g l t c (m+2) false c0 b4 r)->r3 i t c (D z) ls pz a1 nD nK (O z)=true->(o5 i t c (succ (succ (succ m))) z.length ls pz z z [] 0).any (fun s=>d6 i g l t c (m+2) false s.ls s.pz s.ws)=true:=by{intro a1 nD nK l2 s2 r1 r0 hu;unfold r3 at hu;obtain⟨j,a,f,hs,_,hh⟩:=(Fu _ _ _ _ _ _ _ _ _ z []).mp hu;simp only[AE] at hh;rw[Ga i t c ls pz a1 nD nK hs] at hh;apply (Em _ _ _ _ _ _ _ _ _ z []).mpr;refine⟨j,a,f,hs,?_⟩;simp only[AE,af,ad] at hh ⊢;obtain⟨⟨⟨a0,b1⟩,r2⟩,e2⟩:=hh;unfold E6;simp only[a0,b1,r2,i9,ag,ac,↓reduceIte,any_append,Gq,List.any_cons,any_nil,BZ,ble_eq.mpr l2,ai];simp only[ad,af];rcases e2 with ⟨l0,hd⟩| ⟨⟨⟨h0,c3⟩,e3⟩,hk⟩;{left;rw[r1 _ _ _ (by rw[hs];simp;omega)] at hd;exact⟨l0,hd⟩};{right;rw[r0 h0 _ _ _ (by rw[hs];simp;omega)] at hk;exact⟨⟨⟨ble_eq.mpr (s2 h0),c3⟩,e3⟩,hk⟩}};have a3:∀ (d:Y)(y v:n2),(∀ e a b j o f,z=j.reverse++a::(o.reverse++b::f)->i8 ls a.tt b.tt (d7 c e a b).tt=true->(if e then v else y) a b (lor (K j) (K o)) (K f) (lor (D j) (D o)) (D f) j o (O f) (d7 c e a b).tt=true->(m7 i t c d (succ (succ (succ m))) z.length ls pz z a b (d8 d a) (d8 d b) (lor (C d j) (C d o)) (T j o f) f e).any (fun s=>d6 i g l t c (m+2) d s.ls s.pz s.ws)=true)->q7 ls y v (O z)=true->(l9 i t c d (succ (succ (succ m))) z.length ls pz z z [] 0).any (fun s=>d6 i g l t c (m+2) d s.ls s.pz s.ws)=true:=fun d y v i0 l3=>by{obtain⟨j,a,o,b,f,hs,n0⟩:=(v3 ..).1 l3;apply (B2 ..).mpr;simp only[AE];refine⟨j,a,o,b,f,hs,?_⟩;rcases n0 with ⟨a0,hy⟩| ⟨a0,hv⟩;exact⟨false,i0 false a b j o f hs a0 hy⟩;exact⟨true,i0 true a b j o f hs a0 hv⟩};have b0:z.length=m+4->(e9 i g l t c (succ m)).fTight ls pz (D z) (O z)=true->(if beq (C false z) t then (l9 i t c false (succ (succ (succ m))) z.length ls pz z z [] 0).map (fun s=>(false,s)) else []).any (fun q=>d6 i g l t c (m+2) q.1 q.2.ls q.2.pz q.2.ws)=true:=fun f0 ht=>by{dsimp only[e9] at ht;cases a4:beq (D z) t;rw[a4] at ht;cases ht;rw[a4] at ht;dsimp only at ht;rw[Fd] at ht;rw[<- i9,a4];simp only[g1,AT,bj];exact a3 false _ _ (fun e a b j o f hs a0 h1=>(Eq e f0).mp ⟨a0,by cases e<;>exact (Y5 _ f0 hs).symm.trans h1⟩) ht};unfold z6;rw[w6];cases nb;{simp only[ah,aj,g1] at h ⊢;cases h4:beq z.length (succ (succ (succ (succ m))));{rw[h4] at h;dsimp only[e9] at h;have m0:z.length≠m+4:=fun he=>by{rw[beq_eq.mpr he] at h4;cases h4};have b2:z.length<=m+3:=by{omega};have m1:beq (D z) t=true/\H0 i t c (shiftRight c 5) (succ (succ (succ m))) z.length ls pz r5.fTight r5.fMono (O z)=true:=by{by_cases h1:z.length=1;simp only[beq_eq.mpr h1,H2 g h1,d0] at h;exact Y7 h;simp only[j9 h1] at h;exact Y7 h};rw[<- i9,m1.1];simp only[g1,AT,bj];obtain⟨j,a,o,b,f,hs,e,a0,hP⟩:=(Es b2).1 m1.2;apply (B2 ..).mpr;exact⟨j,a,o,b,f,hs,e,by simpa using (Fa e b2).mp ⟨a0,hP⟩⟩};{rw[h4] at h;exact b0 (beq_eq.mp h4) h}};{simp only[ag,ak] at h ⊢;cases h4:beq z.length (succ (succ (succ (succ m))));{rw[h4] at h;simp only[ac,↓reduceIte,any_append,AT,bj,ad];have m0:z.length≠m+4:=fun he=>by{rw[beq_eq.mpr he] at h4;cases h4};have b2:z.length<=m+3:=by{omega};cases h3:beq z.length (succ (succ (succ m)));{rw[h3] at h;have u3:z.length≠m+3:=fun he=>by{rw[beq_eq.mpr he] at h3;cases h3};cases h2:beq (succ z.length) (succ (succ (succ m)));{rw[h2] at h;dsimp only[e9] at h;have v0:succ z.length≠m+3:=fun he=>by{rw[beq_eq.mpr he] at h2;cases h2};have e4:succ z.length < m+3:=by{omega};have k2:N3 i t c (shiftRight c 5) (succ (succ (succ m))) z.length (D z) ls pz r5.fMono r5.fD0 r5.fD1 r5.fD2 (O z)=true:=by{by_cases h1:z.length=1;simp only[beq_eq.mpr h1,H2 g h1,d0] at h;exact h;simp only[j9 h1] at h;exact h};unfold N3 at k2;rw[f2,ad] at k2;rcases k2 with hb| hu;{left;rw[p3] at hb;exact a3 true _ _ (fun e a b j o f hs a0 h1=>(Fl e e4).mp ⟨a0,by cases e<;>exact (Z8 _ rfl e4 hs).symm.trans h1⟩) hb};{right;exact c1 true _ _ b2 (fun _=>by omega) (fun _ _ r hr=>by rw[<- hr];exact B6 i g l t c m _ _ _ (by omega)) (fun _ _ _ r hr=>by rw[<- hr];exact B6 i g l t c m _ _ _ (by omega)) hu}};{rw[h2] at h;dsimp only[e9] at h;have b3:z.length=m+2:=by{have:=beq_eq.mp h2;omega};have a2:∀ (d3:Y),(d3=true->D z=t)->∀ e a b j o f,z=j.reverse++a::(o.reverse++b::f)->i8 ls a.tt b.tt (d7 c e a b).tt=true->l8 i g l t c m pz d3 e a b z (T j o f)=true->(m7 i t c true (succ (succ (succ m))) z.length ls pz z a b (d8 true a) (d8 true b) (lor (C true j) (C true o)) (T j o f) f e).any (fun s=>d6 i g l t c (m+2) true s.ls s.pz s.ws)=true:=fun d3 l1 e a b j o f hs a0 hP=>by{rw[D5];dsimp only;simp only[l8,af,ad] at hP;obtain⟨b1,e2⟩:=hP;simp only[N1 (by omega:z.length<=succ (succ (succ m))),ble_eq.mpr (by omega:z.length<=succ (succ (succ m))),ble_eq.mpr (by omega:succ z.length<=succ (succ (succ m))),j9 (by omega:z.length≠succ (succ (succ m))),beq_eq.mpr (by omega:succ z.length=succ (succ (succ m))),d8,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and];rcases e2 with ((⟨⟨l0,hf⟩,he⟩| ⟨⟨⟨⟨⟨e3,c3⟩,j0⟩,e1⟩,hf⟩,he⟩)| ⟨⟨⟨⟨⟨k3,e0⟩,j0⟩,e1⟩,hf⟩,he⟩)| ⟨⟨⟨⟨p2,k0⟩,q0⟩,hf⟩,he⟩;{exact⟨a0,b1,hf,inl ⟨l0,he⟩⟩};{exact⟨a0,b1,hf,inr (inl ⟨c3,e3,j0,e1,he⟩)⟩};{exact⟨a0,b1,hf,inr (inr (inl ⟨e0,k3,j0,e1,he⟩))⟩};{exact⟨a0,b1,hf,inr (inr (inr ⟨k0,by rwa [X3,<- hs,l1 p2],he⟩))⟩}};have c2:r3 i t c (D z) ls pz true (fun c0 b4 p1 p0=>r5.fMono c0 b4 (succ (succ m)) p1 p0) r5.fTight (O z)=true->(o5 i t c (succ (succ (succ m))) z.length ls pz z z [] 0).any (fun s=>d6 i g l t c (m+2) false s.ls s.pz s.ws)=true:=fun hu=>c1 true _ _ b2 (fun _=>by omega) (fun c0 b4 r hr=>by have hf:=B6 i g l t c m c0 b4 r (by omega);rw[hr,b3] at hf;exact hf) (fun _ _ _ r hr=>(B3 i g l t c m _ _ r (by omega)).1) hu;unfold Aq at h;cases a4:beq (D z) t;{rw[a4] at h;dsimp only[Nat.add] at h;rw[Jt] at h;cases hf:z.filter (fun w=>!h6 (xor t (A z)) w) with| nil =>{rw[hf] at h;dsimp only at h;rw[f2,ad] at h;rcases h with hb| hu;{left;rw[p3] at hb;exact a3 true _ _ (fun e a b j o f hs a0 h1=>a2 false (by simp) e a b j o f hs a0 (by cases e<;>exact (B5 false _ b3 hs (by simp)).symm.trans h1)) hb};{exact inr (c2 hu)}}| cons u1 o1 =>{cases o1 with| nil =>{rw[hf] at h;dsimp only at h;rw[f2,ad] at h;rcases h with hb| hu;{left;rw[Go,p3] at hb;exact a3 true _ _ (fun e a b j o f hs a0 h1=>a2 false (by simp) e a b j o f hs a0 (by cases e<;>(have d1:=(Y8 _ b3 hs).symm.trans h1;cases ha:beq a.tt u1.tt<;>cases s1:beq b.tt u1.tt<;>simp only[ha,s1] at d1<;>first| exact D6 d1| exact d1))) hb};{exact inr (c2 hu)}}| cons u2 o0 =>{cases o0 with| nil =>{rw[hf] at h;dsimp only at h;left;rw[Gp,p3] at h;exact a3 true _ _ (fun e a b j o f hs a0 h1=>a2 false (by simp) e a b j o f hs a0 (by cases e<;>(have d1:=(Y9 _ b3 hs).symm.trans h1;cases t3:beq a.tt u1.tt<;>cases t2:beq b.tt u2.tt<;>cases t0:beq a.tt u2.tt<;>cases s3:beq b.tt u1.tt<;>simp only[t3,t2,t0,s3] at d1<;>first| exact D6 d1| exact d1))) h}| cons _ _=>rw[hf] at h;dsimp only at h;left;rw[R7,p3] at h;exact a3 true _ _ (fun e a b j o f hs a0 h1=>a2 false (by simp) e a b j o f hs a0 (D6 (by cases e<;>exact (L8 _ b3 hs).symm.trans h1))) h}}};{rw[a4] at h;rw[f2,ad] at h;rcases h with hb| hu;{left;rw[p3] at hb;exact a3 true _ _ (fun e a b j o f hs a0 h1=>a2 true (fun _=>beq_eq.mp a4) e a b j o f hs a0 (by cases e<;>exact (B5 true _ b3 hs (fun _=>beq_eq.mp a4)).symm.trans h1)) hb};{exact inr (c2 hu)}}}};{rw[h3] at h;dsimp only[e9] at h;have g0:=beq_eq.mp h3;unfold Ap at h;rw[f2,ad] at h;rcases h with hb| hu;{left;have d2:∀ e a b j o f,z=j.reverse++a::(o.reverse++b::f)->i8 ls a.tt b.tt (d7 c e a b).tt=true->v8 i g l t c m pz e a b z (T j o f)=true->(m7 i t c true (succ (succ (succ m))) z.length ls pz z a b (d8 true a) (d8 true b) (lor (C true j) (C true o)) (T j o f) f e).any (fun s=>d6 i g l t c (m+2) true s.ls s.pz s.ws)=true:=fun e a b j o f _ a0 hP=>by{rw[D5];dsimp only;simp only[v8,af,ad] at hP;obtain⟨b1,e2⟩:=hP;simp only[N1 (by omega:z.length<=succ (succ (succ m))),ble_eq.mpr (by omega:z.length<=succ (succ (succ m))),beq_eq.mpr (by omega:z.length=succ (succ (succ m))),j9 (by omega:succ z.length≠succ (succ (succ m))),d8,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and];rcases e2 with (⟨⟨⟨⟨s0,u0⟩,e1⟩,hf⟩,he⟩| ⟨⟨⟨e3,c3⟩,hf⟩,he⟩)| ⟨⟨⟨k3,e0⟩,hf⟩,he⟩;{exact⟨a0,b1,hf,inl ⟨s0,(ad ..).mpr u0,e1,he⟩⟩};{exact⟨a0,b1,hf,inr (inl ⟨c3,by rw[Q5,t5];exact e3,he⟩)⟩};{exact⟨a0,b1,hf,inr (inr (inl ⟨e0,by rw[Q5,t5];exact k3,he⟩))⟩}};cases a4:beq (D z) t;{rw[a4] at hb;rw[R7,p3] at hb;exact a3 true _ _ (fun e a b j o f hs a0 h1=>d2 e a b j o f hs a0 (Ov (by cases e<;>exact (Y2 _ g0 hs).symm.trans h1))) hb};{rw[a4] at hb;obtain⟨j,a,o,b,f,hs,e,a0,hP⟩:=(Fj g0).1 hb;apply (B2 ..).mpr;exact⟨j,a,o,b,f,hs,e,by simpa using d2 e a b j o f hs a0 hP⟩}};{right;exact c1 false _ _ b2 (by simp) (fun _ _ r hr=>(B3 i g l t c m _ _ r (by omega)).1) (by simp) hu}}};{rw[h4] at h;simp only[g1];exact b0 (beq_eq.mp h4) h}}
lemma Nz (e c f g d m:ℕ)(o:W (Y×g6))(j:o.all (fun p=>!j8 c p.2.ws)=true)(i:(o.flatMap (z6 e g d (succ (succ m)))).all (fun q=>!d6 e c f g d (succ (succ m)) q.1 q.2.ls q.2.pz q.2.ws)=true):o.all (fun p=>!d6 e c f g d (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by rw[bk] at j i ⊢;intro p s;have y:j8 c p.2.ws=false:=by{simpa using j p s};rw[cc];cases h:d6 e c f g d (succ (succ (succ m))) p.1 p.2.ls p.2.pz p.2.ws;{rfl};{exfalso;have l:=Rk e c f g d m p h;rw[y,ak,bp] at l;obtain⟨q,t,r⟩:=l;have v:q ∈ o.flatMap (z6 e g d (succ (succ m))):=List.mem_flatMap.mpr ⟨p,s,t⟩;have:=i q v;simp[r] at this}
lemma Og (f c e g d l:ℕ)(j:W g6)(i:j.all (fun s=>!j8 c s.ws)=true)(h:(j.flatMap (fun s=>z6 f g d (succ (succ l)) (true,s))).all (fun q=>!d6 f c e g d (succ (succ l)) q.1 q.2.ls q.2.pz q.2.ws)=true):j.all (fun s=>!d6 f c e g d (succ (succ (succ l))) true s.ls s.pz s.ws)=true:=by have m:=Nz f c e g d l (j.map (fun s=>(true,s))) (by simpa[List.all_map,Function.comp] using i) (by simpa[List.flatMap_map,Function.comp] using h);simpa[List.all_map,Function.comp] using m
def f3 (a:W F):ℕ:=AG 0 (fun x _ ih=>add x.c ih) a
def u8 (c a b e:ℕ)(d:W F):Y:=!d.isEmpty&&ble d.length (e+1)&&beq (land (sub b (f3 d)) a) a&&beq (C (!beq d.length (e+1)) d) c&&(if beq d.length e then h8 c d else true)
end FastEval
section Soundness
def O1 (x L:ℕ)(P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,c5 x l<=1/\(c5 x l=1->P l)
structure d4 (M:ℕ)(pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:F):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=o9 pairs w.tt
 hhi:w.hi=o8 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:O1 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:O1 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=n8 lanes.length^^^w.c
lemma s4 {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{w:F}(e:d4 M d c w):O1 w.c c.length (fun l=>f9 (c.getD l (0,0)).1 w.tt=true):=by refine⟨e.hc ▸ q3 e.ha.1 e.hb.1,fun l f=>?_⟩;rw[e.hc,t7];have ⟨p,o⟩:=e.ha.2 l f;have ⟨n,k⟩:=e.hb.2 l f;obtain⟨m,j⟩:=Aj p n;refine⟨m,fun g=>(y3 _ _).mpr ?_⟩;rcases j g with i| h;{exact inl (o i)};{exact inr (k h)}
lemma l6 {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:F}(e:d4 M c d w)(r:ℕ):w.s0.testBit r=if h:r < c.length then (w.tt.testBit c[r].1&&!w.tt.testBit c[r].2) else false:=by rw[e.hs0,e.hs1,e.hlo,e.hhi,al,aq,q5,q4];split_ifs with hr;{cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl};{rfl}
lemma l7 {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:F}(e:d4 M c d w)(r:ℕ):w.s1.testBit r=if h:r < c.length then (w.tt.testBit c[r].1 != w.tt.testBit c[r].2) else false:=by rw[e.hs1,e.hlo,e.hhi,aq,q5,q4];split_ifs with hr;{cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl};{rfl}
lemma t4 {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:F}(e:d4 M c d w)(r:ℕ):w.a0.testBit r=if h:r < c.length then (!w.tt.testBit c[r].1&&w.tt.testBit c[r].2) else false:=by rw[e.ha0,e.hs0,e.hs1,e.hlo,e.hhi,aq,al,aq,q5,q4];split_ifs with hr;{cases w.tt.testBit c[r].1<;>cases w.tt.testBit c[r].2<;>rfl};{rfl}
lemma Qd {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:F}(e:d4 M c d w):w.s0|||w.a0=w.s1:=by rw[e.ha0,e.hs0];apply ao;intro r;simp only[an,aq,al];cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma jU {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{a b:F}(e:d4 M d c a)(f:d4 M d c b):let y:=a.tt&&&b.tt;let o:=a.lo&&&b.lo;let v:=a.hi&&&b.hi;let m:=o^^^v;let t:=o&&&m;let z:=m^^^t;let s:=a.a|||b.a;let r:=a.b&&&b.b;let q:=s|||r;d4 M d c ⟨y,o,v,t,m,z,s,r,q,n8 c.length^^^q⟩:=by refine⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩;{rw[y4,e.sub,f.sub]};{rw[e.hlo,f.hlo,Si]};{rw[e.hhi,f.hhi,Sg]};{refine⟨q3 e.ha.1 f.ha.1,fun l g=>?_⟩;rw[t7];have ⟨u1,uP⟩:=e.ha.2 l g;have ⟨v1,vP⟩:=f.ha.2 l g;obtain⟨p,j⟩:=Aj u1 v1;refine⟨p,fun i=>?_⟩;dsimp only;rw[y4];rcases j i with h| h;{rw[uP h,Nat.zero_and]};{rw[vP h,BR]}};{refine⟨r7 e.hb.1,fun l g=>?_⟩;rw[v5];have ⟨u1,uP⟩:=e.hb.2 l g;have ⟨v1,vP⟩:=f.hb.2 l g;obtain⟨p,j⟩:=R6 u1 v1;refine⟨p,fun i=>?_⟩;dsimp only;rw[y4,uP (j i).1,vP (j i).2,ce]}
lemma yI {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{a b:F}(e:d4 M d c a)(f:d4 M d c b):let y:=a.tt|||b.tt;let o:=a.lo|||b.lo;let v:=a.hi|||b.hi;let m:=o^^^v;let t:=o&&&m;let z:=m^^^t;let s:=a.a&&&b.a;let r:=a.b|||b.b;let q:=s|||r;d4 M d c ⟨y,o,v,t,m,z,s,r,q,n8 c.length^^^q⟩:=by refine⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩;{rw[C0,e.sub,f.sub]};{rw[e.hlo,f.hlo,jY]};{rw[e.hhi,f.hhi,jX]};{refine⟨r7 e.ha.1,fun l g=>?_⟩;rw[v5];have ⟨u1,uP⟩:=e.ha.2 l g;have ⟨v1,vP⟩:=f.ha.2 l g;obtain⟨p,j⟩:=R6 u1 v1;refine⟨p,fun i=>?_⟩;dsimp only;rw[C0,uP (j i).1,vP (j i).2];rfl};{refine⟨q3 e.hb.1 f.hb.1,fun l g=>?_⟩;rw[t7];have ⟨u1,uP⟩:=e.hb.2 l g;have ⟨v1,vP⟩:=f.hb.2 l g;obtain⟨p,j⟩:=Aj u1 v1;refine⟨p,fun i=>?_⟩;dsimp only;rw[C0];rcases j i with h| h;{rw[uP h,bd,M2 (by rw[be,ce])]};{rw[vP h,M2 (by rw[be,ce])]}}
lemma jV {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{a:F}(j:∀ o ∈ c,M.testBit o.1=true/\M.testBit o.2=true)(f:∀ p ∈ d,p.1&&&M=p.1)(e:d4 M c d a):let q:=2^c.length - 1;let z:=q^^^a.lo;let hi:=q^^^a.hi;d4 M c d ⟨M^^^a.tt,z,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩;{apply ao;intro r;have i:=congrArg (fun n=>n.testBit r) e.sub;simp only[al,aq] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp};{rw[e.hlo,Sj (fun o h=>(j o h).1)]};{rw[e.hhi,Sh (fun o h=>(j o h).2)]};{rw[e.hs1];apply ao;intro r;simp only[aq];cases (2^c.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl};{rw[e.ha0,e.hs0,e.hs1,e.hlo,e.hhi];apply ao;intro r;simp only[al,aq,ap,q5,q4];by_cases y:r < c.length;{simp only[y,↓reduceDIte,decide_true];cases a.tt.testBit c[r].1<;>cases a.tt.testBit c[r].2<;>rfl};{simp[y]}};{rw[e.ha0];apply ao;intro r;simp only[aq];cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl};{refine⟨e.hb.1,fun l m=>?_⟩;obtain⟨v,t⟩:=e.hb.2 l m;refine⟨v,fun s=>?_⟩;have g:d.getD l (0,0) ∈ d:=by{rw[cn,co m];exact bu m};dsimp only;rw[H4 (f _ g),t s,Nat.xor_self]};{refine⟨e.ha.1,fun l m=>?_⟩;obtain⟨v,t⟩:=e.ha.2 l m;refine⟨v,fun s=>?_⟩;have g:d.getD l (0,0) ∈ d:=by{rw[cn,co m];exact bu m};dsimp only;rw[H4 (f _ g),t s,Nat.xor_zero]};{rw[e.hc,bd]};{exact e.hnc}
lemma Qt {M:ℕ}{j:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{a b:F}{r:ℕ}(a2:∀ p ∈ c,p.1≠0)(i:d4 M j c a)(q:d4 M j c b)(o:r < 64^c.length)(g:∀ l < c.length,32<=c5 r l)(a0:∀ l < c.length,c5 r l<=62)(m:Y):(if m then sub r (lor (land a.b b.nc) (land b.b a.nc)) else sub r (lor (land a.a b.nc) (land b.a a.nc)))=(r+(a.c&&&b.c)) - ((if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b)):=by
 have h:∀ (w:F),d4 M j c w->∀ l < c.length,¬(c5 w.a l=1/\c5 w.b l=1):=fun w hw l e ⟨h1,h2⟩ =>
  a2 _ (by rw[cn,co e];exact bu e) (((hw.hb.2 l e).2 h2).symm.trans ((hw.ha.2 l e).2 h1))
 have y:=X2 c.length r (a.c&&&b.c) o (r7 (s4 i).1) (fun l e=>by
  rw[v5];have h0:=a0 l e;have h1:=((s4 i).2 l e).1;have h2:=((s4 q).2 l e).1;have h3:=(R6 h1 h2).1;omega)
 have b0:∀ (d zc:ℕ),d < 64^c.length->zc < 64^c.length ->
   (∀ l < c.length,c5 d l<=1/\c5 d l+c5 (a.c&&&b.c) l=c5 zc l)->sub r d=(r+(a.c&&&b.c)) - zc:=by
  intro d zc a1 z f;have t:=l4 c.length r d o a1 (fun l e=>by have h1:=g l e;have h2:=(f l e).1;omega)
  have s:=l4 c.length (r+(a.c&&&b.c)) zc y.1 z (fun l e=>by rw[y.2 l e];have h1:=g l e;have h2:=(f l e).1;have h3:=(f l e).2;omega)
  exact Oq c.length _ _ t.1 s.1 (fun l e=>by
   change c5 (r - d) l=c5 (r+(a.c&&&b.c) - zc) l;rw[t.2 l e,s.2 l e,y.2 l e];have h1:=g l e;have h2:=(f l e).1;have h3:=(f l e).2;omega)
 have v:∀ l (e:l < c.length),
   c5 a.nc l=1^^^(c5 a.a l|||c5 a.b l)/\c5 b.nc l=1^^^(c5 b.a l|||c5 b.b l) /\
   c5 a.c l=c5 a.a l|||c5 a.b l/\c5 b.c l=c5 b.a l|||c5 b.b l:=fun l e =>
  ⟨by rw[i.hnc,i.hc,Gr,En _ _ e,t7],
   by rw[q.hnc,q.hc,Gr,En _ _ e,t7],
   by rw[i.hc,t7],by rw[q.hc,t7]⟩
 cases m<;>simp only[↓reduceIte,ac,g7,g3]
 . exact b0 _ _ (q3 (r7 i.ha.1) (r7 q.ha.1))
    (q3 (q3 i.ha.1 q.ha.1) (r7 i.hb.1))
    (fun l e=>by obtain⟨e1,e2,e3,e4⟩:=v l e;simpa[t7,v5,e1,e2,e3,e4] using Qf (i.ha.2 l e).1 (i.hb.2 l e).1 (q.ha.2 l e).1 (q.hb.2 l e).1 (h a i l e) (h b q l e))
 . exact b0 _ _ (q3 (r7 i.hb.1) (r7 q.hb.1))
    (q3 (r7 i.ha.1) (q3 i.hb.1 q.hb.1))
    (fun l e=>by obtain⟨e1,e2,e3,e4⟩:=v l e;simpa[t7,v5,e1,e2,e3,e4] using Qq (i.ha.2 l e).1 (i.hb.2 l e).1 (q.ha.2 l e).1 (q.hb.2 l e).1 (h a i l e) (h b q l e))
lemma Ob {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{a b:F}(h:d4 M d c a)(g:d4 M d c b)(e:Y):∀ l < c.length,let r:=if e then a.a&&&b.a else a.a|||b.a;let q:=if e then a.b|||b.b else a.b&&&b.b;let p:=r|||q;c5 (a.c&&&b.c) l<=c5 p l:=by intro l f;have o:=(h.ha.2 l f).1;have m:=(h.hb.2 l f).1;have j:=(g.ha.2 l f).1;have i:=(g.hb.2 l f).1;rw[h.hc,g.hc];cases e<;>simp only[↓reduceIte,ac,v5,t7];{exact Op o m j i};{exact Pe o m j i}
lemma Sc (M p q a b z:ℕ)(c:z ∈ d9 M a b)(d:z.testBit p≠z.testBit q):a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by simp only[d9,ba,aN,bb] at c;rcases c.1 with rfl| rfl<;>revert d<;>simp only[al,an]<;>cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma jT (M p q:ℕ)(e:M.testBit p=true)(d:M.testBit q=true)(a z:ℕ)(c:z ∈ e8 M a)(f:z.testBit p≠z.testBit q):a.testBit p≠a.testBit q:=by simp only[e8,ba,bb] at c;rcases c with ⟨rfl,_⟩;revert f;simp only[aq,e,d];cases a.testBit p<;>cases a.testBit q<;>simp
lemma I4 (M p q a b z:ℕ)(c:z ∈ d9 M a b)(d:z.testBit p=true/\z.testBit q=false):(a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by simp only[d9,ba,aN,bb] at c;rcases c.1 with rfl| rfl<;>revert d<;>simp only[al,an]<;>cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma Rr (M p q a b z:ℕ)(c:z ∈ d9 M a b)(d:z.testBit p=false/\z.testBit q=true):(a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by simp only[d9,ba,aN,bb] at c;rcases c.1 with rfl| rfl<;>revert d<;>simp only[al,an]<;>cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma L7 {M e:ℕ}{c:W (ℕ×ℕ)}{g:W (ℕ×ℕ)}(y:∀ o ∈ c,M.testBit o.1=true/\e.testBit o.1=true/\M.testBit o.2=true/\e.testBit o.2=false){nu:ℕ}{s:W ℕ}{m:W F}(j:∀ w ∈ m,d4 M c g w)(h:g2 (d9 M) (e8 M) e nu s (m.map F.tt).toFinset):C true m=2^c.length - 1:=by apply ao;intro r;rw[j6,ap];by_cases l:r < c.length;{simp only[l,decide_true,bp];have f:=y _ (bu l);have q:e.testBit c[r].1≠e.testBit c[r].2:=by{simp[f.2.1,f.2.2.2]};obtain⟨t,v,z⟩:=Ns (fun w=>w.testBit c[r].1≠w.testBit c[r].2) q (Sc M c[r].1 c[r].2) (jT M c[r].1 c[r].2 f.1 f.2.2.1) h;obtain⟨w,p,rfl⟩:=ar.mp (au.mp v);refine⟨w,p,?_⟩;change w.s1.testBit r=true;rw[l7 (j w p)];simp[l,z]};{simp only[l,decide_false];cases h1:m.any (fun w=>(d8 true w).testBit r);{rfl};{exfalso;obtain⟨w,p,i⟩:=bp.mp h1;change w.s1.testBit r=true at i;rw[l7 (j w p)] at i;simp[l] at i}}
lemma X7 {M e:ℕ}{c:W (ℕ×ℕ)}{f:W (ℕ×ℕ)}(z:∀ o ∈ c,M.testBit o.1=true/\e.testBit o.1=true/\M.testBit o.2=true/\e.testBit o.2=false){v:W ℕ}{m:W F}(i:∀ w ∈ m,d4 M c f w)(h:g2 (d9 M) (e8 M) e 0 v (m.map F.tt).toFinset):C false m=2^c.length - 1:=by apply ao;intro r;rw[j6,ap];by_cases j:r < c.length;{simp only[j,decide_true,bp];have l:=z _ (bu j);have q:e.testBit c[r].1=true/\e.testBit c[r].2=false:=⟨l.2.1,l.2.2.2⟩;obtain⟨t,y,s⟩:=Nt (fun w=>w.testBit c[r].1=true/\w.testBit c[r].2=false) q (I4 M c[r].1 c[r].2) h;obtain⟨w,p,rfl⟩:=ar.mp (au.mp y);refine⟨w,p,?_⟩;change w.s0.testBit r=true;rw[l6 (i w p)];simp[j,s.1,s.2]};{simp only[j,decide_false];cases h1:m.any (fun w=>(d8 false w).testBit r);{rfl};{exfalso;obtain⟨w,p,g⟩:=bp.mp h1;change w.s0.testBit r=true at g;rw[l6 (i w p)] at g;simp[j] at g}}
lemma G7 {M d:ℕ}{c:W (ℕ×ℕ)}{f:W (ℕ×ℕ)}(hp:∀ q ∈ c,M.testBit q.1=true/\d.testBit q.1=true/\M.testBit q.2=true/\d.testBit q.2=false){k nu:ℕ}{v:W ℕ}{i:W F}(p:(i.map F.tt).Nodup)(l:∀ w ∈ i,d4 M c f w)(h:g2 (d9 M) (e8 M) d nu v (i.map F.tt).toFinset)(hle:v.length<=k)(hc:i.length=k+1):C false i=2^c.length - 1:=by have e:=m9 h;rw[br p,bt,hc] at e;have j:v.length=k:=by{omega};apply ao;intro r;rw[j6,ap];by_cases m:r < c.length;{simp only[m,decide_true,bp];have o:=hp _ (bu m);have y:d.testBit c[r].1=true/\d.testBit c[r].2=false:=⟨o.2.1,o.2.2.2⟩;obtain⟨t,ht,z⟩:=X5 (fun w=>w.testBit c[r].1=true/\w.testBit c[r].2=false) y (I4 M c[r].1 c[r].2) h (by rw[br p,bt,hc,j]);obtain⟨w,s,rfl⟩:=ar.mp (au.mp ht);refine⟨w,s,?_⟩;change w.s0.testBit r=true;rw[l6 (l w s)];simp[m,z.1,z.2]};{simp only[m,decide_false];cases h1:i.any (fun w=>(d8 false w).testBit r);{rfl};{exfalso;obtain⟨w,s,g⟩:=bp.mp h1;change w.s0.testBit r=true at g;rw[l6 (l w s)] at g;simp[m] at g}}
lemma Ef {M f:ℕ}{c:W (ℕ×ℕ)}(hp:∀ pq ∈ c,M.testBit pq.1=true/\f.testBit pq.1=true/\M.testBit pq.2=true/\f.testBit pq.2=false):∀ (zs:W ℕ)(nu:ℕ)(s:P ℕ),g2 (d9 M) (e8 M) f nu zs s->s.card=zs.length->∃ R S:P ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S/\∀ r (hr:r < c.length),(∃ w ∈ R,w.testBit c[r].1=true/\w.testBit c[r].2=false)\/(∃ w ∈ S,w.testBit c[r].1=false/\w.testBit c[r].2=true):=by intro zs;induction zs with| nil=>intro nu s h hc;change s={f} at h;simp[h] at hc| cons z zs ih =>{intro nu s k0 hc;rcases k0 with ⟨l2,⟨⟨A,d,⟨a,b,l0,rfl,hz⟩,a2,hs,rfl⟩,a0⟩| ⟨_,⟨A,d,⟨a,rfl,hz⟩,a2,hs,rfl⟩,a0⟩⟩;{have y:z ∉ d:=fun hm=>a2 (hs ▸ bn _ hm);have l:=m9 a0;rw[bm y] at l;have hs':s=insert a (insert b d):=by{rw[hs];ext x;simp};by_cases m:a ∈ d\/b ∈ d;{have hrc:d.card >= zs.length:=by{rw[hs'] at hc;simp only[aF] at hc;rcases m with l1| k3;{rw[BS,AJ l1] at hc;have:=cm b d;omega};{rw[AJ k3] at hc;have:=cm a d;omega}};have g:(insert z d).card=zs.length+1:=by{rw[bm y];omega};refine⟨s,∅,cv _,BP _,AU _,fun r hr=>?_⟩;have q:=hp _ (bu hr);obtain⟨w,hw,hd⟩:=X5 (fun w=>w.testBit c[r].1=true/\w.testBit c[r].2=false) ⟨q.2.1,q.2.2.2⟩ (I4 M c[r].1 c[r].2) a0 g;rcases aN.mp hw with rfl| d1;{exact (I4 M c[r].1 c[r].2 a b w hz hd).elim (fun h1=>inl ⟨a,hs' ▸ by simp,h1⟩) (fun h2=>inl ⟨b,hs' ▸ by simp,h2⟩)};{exact inl ⟨w,hs' ▸ by simp[d1],hd⟩}};{push Not at m;obtain⟨j,b1⟩:=m;have k1:s.card=d.card+2:=by{rw[hs',bm (by simp[l0,j]),bm b1]};have g:(insert z d).card=zs.length:=by{rw[bm y];simp only[aF] at hc;omega};obtain⟨e4,e3,e1,d3,o,b0⟩:=ih nu (insert z d) a0 g;have c2:∀ {X:P ℕ},X ⊆ insert z d->X.erase z ⊆ d:=fun hX u p=>(aN.mp (hX (re.mp p).2)).resolve_left (re.mp p).1;have e:∀ {X:P ℕ},X ⊆ insert z d->z ∉ X->X ⊆ d:=fun hX k2 u p=>(aN.mp (hX p)).resolve_left (fun he=>k2 (he ▸ p));have i:∀ {X Y:P ℕ},Disjoint X Y->Y ⊆ d->Disjoint (insert a (insert b (X.erase z))) Y:=fun hd hY=>cq.mpr (by intro u p d2;rcases aN.mp p with rfl| h4;exact j (hY d2);rcases aN.mp h4 with rfl| h3;exact b1 (hY d2);exact cq.mp hd (re.mp h3).2 d2);by_cases c3:z ∈ e4;{have t:=e d3 (cq.mp o c3);refine⟨insert a (insert b (e4.erase z)),e3,hs' ▸ bw a (bw b (c2 e1)),t.trans (fun u p=>hs' ▸ by simp[p]),i o t,fun r hr=>?_⟩;rcases b0 r hr with ⟨w,hw,c1⟩| ⟨w,hw,b2⟩;{by_cases a1:w=z;subst a1;exact (I4 M c[r].1 c[r].2 a b w hz c1).elim (fun h1=>inl ⟨a,by simp,h1⟩) (fun h2=>inl ⟨b,by simp,h2⟩);exact inl ⟨w,by simp[a1,hw],c1⟩};{exact inr ⟨w,hw,b2⟩}};{by_cases h0:z ∈ e3;{have v:=e e1 c3;refine⟨e4,insert a (insert b (e3.erase z)),v.trans (fun u p=>hs' ▸ by simp[p]),hs' ▸ bw a (bw b (c2 d3)),(i o.symm v).symm,fun r hr=>?_⟩;rcases b0 r hr with ⟨w,hw,c1⟩| ⟨w,hw,b2⟩;{exact inl ⟨w,hw,c1⟩};{by_cases a1:w=z;subst a1;exact (Rr M c[r].1 c[r].2 a b w hz b2).elim (fun h1=>inr ⟨a,by simp,h1⟩) (fun h2=>inr ⟨b,by simp,h2⟩);exact inr ⟨w,by simp[a1,hw],b2⟩}};{exact⟨e4,e3,(e e1 c3).trans (fun u p=>hs' ▸ by simp[p]),(e d3 h0).trans (fun u p=>hs' ▸ by simp[p]),o,b0⟩}}}};{have y:z ∉ d:=fun hm=>a2 (hs ▸ bn _ hm);have l:=m9 a0;rw[bm y] at l;have hs':s=insert a d:=by{rw[hs];ext x;simp};have j:a ∉ d:=fun hm=>by{rw[hs',AJ hm] at hc;simp only[aF] at hc;omega};have k1:s.card=d.card+1:=by{rw[hs',bm j]};have g:(insert z d).card=zs.length+1:=by{rw[bm y];simp only[aF] at hc;omega};have e2:z=M^^^a:=bb.mp (ba.mp hz).1;refine⟨d,{a},fun u p=>hs' ▸ by simp[p],rb.mpr (hs' ▸ by simp),Finset.disjoint_singleton_right.mpr j,fun r hr=>?_⟩;have q:=hp _ (bu hr);obtain⟨w,hw,hd⟩:=X5 (fun w=>w.testBit c[r].1=true/\w.testBit c[r].2=false) ⟨q.2.1,q.2.2.2⟩ (I4 M c[r].1 c[r].2) a0 g;rcases aN.mp hw with rfl| d1;{right;refine⟨a,cu _,?_⟩;rw[e2,aq,aq,q.1,q.2.2.1] at hd;cases ha1:a.testBit c[r].1<;>cases ha2:a.testBit c[r].2<;>simp_all};{exact inl ⟨w,d1,hd⟩}}}
lemma Fe {M:ℕ}{c:W (ℕ×ℕ)}{b2:W (ℕ×ℕ)}(ws:W F)(f:∀ w ∈ ws,d4 M c b2 w)(R S:P ℕ)(hR:R ⊆ (ws.map F.tt).toFinset)(hS:S ⊆ (ws.map F.tt).toFinset)(z:Disjoint R S)(b1:∀ r (h:r < c.length),(∃ u ∈ R,u.testBit c[r].1=true/\u.testBit c[r].2=false)\/(∃ u ∈ S,u.testBit c[r].1=false/\u.testBit c[r].2=true)):h8 (2^c.length - 1) ws=true:=by rw[H7,af];set c2:=2^c.length - 1;set d:=c2^^^A ws;have l:∀ (v:Y),∀ w ∈ ws,land d (if v then w.a0 else w.s0)≠0->w.tt ∈ (if v then S else R):=by{intro v w j b0;have c3:∃ r,(d&&&(if v then w.a0 else w.s0)).testBit r=true:=by{by_contra k;push Not at k;apply b0;apply ao;intro r;have h0:(d&&&(if v then w.a0 else w.s0)).testBit r=false:=by{cases hb:(d&&&(if v then w.a0 else w.s0)).testBit r with| false=>rfl| true=>exact absurd hb (k r)};rw[g7,ch,h0]};obtain⟨r,g⟩:=c3;rw[al,af] at g;have s:∀ h:r < c.length,(A ws).testBit r=false:=fun h=>by{have ho:=g.1;simp only[d,c2,aq,ap,h,decide_true] at ho;cases hd:(A ws).testBit r<;>simp[hd] at ho ⊢};cases v<;>simp only[ac,↓reduceIte] at g ⊢;{have p:=g.2;rw[l6 (f w j)] at p;split_ifs at p with h;rw[af,cc] at p;have m:w.s1.testBit r=true:=by{rw[l7 (f w j)];simp[h,p.1,p.2]};rcases b1 r h with ⟨u,y,e,i⟩| ⟨u,y,e,i⟩;{obtain⟨a2,o,rfl⟩:=ar.mp (au.mp (hR y));exact (G5 ws r (s h) w j a2 o m (by rw[l7 (f a2 o)];simp[h,e,i])) ▸ y};{obtain⟨a2,o,rfl⟩:=ar.mp (au.mp (hS y));have c1:=G5 ws r (s h) w j a2 o m (by rw[l7 (f a2 o)];simp[h,e,i]);rw[<- c1,p.1] at e;cases e}};{have q:=g.2;rw[t4 (f w j)] at q;split_ifs at q with h;rw[af,cc] at q;have m:w.s1.testBit r=true:=by{rw[l7 (f w j)];simp[h,q.1,q.2]};rcases b1 r h with ⟨u,y,e,i⟩| ⟨u,y,e,i⟩;{obtain⟨a2,o,rfl⟩:=ar.mp (au.mp (hR y));have c1:=G5 ws r (s h) w j a2 o m (by rw[l7 (f a2 o)];simp[h,e,i]);rw[<- c1,q.1] at e;cases e};{obtain⟨a2,o,rfl⟩:=ar.mp (au.mp (hS y));exact (G5 ws r (s h) w j a2 o m (by rw[l7 (f a2 o)];simp[h,e,i])) ▸ y}}};constructor;{rw[bk];intro w j;unfold h6;rw[ad];by_cases h1:land d w.s0=0;exact inl (beq_eq.mpr h1);right;exact beq_eq.mpr (by by_contra h2;exact cq.mp z (l false w j h1) (l true w j h2))};{rw[beq_eq];apply ao;intro r;rw[Pl,ap];by_cases h:r < c.length;{simp only[h,decide_true,bp];rcases b1 r h with ⟨u,y,e,i⟩| ⟨u,y,e,i⟩;{obtain⟨w,j,rfl⟩:=ar.mp (au.mp (hR y));refine⟨w,j,?_⟩;have a0:beq (land d w.a0) 0=true:=beq_eq.mpr (by by_contra b0;exact cq.mp z y (l true w j b0));unfold w4;simp only[a0,g1];by_cases a1:beq (land d w.s0) 0=true;{simp only[a1,g1];rw[l7 (f w j)];simp[h,e,i]};{simp only[a1,h7];rw[l6 (f w j)];simp[h,e,i]}};{obtain⟨w,j,rfl⟩:=ar.mp (au.mp (hS y));refine⟨w,j,?_⟩;have a1:beq (land d w.s0) 0=true:=beq_eq.mpr (by by_contra b0;exact Finset.disjoint_right.mp z y (l false w j b0));unfold w4;simp only[a1,g1];by_cases a0:beq (land d w.a0) 0=true;{simp only[a0,g1];rw[l7 (f w j)];simp[h,e,i]};{simp only[a0,h7];rw[t4 (f w j)];simp[h,e,i]}}};{simp only[h,decide_false];cases ha:ws.any (fun w=>(w4 d w).testBit r);{rfl};{exfalso;obtain⟨w,j,t⟩:=bp.mp ha;unfold w4 at t;split_ifs at t;{rw[l7 (f w j)] at t;simp[h] at t};{rw[t4 (f w j)] at t;simp[h] at t};{rw[l6 (f w j)] at t;simp[h] at t}}}}
lemma X4 {M c:ℕ}{e:W (ℕ×ℕ)}{l:W (ℕ×ℕ)}(hp:∀ v ∈ e,M.testBit v.1=true/\c.testBit v.1=true/\M.testBit v.2=true/\c.testBit v.2=false){k nu:ℕ}{q:W ℕ}{i:W F}(m:(i.map F.tt).Nodup)(j:∀ w ∈ i,d4 M e l w)(h:g2 (d9 M) (e8 M) c nu q (i.map F.tt).toFinset)(hle:q.length<=k)(hc:i.length=k):h8 (2^e.length - 1) i=true:=by have f:=m9 h;rw[br m,bt,hc] at f;by_cases y:q.length+1=k;{have p:=G7 hp m j h (Nat.le_refl _) (by omega);refine Fe i j (i.map F.tt).toFinset ∅ (cv _) (BP _) (AU _) (fun r hr=>?_);left;have g:=congrArg (fun x=>x.testBit r) p;rw[j6,ap] at g;simp only[hr,decide_true,bp] at g;obtain⟨w,z,d⟩:=g;change w.s0.testBit r=true at d;rw[l6 (j w z)] at d;simp only[hr,↓reduceDIte,af,cc] at d;exact⟨w.tt,au.mpr (ar.mpr ⟨w,z,rfl⟩),d.1,d.2⟩};{have s:q.length=k:=by{omega};obtain⟨R,S,hR,hS,o,t⟩:=Ef hp q nu (i.map F.tt).toFinset h (by rw[br m,bt,hc,s]);exact Fe i j R S hR hS o t}
lemma Ei {M d:ℕ}{c:W (ℕ×ℕ)}{l:W (ℕ×ℕ)}(y:∀ r ∈ c,M.testBit r.1=true/\d.testBit r.1=true/\M.testBit r.2=true/\d.testBit r.2=false){k nu:ℕ}{q:W ℕ}{j:W F}(m:(j.map F.tt).Nodup)(p:∀ w ∈ j,d4 M c l w)(h:g2 (d9 M) (e8 M) d nu q (j.map F.tt).toFinset)(hle:q.length<=k)(z:j.length=k):∃ R S:P ℕ,R ⊆ (j.map F.tt).toFinset/\S ⊆ (j.map F.tt).toFinset/\Disjoint R S/\∀ i (t:i < c.length),(∃ u ∈ R,u.testBit c[i].1=true/\u.testBit c[i].2=false)\/(∃ u ∈ S,u.testBit c[i].1=false/\u.testBit c[i].2=true):=by have f:=m9 h;rw[br m,bt,z] at f;by_cases s:q.length+1=k;{have o:=G7 y m p h (Nat.le_refl _) (by omega);refine⟨(j.map F.tt).toFinset,∅,cv _,BP _,AU _,fun i t=>inl ?_⟩;have g:=congrArg (fun x=>x.testBit i) o;rw[j6,ap] at g;simp only[t,decide_true,bp] at g;obtain⟨w,v,e⟩:=g;change w.s0.testBit i=true at e;rw[l6 (p w v)] at e;simp only[t,↓reduceDIte,af,cc] at e;exact⟨w.tt,au.mpr (ar.mpr ⟨w,v,rfl⟩),e.1,e.2⟩};{exact Ef y q nu _ h (by rw[br m,bt,z];omega)}
lemma Pm {M e:ℕ}{c:W (ℕ×ℕ)}{l:W (ℕ×ℕ)}(hp:∀ pq ∈ c,M.testBit pq.1=true/\e.testBit pq.1=true/\M.testBit pq.2=true/\e.testBit pq.2=false){k nu:ℕ}{zs:W ℕ}{j:F}{r:W F}(b0:((j::r).map F.tt).Nodup)(s:∀ w ∈ j::r,d4 M c l w)(h:g2 (d9 M) (e8 M) e nu zs ((j::r).map F.tt).toFinset)(c2:zs.length<=k)(hc:(j::r).length=k):(beq (lor (C true r) j.s0) (2^c.length - 1)||beq (lor (C true r) j.a0) (2^c.length - 1))=true:=by obtain⟨R,S,hR,hS,v,a1⟩:=Ei hp b0 s h c2 hc;have d:=s j (by simp);have f:∀ w ∈ r,d4 M c l w:=fun w t=>s w (by simp[t]);have g:∀ y:Y,(y=true->j.tt ∉ S)->(y=false->j.tt ∉ R)->lor (C true r) (if y then j.s0 else j.a0)=2^c.length - 1:=by{intro y b2 c1;apply ao;intro i;rw[g3,an,ap];by_cases q:i < c.length;{simp only[q,decide_true,ad];rcases a1 i q with ⟨u,z,p,o⟩| ⟨u,z,p,o⟩;{obtain⟨w,t,rfl⟩:=ar.mp (au.mp (hR z));rcases aw.mp t with rfl| m;{cases y;exact absurd z (c1 rfl);right;simp only[g1];rw[l6 d];simp[q,p,o]};{left;rw[j6,bp];exact⟨w,m,by change w.s1.testBit i=true;rw[l7 (f w m)];simp[q,p,o]⟩}};{obtain⟨w,t,rfl⟩:=ar.mp (au.mp (hS z));rcases aw.mp t with rfl| m;{cases y;right;simp only[↓reduceIte,ac];rw[t4 d];simp[q,p,o];exact absurd z (b2 rfl)};{left;rw[j6,bp];exact⟨w,m,by change w.s1.testBit i=true;rw[l7 (f w m)];simp[q,p,o]⟩}}};{simp only[q,decide_false];have a2:(C true r).testBit i=false:=by{rw[j6,BF];intro w t;change ¬ w.s1.testBit i=true;rw[l7 (f w t)];simp[q]};rw[a2,ak];cases y<;>simp only[↓reduceIte,ac];{rw[t4 d];simp[q]};{rw[l6 d];simp[q]}}};rw[ad,beq_eq,beq_eq];by_cases a0:j.tt ∈ R;{exact inl (g true (fun _=>cq.mp v a0) (by simp))};{exact inr (g false (by simp) (fun _=>a0))}
lemma Pn {M g:ℕ}{e:W (ℕ×ℕ)}{t:W (ℕ×ℕ)}(hp:∀ pq ∈ e,M.testBit pq.1=true/\g.testBit pq.1=true/\M.testBit pq.2=true/\g.testBit pq.2=false){k nu:ℕ}{zs:W ℕ}{q s:F}{r:W F}(c1:((q::s::r).map F.tt).Nodup)(y:∀ w ∈ q::s::r,d4 M e t w)(h:g2 (d9 M) (e8 M) g nu zs ((q::s::r).map F.tt).toFinset)(d1:zs.length<=k)(hc:(q::s::r).length=k):s9 (2^e.length - 1) (C true r) q.s0 q.a0 s.s0 s.a0=true:=by obtain⟨R,S,hR,hS,j,a2⟩:=Ei hp c1 y h d1 hc;have c:=y q (by simp);have d:=y s (by simp);have l:∀ w ∈ r,d4 M e t w:=fun w hw=>y w (by simp[hw]);have f:∀ (b1 b2:Y),(b1=true->q.tt ∉ S)->(b1=false->q.tt ∉ R)->(b2=true->s.tt ∉ S)->(b2=false->s.tt ∉ R)->lor (lor (C true r) (if b1 then q.s0 else q.a0)) (if b2 then s.s0 else s.a0)=2^e.length - 1:=by{intro b1 b2 c2 c3 d2 d3;apply ao;intro i;rw[g3,g3,an,an,ap];by_cases p:i < e.length;{simp only[p,decide_true,ad];rcases a2 i p with ⟨u,hu,o,m⟩| ⟨u,hu,o,m⟩;{obtain⟨w,hw,rfl⟩:=ar.mp (au.mp (hR hu));rcases aw.mp hw with rfl| a1;{cases b1;exact absurd hu (c3 rfl);left;right;simp only[g1];rw[l6 c];simp[p,o,m]};{rcases aw.mp a1 with rfl| v;{cases b2;exact absurd hu (d3 rfl);right;simp only[g1];rw[l6 d];simp[p,o,m]};{left;left;rw[j6,bp];exact⟨w,v,by change w.s1.testBit i=true;rw[l7 (l w v)];simp[p,o,m]⟩}}};{obtain⟨w,hw,rfl⟩:=ar.mp (au.mp (hS hu));rcases aw.mp hw with rfl| a1;{cases b1;left;right;simp only[↓reduceIte,ac];rw[t4 c];simp[p,o,m];exact absurd hu (c2 rfl)};{rcases aw.mp a1 with rfl| v;{cases b2;right;simp only[↓reduceIte,ac];rw[t4 d];simp[p,o,m];exact absurd hu (d2 rfl)};{left;left;rw[j6,bp];exact⟨w,v,by change w.s1.testBit i=true;rw[l7 (l w v)];simp[p,o,m]⟩}}}};{simp only[p,decide_false];have b0:(C true r).testBit i=false:=by{rw[j6,BF];intro w hw;change ¬ w.s1.testBit i=true;rw[l7 (l w hw)];simp[p]};rw[b0,ak];cases b1<;>cases b2<;>simp only[↓reduceIte,ac];{rw[t4 c,t4 d];simp[p]};{rw[t4 c,l6 d];simp[p]};{rw[l6 c,t4 d];simp[p]};{rw[l6 c,l6 d];simp[p]}}};unfold s9;simp only[f2,ad,beq_eq];by_cases z:q.tt ∈ R<;>by_cases a0:s.tt ∈ R;{left;exact f true true (fun _=>cq.mp j z) (by simp) (fun _=>cq.mp j a0) (by simp)};{right;left;exact f true false (fun _=>cq.mp j z) (by simp) (by simp) (fun _=>a0)};{right;right;left;exact f false true (by simp) (fun _=>z) (fun _=>cq.mp j a0) (by simp)};{right;right;right;exact f false false (by simp) (fun _=>z) (by simp) (fun _=>a0)}
lemma X8 {M c:ℕ}{nb:Y}{t:W ℕ}{m:W F}(i:(m.map F.tt).Nodup)(h:g2 (d9 M) (e8 M) c nb.toNat t (m.map F.tt).toFinset)(b1:t.length<=1):u5 nb c (M^^^c) m=true:=by cases t with| nil=>obtain⟨a,rfl,ha⟩:=Q2 i h;simp[u5,ha]| cons z t =>{have a1:t=[]:=AI (by simp only[aF] at b1;omega);subst a1;rcases h with ⟨c2,⟨⟨A,d,⟨a,b,c1,rfl,r⟩,g,v,rfl⟩,e⟩| ⟨k,⟨A,d,⟨a,rfl,r⟩,g,v,rfl⟩,e⟩⟩;{change insert z d={c} at e;have o:z ∉ d:=fun hm=>g (v ▸ bn _ hm);have q:d=∅:=by{have hc:=congrArg Finset.card e;rw[bm o,bv] at hc;exact ri.mp (by omega)};subst q;have p:z=c:=AW (by simpa using e);subst p;have hs':(m.map F.tt).toFinset={a,b}:=by{simpa using v};have a0:m.length=2:=by{rw[<- bt F.tt,<- br i,hs',Finset.card_pair c1]};match m,a0,hs' with| [x,y],_,hs' =>{have f:({x.tt,y.tt}:P ℕ)={a,b}:=by{simpa using hs'};have a2:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by{have hx:x.tt ∈ ({a,b}:P ℕ):=f ▸ by{simp};have hy:y.tt ∈ ({a,b}:P ℕ):=f ▸ by{simp};simp only[aN,bb] at hx hy;have b0:x.tt≠y.tt:=by{simpa using (az.mp i).1};rcases hx with l| l<;>rcases hy with j| j<;>first| exact absurd (l.trans j.symm) b0| exact inl ⟨l,j⟩| exact inr ⟨l,j⟩};simp only[d9,ba,aN,bb] at r;rcases a2 with ⟨l,j⟩| ⟨l,j⟩;{rcases r.1 with s| s<;>simp[u5,f2,l,j,<- s]};{rcases r.1 with s| s;{simp only[u5,f2,ad,beq_eq,g7];left;rw[l,j,bf,<- s]};{simp only[u5,f2,ad,beq_eq,g3];right;rw[l,j,bd,<- s]}}}};{cases nb with| false=>simp at k| true =>{change insert z d={c} at e;have o:z ∉ d:=fun hm=>g (v ▸ bn _ hm);have q:d=∅:=by{have hc:=congrArg Finset.card e;rw[bm o,bv] at hc;exact ri.mp (by omega)};subst q;have p:z=c:=AW (by simpa using e);subst p;have hs':(m.map F.tt).toFinset={a}:=by{simpa using v};obtain⟨x,rfl,hx⟩:=Q2 i hs';simp only[e8,ba,bb] at r;have b2:a=M^^^z:=by{have:=congrArg (M^^^·) r.1;simpa[<- BY] using this.symm};simp[u5,f2,hx,b2]}}}
lemma Fn {M e:ℕ}{nb:Y}{zs:W ℕ}{ws:W F}(u3:(ws.map F.tt).Nodup)(k3:∀ w ∈ ws,w.tt&&&M=w.tt)(p1:e≠0)(p0:e≠M)(h:g2 (d9 M) (e8 M) e nb.toNat zs (ws.map F.tt).toFinset)(hle:zs.length<=2):r4 nb M e (M^^^e) ws=true:=by have e1:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=fun a ha=>by{constructor<;>(apply ao;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[al,an,aq,ch] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp)};have t3:∀ {u v p q:ℕ},u≠v->({u,v}:P ℕ)={p,q}->(u=p/\v=q)\/(u=q/\v=p):=fun {u v p q} j he=>by{have hu:u=p\/u=q:=by{simpa using (he ▸ (by simp:u ∈ ({u,v}:P ℕ)):u ∈ ({p,q}:P ℕ))};have hv:v=p\/v=q:=by{simpa using (he ▸ (by simp:v ∈ ({u,v}:P ℕ)):v ∈ ({p,q}:P ℕ))};rcases hu with rfl| rfl<;>rcases hv with rfl| rfl<;>first| exact absurd rfl j| exact inl ⟨rfl,rfl⟩| exact inr ⟨rfl,rfl⟩};have m:∀ {p q z:ℕ},z ∈ d9 M p q->z=p&&&q\/z=p|||q:=fun {p q z} hz=>by{simpa[d9] using (ba.mp hz).1};by_cases h1:zs.length<=1;{have l1:=X8 u3 h h1;cases ws with| nil=>simp[u5] at l1| cons a t =>{cases t with| nil=>simpa[r4,u5] using l1| cons b t2 =>{cases t2 with| nil =>{simp only[u5,r4,f2,ad,beq_eq] at l1 ⊢;rcases l1 with h| h;exact inr (inr (inl h));exact inr (inr (inr (inl h)))}| cons _ _=>simp[u5] at l1}}};{have l3:zs.length=2:=by{omega};have b2:=m9 h;rw[br u3,bt,l3] at b2;match zs,l3 with| [z1,z2],_ =>{have z0:∃ a1 o s1 s2,a1.toNat+o.toNat<=nb.toNat/\n1 (d9 M) (e8 M) a1 (ws.map F.tt).toFinset z1 s1/\n1 (d9 M) (e8 M) o s1 z2 s2/\s2={e}:=by{rcases h with ⟨s1,⟨d1,⟨s2,⟨d2,b1⟩| ⟨y2,d2,b1⟩⟩⟩| ⟨a3,d1,⟨s2,⟨d2,b1⟩| ⟨y2,d2,b1⟩⟩⟩⟩;{exact⟨false,false,s1,s2,by simp,d1,d2,b1⟩};{exact⟨false,true,s1,s2,by simp;omega,d1,d2,b1⟩};{exact⟨true,false,s1,s2,by simp;omega,d1,d2,b1⟩};{exact⟨true,true,s1,s2,by cases nb<;>simp at a3 y2,d1,d2,b1⟩}};obtain⟨a1,o,s1,s2,c1,⟨A1,d,a0,u2,d3,rfl⟩,⟨A2,k1,s,u1,d1,rfl⟩,b1⟩:=z0;have x3:z2 ∉ k1:=fun hm=>u1 (d1 ▸ bn _ hm);have y1:k1=∅:=ri.mp (by have hc:=congrArg Finset.card b1;rw[bm x3,bv] at hc;omega);subst y1;have b3:z2=e:=AW (by simpa using b1);subst z2;have hs1':insert z1 d=A2:=by{simpa using d1};have e2:z1 ∉ d:=fun hm=>u2 (d3 ▸ bn _ hm);have o1:ws≠[]:=fun he=>by{subst he;simp only[List.map_nil,List.toFinset_nil] at d3;cases a1;{rcases a0 with ⟨a,_,_,rfl,_⟩;exact BO a (d3 ▸ bo _ (by simp))};{rcases a0 with ⟨a,rfl,_⟩;exact BO a (d3 ▸ bo _ (by simp))}};match ws,b2,o1 with| [x],_,_ =>{have e4:({x.tt}:P ℕ)=A1∪d:=by{simpa using d3};cases a1 with| false =>{exfalso;rcases a0 with ⟨a,b,k0,rfl,_⟩;have ha:a=x.tt:=bb.mp (e4 ▸ bo _ (by simp));have hb:b=x.tt:=bb.mp (e4 ▸ bo _ (by simp));exact k0 (ha.trans hb.symm)}| true =>{rcases a0 with ⟨a,rfl,c2⟩;have x4:x.tt=a:=(bb.mp (e4 ▸ bo _ (by simp))).symm;have f:z1=M^^^a:=bb.mp (ba.mp c2).1;have l0:d ⊆ {a}:=fun u hu=>by{simpa[x4] using (e4 ▸ bn _ hu:u ∈ ({x.tt}:P ℕ))};cases o with| true=>cases nb<;>simp at c1| false =>{exfalso;rcases s with ⟨u,v,j,rfl,l⟩;have k2:({u,v}:P ℕ) ⊆ {z1,a}:=hs1' ▸ bw z1 l0;have hu:u=z1\/u=a:=by{simpa using k2 (by simp)};have hv:v=z1\/v=a:=by{simpa using k2 (by simp)};have b0:=e1 a (x4 ▸ k3 x (by simp));rcases hu with rfl| rfl<;>rcases hv with rfl| rfl;{exact j rfl};{rcases m l with h| h;exact p1 (h.trans (f ▸ b0.1));exact p0 (h.trans (f ▸ b0.2))};{rcases m l with h| h;exact p1 (h.trans (bf _ _ ▸ f ▸ b0.1));exact p0 (h.trans (bd _ _ ▸ f ▸ b0.2))};{exact j rfl}}}}| [x,y],_,_ =>{have r1:({x.tt,y.tt}:P ℕ)=A1∪d:=by{simpa using d3};have i:∀ u,u ∈ A1∪d->u=x.tt\/u=y.tt:=fun u hu=>by{rw[<- r1] at hu;simpa using hu};have a2:∀ {u v:ℕ},u≠v->insert z1 d={u,v}->e ∈ d9 M u v->∃ w,(w=x.tt\/w=y.tt)/\(e=z1&&&w\/e=z1|||w):=by{intro u v j s0 l;have o0:z1=u\/z1=v:=by{simpa using (s0 ▸ bz _ _:z1 ∈ ({u,v}:P ℕ))};rcases o0 with rfl| rfl;{have hv:v ∈ d:=(aN.mp (s0.symm ▸ (by simp:v ∈ ({z1,v}:P ℕ)))).resolve_left j.symm;exact⟨v,i v (bn _ hv),m l⟩};{have hu:u ∈ d:=(aN.mp (s0.symm ▸ (by simp:u ∈ ({u,z1}:P ℕ)))).resolve_left j;exact⟨u,i u (bn _ hu),(m l).elim (fun h=>inl (by rw[h,bf])) (fun h=>inr (by rw[h,bd]))⟩}};cases a1 with| false =>{rcases a0 with ⟨a,b,k0,rfl,c2⟩;have e3:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by{have ha:=i a (bo _ (by simp));have hb:=i b (bo _ (by simp));rcases ha with rfl| rfl<;>rcases hb with rfl| rfl;{exact absurd rfl k0};{exact m c2};{exact (m c2).elim (fun h=>inl (by rw[h,bf])) (fun h=>inr (by rw[h,bd]))};{exact absurd rfl k0}};cases o with| false =>{rcases s with ⟨u,v,j,rfl,l⟩;obtain⟨w,hw,c3⟩:=a2 j hs1' l;have g:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p/\(p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by{refine⟨?_,?_,?_,?_⟩<;>(apply ao;intro r;simp only[al,an];cases p.testBit r<;>cases q.testBit r<;>rfl)};simp only[r4,f2,ad,beq_eq,g7,g3];rcases e3 with rfl| rfl<;>rcases hw with rfl| rfl<;>rcases c3 with h| h;{simp[h,(g x.tt y.tt).1]};{simp[h,(g x.tt y.tt).2.1]};{simp[h,bf x.tt y.tt,(g y.tt x.tt).1]};{simp[h,bf x.tt y.tt,(g y.tt x.tt).2.1]};{simp[h,(g x.tt y.tt).2.2.1]};{simp[h,(g x.tt y.tt).2.2.2]};{simp[h,bd x.tt y.tt,(g y.tt x.tt).2.2.1]};{simp[h,bd x.tt y.tt,(g y.tt x.tt).2.2.2]}}| true =>{cases nb with| false=>simp at c1| true =>{rcases s with ⟨u,rfl,l⟩;have r2:z1=u:=bb.mp (hs1' ▸ bz z1 d);have m1:z1=M^^^e:=by{have h1:=bb.mp (ba.mp l).1;rw[<- r2] at h1;simpa[<- BY] using (congrArg (M^^^·) h1).symm};simp only[r4,f2,ad,beq_eq,g7,g3,q1];rcases e3 with he| he<;>simp[he.symm.trans m1]}}}| true =>{cases nb with| false=>simp at c1| true =>{cases o with| true=>simp at c1| false =>{rcases a0 with ⟨a,rfl,c2⟩;rcases s with ⟨u,v,j,rfl,l⟩;have w1:a=x.tt\/a=y.tt:=i a (bo _ (by simp));have f:z1=M^^^a:=bb.mp (ba.mp c2).1;obtain⟨w,hw,c3⟩:=a2 j hs1' l;simp only[r4,f2,ad,beq_eq,g7,g3,q1];rcases w1 with rfl| rfl<;>rcases hw with rfl| rfl;{exfalso;have b0:=e1 x.tt (k3 x (by simp));rcases c3 with h| h;exact p1 (h.trans (f ▸ b0.1));exact p0 (h.trans (f ▸ b0.2))};{rcases c3 with h| h<;>simp[(f ▸ h).symm]};{rcases c3 with h| h;{rw[bf] at h;simp[(f ▸ h).symm]};{rw[bd] at h;simp[(f ▸ h).symm]}};{exfalso;have b0:=e1 y.tt (k3 y (by simp));rcases c3 with h| h;exact p1 (h.trans (f ▸ b0.1));exact p0 (h.trans (f ▸ b0.2))}}}}}| [x,y,w],_,_ =>{have l2:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by{have h1:=az.mp u3;have h2:=az.mp h1.2;exact⟨fun he=>h1.1 (by simp[he]),fun he=>h1.1 (by simp[he]),fun he=>h2.1 (by simp[he])⟩};have r0:({x.tt,y.tt,w.tt}:P ℕ)=A1∪d:=by{simpa using d3};have h3:(A1∪d).card=3:=by{rw[<- r0,bm (by simp[l2.1,l2.2.1]),bm (by simp[l2.2.2]),bv]};cases a1 with| true =>{exfalso;rcases a0 with ⟨a,rfl,_⟩;have h0:d.card<=1:=by{cases o;{rcases s with ⟨u,v,j,rfl,_⟩;have v1:(insert z1 d).card=2:=(by rw[hs1',Finset.card_pair j]);rw[bm e2] at v1;omega};{rcases s with ⟨u,rfl,_⟩;have v2:(insert z1 d).card=1:=(by rw[hs1',bv]);rw[bm e2] at v2;omega}};have hu:=bx ({a}:P ℕ) d;rw[bv] at hu;omega}| false =>{rcases a0 with ⟨a,b,k0,rfl,c2⟩;cases o with| true =>{exfalso;rcases s with ⟨u,rfl,_⟩;have v2:(insert z1 d).card=1:=by{rw[hs1',bv]};rw[bm e2] at v2;have hu:=bx ({a,b}:P ℕ) d;have h2:=cm a {b};simp at h2;omega}| false =>{rcases s with ⟨u,v,j,rfl,l⟩;have h0:d.card=1:=by{have v1:(insert z1 d).card=2:=by{rw[hs1',Finset.card_pair j]};rw[bm e2] at v1;omega};obtain⟨c,rfl⟩:=Finset.card_eq_one.mp h0;have h4:=t3 j (by simpa using hs1'.symm);have m0:({a,b,c}:P ℕ)={x.tt,y.tt,w.tt}:=by{rw[r0];ext q;simp only[AX,aN,bb];tauto};have x1:a≠c:=fun he=>by{subst he;have x2:({a,b}:P ℕ)∪{a}={a,b}:=(by ext q;simp);rw[x2] at h3;have:=cm a {b};simp at this;omega};have w0:b≠c:=fun he=>by{subst he;have x2:({a,b}:P ℕ)∪{b}={a,b}:=(by ext q;simp);rw[x2] at h3;have:=cm a {b};simp at this;omega};have c3:e=z1&&&c\/e=z1|||c:=by{rcases h4 with ⟨rfl,rfl⟩| ⟨rfl,rfl⟩;{exact m l};{exact (m l).elim (fun h=>inl (by rw[h,bf])) (fun h=>inr (by rw[h,bd]))}};have p2:∀ p q r:ℕ,(p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r/\(p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by{refine⟨?_,?_,?_,?_⟩<;>(apply ao;intro k;simp only[al,an];cases p.testBit k<;>cases q.testBit k<;>cases r.testBit k<;>rfl)};have ha:a=x.tt\/a=y.tt\/a=w.tt:=by{simpa using (m0 ▸ (by simp:a ∈ ({a,b,c}:P ℕ)):a ∈ ({x.tt,y.tt,w.tt}:P ℕ))};have hb:b=x.tt\/b=y.tt\/b=w.tt:=by{simpa using (m0 ▸ (by simp:b ∈ ({a,b,c}:P ℕ)):b ∈ ({x.tt,y.tt,w.tt}:P ℕ))};have a4:c=x.tt\/c=y.tt\/c=w.tt:=by{simpa using (m0 ▸ (by simp:c ∈ ({a,b,c}:P ℕ)):c ∈ ({x.tt,y.tt,w.tt}:P ℕ))};simp only[r4,f2,ad,beq_eq,g7,g3];rcases a4 with rfl| rfl| rfl<;>rcases ha with rfl| rfl| rfl<;>rcases hb with rfl| rfl| rfl;all_goals first| exact absurd rfl k0| exact absurd rfl x1| exact absurd rfl w0| (rcases m c2 with rfl| rfl<;>rcases c3 with h| h<;>((try rw[bf y.tt x.tt] at h);(try rw[bd y.tt x.tt] at h);(try rw[bf w.tt x.tt] at h);(try rw[bd w.tt x.tt] at h);(try rw[bf w.tt y.tt] at h);(try rw[bd w.tt y.tt] at h);(try rw[(p2 x.tt y.tt w.tt).1] at h);(try rw[(p2 x.tt y.tt w.tt).2.1] at h);(try rw[(p2 x.tt y.tt w.tt).2.2.1] at h);(try rw[(p2 x.tt y.tt w.tt).2.2.2] at h);simp[<- h]))}}}| _::_::_::_::_,hc,_=>simp only[aF] at hc;omega}}
def g5 (ws:W F)(l:ℕ):ℕ:=(ws.map fun w=>c5 w.c l).sum
lemma Oi {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{h:W F}(o:(h.map F.tt).Nodup)(j:∀ w ∈ h,d4 M d c w){l:ℕ}(y:l < c.length):g5 h l<=((h.map F.tt).toFinset.filter (fun t=>f9 (c.getD l (0,0)).1 t=true)).card:=by induction h with| nil=>simp[g5]| cons w e r =>{have hnd':=az.mp o;have f:=j w (by simp);have g:∀ x ∈ e,d4 M d c x:=fun x s=>j x (ca _ s);have i:=r hnd'.2 g;have ⟨hc1,k⟩:=(s4 f).2 l y;simp only[g5,bq,cr,BT,AV];have m:w.tt ∉ (e.map F.tt).toFinset.filter (fun t=>f9 (c.getD l (0,0)).1 t=true):=fun v=>hnd'.1 (au.mp (ba.mp v).1);by_cases p:f9 (c.getD l (0,0)).1 w.tt=true;{simp only[p,g1,bm m];unfold g5 at i;omega};{have q:c5 w.c l=0:=by{by_contra hne;exact p (k (by omega))};simp only[p,q,Nat.zero_add];exact i}}
def m6 (g:ℕ->P ℕ)(e:W (ℕ×ℕ))(k nu pz:ℕ)(ws:W F):Prop :=
 pz < 64^e.length /\
 ∀ l < e.length,
  let f:=(e.getD l (0,0)).1
  let lb_l:=(e.getD l (0,0)).2
  c5 pz l<=62 /\
  ∃ u un:ℕ,∃ av:P ℕ,
   un+nu<=1 /\
   k4 (d9 f) (e8 f) u un (g f) av /\
   (∀ w ∈ ws,g9 f av (w.tt&&&f)) /\
   c5 pz l+lb_l+g5 ws l=32+u+k
lemma Ou {c:ℕ->P ℕ}{d:W (ℕ×ℕ)}{k f e o:ℕ}{m:W F}(h:m6 c d k e o m)(hle:f<=e):m6 c d k f o m:=by refine⟨h.1,fun l q=>?_⟩;obtain⟨j,u,un,r,hun,p,i,g⟩:=h.2 l q;exact⟨j,u,un,r,by omega,p,i,g⟩
lemma G8 {M d:ℕ}{avM_fn:ℕ->P ℕ}{j:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}(s:∀ p ∈ c,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1/\1<=p.2/\¬ i1 (d9 p.1) (e8 p.1) (d&&&p.1) (p.2 - 1) 1 (avM_fn p.1)){k nu pz:ℕ}{zs:W ℕ}{v:W F}(b2:(v.map F.tt).Nodup)(a1:∀ w ∈ v,d4 M j c w)(i:m6 avM_fn c k nu pz v)(b0:g2 (d9 M) (e8 M) d nu zs (v.map F.tt).toFinset)(hle:zs.length<=k):pz&&&g8 c.length=g8 c.length:=by rw[x7 c.length pz i.1];intro l hl;have y:c.getD l (0,0) ∈ c:=by{rw[cn,co hl];exact bu hl};obtain⟨e,q,o,c2,b1⟩:=s _ y;obtain⟨_,u,un,av,a2,r,g,heq⟩:=i.2 l hl;have h:∀ t ∈ (v.map F.tt).toFinset,g9 (c.getD l (0,0)).1 av (t&&&(c.getD l (0,0)).1):=by{intro t ht;obtain⟨w,hw,rfl⟩:=ar.mp (au.mp ht);exact g w hw};obtain⟨m,c1,z⟩:=Eh e q o zs nu (v.map F.tt).toFinset av b0 h;have f:=Fs r z;have a0:(c.getD l (0,0)).2<=u+m:=by{by_contra hlt;exact b1 (R1 f (by omega) a2)};have hfc:=Oi b2 a1 hl;omega
lemma Oe {l o i:ℕ}{d:Y}{g s v t:ℕ}{r m:W F}{a b:F}:∀ (p j:W F)(e:ℕ)(f:W F)(c:g6),(c ∈ m7 l o i d g s v t r a b (d8 d a) (d8 d b) (lor e (C d p)) (T m (p.reverse++j) f) f false\/c ∈ m7 l o i d g s v t r a b (d8 d a) (d8 d b) (lor e (C d p)) (T m (p.reverse++j) f) f true)->c ∈ C1 l o i d g s v t r a (d8 d a) m (p++(b::f)) j e:=by intro p;induction p with| nil =>{intro j e f c q;simp only[ci,C1,bg,BJ,C2,g3,cl] at q ⊢;rcases q with h| h;{exact inl (inl h)};{exact inl (inr h)}}| cons y ys z=>intro j e f c q;simp only[cb,C1,bg];right;apply z (y::j) (lor e (d8 d y)) f c;simpa[ay,ax,p5,g3,bc] using q
lemma Of {j m h:ℕ}{d:Y}{g r t s:ℕ}{q:W F}{a b:F}:∀ (o i:W F)(e:ℕ)(l f:W F)(c:g6),(c ∈ m7 j m h d g r t s q a b (d8 d a) (d8 d b) (lor (lor e (C d o)) (C d l)) (T (o.reverse++i) l.reverse f) f false\/c ∈ m7 j m h d g r t s q a b (d8 d a) (d8 d b) (lor (lor e (C d o)) (C d l)) (T (o.reverse++i) l.reverse f) f true)->c ∈ l9 j m h d g r t s q (o++(a::(l++(b::f)))) i e:=by intro o;induction o with| nil=>intro i e l f c p;simp only[ci,l9,bg,BJ,C2,g3,cl] at p ⊢;left;exact Oe l [] e f c (by simpa using p)| cons y ys v=>intro i e l f c p;simp only[cb,l9,bg];right;apply v (y::i) (lor e (d8 d y)) l f c;simpa[ay,ax,p5,g3,bc] using p
lemma Ps {i j g:ℕ}{f p r q:ℕ}{o:W F}{a:F}:∀ (l h:W F)(d:ℕ)(e:W F)(c:g6),c ∈ E6 i j g f p r q o a (lor d (C false l)) ((l.reverse++h).reverse++e) e->c ∈ o5 i j g f p r q o (l++(a::e)) h d:=by intro l;induction l with| nil=>intro h d e c m;simp only[ci,o5,bg,BJ,C2,g3,cl] at m ⊢;left;exact m| cons y ys s=>intro h d e c m;simp only[cb,o5,bg];right;apply s (y::h) (lor d y.s0) e c;simpa[ay,ax,p5,d8,g3,bc] using m
lemma Gg {d c:W F}(e:d.Perm c)(l:ℕ):g5 d l=g5 c l :=
 (e.map _).sum_eq
lemma Nr {M:ℕ}{s:ℕ->P ℕ}{k1:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{k nu pz:ℕ}{ws r:W F}{a b nw:F}(t:Y)(i:d4 M k1 c a)(m:d4 M k1 c b)(z:nw.tt=if t then a.tt|||b.tt else a.tt&&&b.tt)(d1:nw.c=(if t then a.a&&&b.a else a.a|||b.a)|||(if t then a.b|||b.b else a.b&&&b.b))(m0:nw.tt ∈ d9 M a.tt b.tt)(y:ws.Perm (a::b::r))(e2:m6 s c (k+1) nu pz ws)(l0:∀ l < c.length,32<=c5 pz l)(c1 b2:Y):let b1:=(pz+(a.c&&&b.c)) - nw.c;let pz':=match c1,b2 with| false,false=>b1| true,false=>b1 - a.c| false,true=>b1 - b.c| true,true=>(b1 - a.c) - b.c;let y2:=match c1,b2 with| false,false=>nw::r| true,false=>nw::a::r| false,true=>nw::b::r| true,true=>nw::a::b::r;m6 s c k nu pz' y2/\(b1 < 64^c.length/\∀ l < c.length,c5 b1 l<=62/\c5 b1 l+c5 nw.c l=c5 pz l+c5 (a.c&&&b.c) l):=by have f:=s4 i;have g:=s4 m;have l3:nw.c < 64^c.length:=by{rw[d1];cases t<;>simp only[↓reduceIte,ac];{exact q3 (q3 i.ha.1 m.ha.1) (r7 i.hb.1)};{exact q3 (r7 i.ha.1) (q3 i.hb.1 m.hb.1)}};have a1:∀ l < c.length,c5 nw.c l<=1:=fun l e=>by{rw[d1];cases t<;>simp only[↓reduceIte,ac,v5,t7];{exact Qb (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1};{exact Qe (i.ha.2 l e).1 (i.hb.2 l e).1 (m.ha.2 l e).1 (m.hb.2 l e).1}};have k0:∀ l < c.length,c5 (a.c&&&b.c) l<=1:=fun l e=>by{rw[v5];exact (R6 (f.2 l e).1 (g.2 l e).1).1};have l2:=X2 c.length pz (a.c&&&b.c) e2.1 (r7 f.1) (fun l e=>by have h1:=(e2.2 l e).1;have h2:=k0 l e;omega);have v:=l4 c.length (pz+(a.c&&&b.c)) nw.c l2.1 l3 (fun l e=>by rw[l2.2 l e];have h1:=l0 l e;have h2:=a1 l e;omega);have x1:=Ob i m t;have d:∀ l < c.length,c5 ((pz+(a.c&&&b.c)) - nw.c) l<=62/\31<=c5 ((pz+(a.c&&&b.c)) - nw.c) l/\c5 ((pz+(a.c&&&b.c)) - nw.c) l+c5 nw.c l=c5 pz l+c5 (a.c&&&b.c) l:=fun l e=>by{rw[v.2 l e,l2.2 l e];have h1:=(e2.2 l e).1;have h2:=l0 l e;have h3:=a1 l e;have h4:c5 (a.c&&&b.c) l<=c5 nw.c l:=d1 ▸ x1 l e;omega};have o:∀ l (e:l < c.length),let za:=(c.getD l (0,0)).1;let s1:=(c.getD l (0,0)).2;∃ m1 a0:ℕ,∃ q:P ℕ,a0+nu<=1/\k4 (d9 za) (e8 za) m1 a0 (s za) q/\(∀ w ∈ (nw::a::b::r),g9 za q (w.tt&&&za))/\c5 ((pz+(a.c&&&b.c)) - nw.c) l+s1+g5 (nw::r) l=32+m1+k:=by{intro l e;obtain⟨_,u,un,av,p2,c3,j,heq⟩:=e2.2 l e;have d3:a ∈ ws:=y.mem_iff.mpr (by simp);have d2:b ∈ ws:=y.mem_iff.mpr (by simp);have r2:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have t2:g5 ws l=c5 a.c l+c5 b.c l+g5 r l:=by{rw[Gg y l];simp only[g5,bq,cr];omega};have s0:g5 (nw::r) l=c5 nw.c l+g5 r l:=by{simp only[g5,bq,cr]};have ⟨_,_,n⟩:=d l e;have u2:=(f.2 l e).1;have t3:=(g.2 l e).1;have p:∀ {q:P ℕ},g9 (c.getD l (0,0)).1 q (nw.tt&&&(c.getD l (0,0)).1)->(∀ w ∈ ws,g9 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1))->∀ w ∈ (nw::a::b::r),g9 (c.getD l (0,0)).1 q (w.tt&&&(c.getD l (0,0)).1):=fun w1 l1 w hw=>by{simp only[aw] at hw;rcases hw with rfl| rfl| rfl| w0;exact w1;exact l1 _ d3;exact l1 _ d2;exact l1 w (r2 w w0)};by_cases h0:c5 a.c l=0/\c5 b.c l=0;{have z1:c5 (a.c&&&b.c) l=0:=by{rw[v5,h0.1,h0.2];rfl};rcases Fh av (j a d3) (j b d2) m0 with c2| ⟨a3,x3,z2,x2,v1,v2⟩;{exact⟨u+1,un,av,p2,Fc c3,p c2 j,by omega⟩};{exact⟨u+1,un,insert (nw.tt&&&(c.getD l (0,0)).1) av,p2,Ff c3 x3 x2 v1 v2,p (inr (inr (bz _ _))) (fun w hw=>Z1 (j w hw)),by omega⟩}};{have o1:c5 a.c l=1\/c5 b.c l=1:=by{omega};have e1:nw.tt=a.tt&&&b.tt\/nw.tt=a.tt|||b.tt:=by{cases t<;>simp only[↓reduceIte,ac] at z;exact inl z;exact inr z};have c2:g9 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=o1.elim (fun u3=>Q4 ((f.2 l e).2 u3) (j b d2) e1) (fun u1=>Q4 ((g.2 l e).2 u1) (j a d3) (e1.elim (fun h=>inl (by rw[h,bf])) (fun h=>inr (by rw[h,bd]))));have z0:=(Qa u2 t3).2 o1;rw[v5] at n;exact⟨u,un,av,p2,c3,p c2 j,by omega⟩}};refine⟨?_,v.1,fun l e=>⟨(d l e).1,(d l e).2.2⟩⟩;have e4:∀ (x:F),x.c < 64^c.length->(∀ l < c.length,c5 x.c l<=1)->(x=a\/x=b)->m6 s c k nu (((pz+(a.c&&&b.c)) - nw.c) - x.c) (nw::x::r):=fun x p0 k2 p1=>by{have s2:=l4 c.length ((pz+(a.c&&&b.c)) - nw.c) x.c v.1 p0 (fun l e=>by have h1:=(d l e).2.1;have h2:=k2 l e;omega);refine⟨s2.1,fun l e=>?_⟩;obtain⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have hcx:=k2 l e;rw[s2.2 l e];refine⟨by omega,m1,a0,q,a2,k3,fun w hw=>b0 w (by rcases p1 with rfl| rfl<;>(simp only[aw] at hw ⊢;tauto)),?_⟩;have r0:g5 (nw::x::r) l=c5 x.c l+g5 (nw::r) l:=by{simp only[g5,bq,cr];omega};rw[r0];omega};cases c1<;>cases b2;{exact⟨v.1,fun l e=>by obtain⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;exact⟨(d l e).1,m1,a0,q,a2,k3,fun w hw=>b0 w (by simp only[aw] at hw ⊢;tauto),e3⟩⟩};{exact e4 b g.1 (fun l e=>(g.2 l e).1) (inr rfl)};{exact e4 a f.1 (fun l e=>(f.2 l e).1) (inl rfl)};{have r1:=l4 c.length ((pz+(a.c&&&b.c)) - nw.c) a.c v.1 f.1 (fun l e=>by have h1:=(d l e).2.1;have h2:=(f.2 l e).1;omega);have o0:=l4 c.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c r1.1 g.1 (fun l e=>by rw[r1.2 l e];have h1:=(d l e).2.1;have h2:=(f.2 l e).1;have h3:=(g.2 l e).1;omega);refine⟨o0.1,fun l e=>?_⟩;obtain⟨m1,a0,q,a2,k3,b0,e3⟩:=o l e;have x4:=(d l e).1;have y1:=(d l e).2.1;have u3:=(f.2 l e).1;have u1:=(g.2 l e).1;rw[o0.2 l e,r1.2 l e];refine⟨by omega,m1,a0,q,a2,k3,b0,?_⟩;have r0:g5 (nw::a::b::r) l=c5 a.c l+c5 b.c l+g5 (nw::r) l:=by{simp only[g5,bq,cr];omega};dsimp only at e3 ⊢;rw[r0];omega}
lemma Nw {M:ℕ}{o:ℕ->P ℕ}{d2:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}(z:∀ p ∈ c,p.1&&&M=p.1){k pz:ℕ}{ws r:W F}{a nw:F}(d3:d4 M d2 c a)(c2:nw.tt=M^^^a.tt)(e3:nw.c=a.c)(c1:nw.tt ∈ e8 M a.tt)(y:ws.Perm (a::r))(q:m6 o c (k+1) 1 pz ws)(m:∀ l < c.length,32<=c5 pz l)(s:Y):let a1:=pz - a.c;let pz':=if s then a1 - a.c else a1;let l3:=if s then nw::a::r else nw::r;m6 o c k 0 pz' l3/\(a1 < 64^c.length/\∀ l < c.length,c5 a1 l<=62/\c5 a1 l=c5 pz l - c5 a.c l):=by have e:=s4 d3;have d:=l4 c.length pz a.c q.1 e.1 (fun l g=>by have h1:=m l g;have h2:=(e.2 l g).1;omega);have h:∀ l (g:l < c.length),let n:=(c.getD l (0,0)).1;let h4:=(c.getD l (0,0)).2;∃ e4 a0:ℕ,∃ j:P ℕ,a0+0<=1/\k4 (d9 n) (e8 n) e4 a0 (o n) j/\(∀ w ∈ (nw::a::r),g9 n j (w.tt&&&n))/\c5 (pz - a.c) l+h4+g5 (nw::r) l=32+e4+k:=by{intro l g;have c3:c.getD l (0,0) ∈ c:=by{rw[cn,co g];exact bu g};obtain⟨_,u,un,av,hun,v,i,heq⟩:=q.2 l g;have b2:a ∈ ws:=y.mem_iff.mpr (by simp);have e1:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp[hx]);have k0:g5 ws l=c5 a.c l+g5 r l:=by{rw[Gg y l];simp only[g5,bq,cr]};have h3:g5 (nw::r) l=c5 a.c l+g5 r l:=by{simp only[g5,bq,cr,e3]};have m0:=(e.2 l g).1;have l2:=m l g;rw[d.2 l g];have f:∀ {j:P ℕ},g9 (c.getD l (0,0)).1 j (nw.tt&&&(c.getD l (0,0)).1)->(∀ w ∈ ws,g9 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1))->∀ w ∈ (nw::a::r),g9 (c.getD l (0,0)).1 j (w.tt&&&(c.getD l (0,0)).1):=fun l0 d1 w hw=>by{simp only[aw] at hw;rcases hw with rfl| rfl| k3;exact l0;exact d1 _ b2;exact d1 w (e1 w k3)};by_cases m1:c5 a.c l=0;{rcases Fi (z _ c3) av (i a b2) c1 with t| ⟨o0,l1,k2⟩;{exact⟨u+1,un,av,by omega,Fc v,f t i,by omega⟩};{exact⟨u+1,un+1,insert (nw.tt&&&(c.getD l (0,0)).1) av,by omega,Fg v l1 k2,f (inr (inr (bz _ _))) (fun w hw=>Z1 (i w hw)),by omega⟩}};{have t:g9 (c.getD l (0,0)).1 av (nw.tt&&&(c.getD l (0,0)).1):=by{rw[c2,H4 (z _ c3)];rcases (y3 _ _).mp ((e.2 l g).2 (by omega)) with h0| h1;{exact inr (inl (by rw[h0,Nat.xor_zero]))};{exact inl (by rw[h1,Nat.xor_self])}};exact⟨u,un,av,by omega,v,f t i,by omega⟩}};refine⟨?_,d.1,fun l g=>⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,d.2 l g⟩⟩;cases s<;>simp only[↓reduceIte,ac];{exact⟨d.1,fun l g=>by obtain⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;exact⟨by rw[d.2 l g];have:=(q.2 l g).1;omega,e4,a0,j,a2,e2,fun w hw=>b1 w (by simp only[aw] at hw ⊢;tauto),b0⟩⟩};{have k1:=l4 c.length (pz - a.c) a.c d.1 e.1 (fun l g=>by rw[d.2 l g];have h1:=m l g;have h2:=(e.2 l g).1;omega);refine⟨k1.1,fun l g=>?_⟩;obtain⟨e4,a0,j,a2,e2,b1,b0⟩:=h l g;have h62:=(q.2 l g).1;have l2:=m l g;have hca:=(e.2 l g).1;rw[k1.2 l g,d.2 l g];refine⟨by omega,e4,a0,j,a2,e2,b1,?_⟩;have hsc:g5 (nw::a::r) l=c5 a.c l+g5 (nw::r) l:=by{simp only[g5,bq,cr];omega};rw[d.2 l g] at b0;omega}
lemma Oa {M:ℕ}{d j:W (ℕ×ℕ)}{i:W F}{a b:F}(e:Y)(l:∀ w ∈ i,d4 M d j w)(s:a ∈ i)(q:b ∈ i)(h:lor (D i) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=2^d.length - 1):D i=2^d.length - 1:=by
 apply ao;intro r;have ha':=l a s;have hb':=l b q;have f:=congrArg (fun x=>x.testBit r) h;rw[g3,g7,q1,an,al,aq] at f;rw[<- f];cases c:(D i).testBit r
 . simp only[ak]
   have p:a.s0.testBit r=false:=by
    by_contra h1;have m:a.s0.testBit r=true:=by cases t:a.s0.testBit r<;>simp_all
    have g:(D i).testBit r=true:=by
     rw[i9,j6,bp];exact⟨a,s,m⟩
    rw[g] at c;cases c
   have o:b.s0.testBit r=false:=by
    by_contra h1;have m:b.s0.testBit r=true:=by cases t:b.s0.testBit r<;>simp_all
    have g:(D i).testBit r=true:=by
     rw[i9,j6,bp];exact⟨b,q,m⟩
    rw[g] at c;cases c
   rw[ha'.hs0,ha'.hs1,al,aq] at p;rw[hb'.hs0,hb'.hs1,al,aq] at o;cases e<;>simp only[ac,↓reduceIte,g7,g3,al,an] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma Pw {M:ℕ}{c d:W (ℕ×ℕ)}{a b:F}(i:d4 M c d a)(h:d4 M c d b)(e:Y)(r:ℕ):(let f:=if e then lor a.lo b.lo else land a.lo b.lo;let g:=if e then lor a.hi b.hi else land a.hi b.hi;land f (xor f g)).testBit r=true->a.s0.testBit r=true\/b.s0.testBit r=true:=by cases e<;>simp only[ac,↓reduceIte,i.hs0,i.hs1,h.hs0,h.hs1,g7,g3,q1,al,an,aq]<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma Px {M:ℕ}{c d:W (ℕ×ℕ)}{a b:F}(i:d4 M c d a)(h:d4 M c d b)(e:Y)(r:ℕ):(let f:=if e then lor a.lo b.lo else land a.lo b.lo;let g:=if e then lor a.hi b.hi else land a.hi b.hi;xor f g).testBit r=true->a.s1.testBit r=true\/b.s1.testBit r=true:=by cases e<;>simp only[ac,↓reduceIte,i.hs1,h.hs1,g7,g3,q1,al,an,aq]<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma Q6 {g d e c:W F}{a b w:F}(f:g=d.reverse++a::(e.reverse++b::c))(h:w ∈ T d e c):w ∈ g:=by rw[f];unfold T at h;simp only[bg,List.mem_reverse] at h ⊢;rcases h with h| h| h<;>simp[h]
lemma Ez {M:ℕ}{c e:W (ℕ×ℕ)}{a1:ℕ}{q h i g:W F}{a b k:F}{a0:Y}(j:∀ w ∈ q,d4 M c e w)(f:q=h.reverse++a::(i.reverse++b::g))(z:k=a\/k=b)(o:C false (d7 a1 a0 a b::k::T h i g)=2^c.length - 1):D q=2^c.length - 1:=by rw[i9];have ha:d4 M c e a:=j a (f ▸ by simp);have hb:d4 M c e b:=j b (f ▸ by simp);apply ao;intro r;rw[ap,j6];by_cases p:r < c.length;{simp only[p,decide_true,bp];have m:(C false (d7 a1 a0 a b::k::T h i g)).testBit r=true:=by{rw[o,ap];simp[p]};rw[j6,bp] at m;rcases m with ⟨w,l,d⟩;simp only[aw] at l;rcases l with rfl| rfl| s;{rcases Pw ha hb a0 r d with v| t;{exact⟨a,f ▸ by simp,v⟩};{exact⟨b,f ▸ by simp,t⟩}};{rcases z with rfl| rfl;{exact⟨w,f ▸ by simp,d⟩};{exact⟨w,f ▸ by simp,d⟩}};{exact⟨w,Q6 f s,d⟩}};{simp only[p,decide_false,BF];intro w y;change ¬ w.s0.testBit r=true;rw[l6 (j w y)];simp[p]}
lemma Nn (m:W F)(r:ℕ):(A m).testBit r=true<->∃ g f e t d,m=g++f::e++t::d/\f.s1.testBit r=true/\t.s1.testBit r=true:=by induction m with| nil=>simp only[A,ch,ac,false_iff,not_exists];intro g f e t d ⟨h,_⟩;cases g<;>cases h| cons w tl q =>{simp only[A,an,al,ad,af,Z3,bp,q];constructor;{rintro (⟨s,⟨t,o,i⟩⟩| ⟨g,f,e,t,d,p,l,j⟩);{obtain⟨e,d,rfl⟩:=BC o;exact⟨[],w,e,t,d,by simp,s,i⟩};{exact⟨w::g,f,e,t,d,by simp[p],l,j⟩}};{rintro⟨g,f,e,t,d,c,l,j⟩;cases g with| nil=>simp only[ci] at c;rcases c with ⟨rfl,rfl⟩;left;exact⟨l,⟨t,by simp,j⟩⟩| cons x l1'=>simp only[cb,ck] at c;rcases c with ⟨rfl,rfl⟩;right;exact⟨l1',f,e,t,d,rfl,l,j⟩}}
lemma Ec {M:ℕ}{d s:W (ℕ×ℕ)}{o:ℕ}{ws j l c:W F}{a b g w:F}{q:Y}(o0:(ws.map F.tt).Nodup)(e2:∀ u ∈ ws,d4 M d s u)(a1:ws=j.reverse++a::(l.reverse++b::c))(e4:g=a\/g=b)(v:w ∈ T j l c)(y:h6 ((2^d.length - 1)^^^A ws) w=false):h8 (2^d.length - 1) (d7 o q a b::g::T j l c)=false:=by set p:=2^d.length - 1;have ha:d4 M d s a:=e2 a (a1 ▸ by simp);have hb:d4 M d s b:=e2 b (a1 ▸ by simp);have c3:w ∈ ws:=Q6 a1 v;have t:d4 M d s w:=e2 w c3;have i:(a::b::T j l c).map F.tt |>.Nodup:=by{have hp:List.Perm (a::b::T j l c) ws:=by{rw[a1];unfold T;have h1:List.Perm (j.reverse++a::(l.reverse++b::c)) (a::(j.reverse++(l.reverse++b::c))):=BK;have h2:List.Perm (j.reverse++(l.reverse++b::c)) (b::(j.reverse++(l.reverse++c))):=by{rw[<- ax];exact List.perm_middle.trans (by simp)};exact (h1.trans (List.Perm.cons a h2)).symm};exact (hp.map F.tt).nodup_iff.mpr o0};have k2:w.tt≠a.tt:=fun h0=>(az.mp i).1 (h0 ▸ ar.mpr ⟨w,ca _ v,rfl⟩);have k1:w.tt≠b.tt:=fun h0=>(az.mp (az.mp i).2).1 (h0 ▸ ar.mpr ⟨w,v,rfl⟩);have b0:(T j l c).map F.tt |>.Nodup:=(az.mp (az.mp i).2).2;set f:=d7 o q a b::g::T j l c;have b2:∀ r,w.s1.testBit r=true->(A ws).testBit r=false->(A f).testBit r=false:=by{intro r b1 e3;by_contra htrue;have ht:(A f).testBit r=true:=by{cases h:(A f).testBit r<;>simp_all};rw[Nn] at ht;have z:∀ u ∈ ws,u.s1.testBit r=true->u=w:=fun u hu l0=>G5 ws r e3 u hu w c3 l0 b1;have ha0:a.s1.testBit r=false:=by{cases h:a.s1.testBit r with| false=>rfl| true=>exact absurd (congrArg F.tt (z a (a1 ▸ by simp) h)).symm k2};have hb0:b.s1.testBit r=false:=by{cases h:b.s1.testBit r with| false=>rfl| true=>exact absurd (congrArg F.tt (z b (a1 ▸ by simp) h)).symm k1};have h3:(d7 o q a b).s1.testBit r=false:=by{cases h:(d7 o q a b).s1.testBit r with| false=>rfl| true =>{rcases Px ha hb q r h with r2| r1<;>simp_all}};have p1:g.s1.testBit r=false:=by{rcases e4 with rfl| rfl<;>assumption};rcases ht with ⟨l1,u1,l2,u2,l3,a0,d1,m0⟩;have d2:∃ c2,l1=d7 o q a b::g::c2:=by{cases l1 with| nil=>simp only[f,ci] at a0;rw[<- (List.cons.inj a0).1,h3] at d1;cases d1| cons x1 k0 =>{cases k0 with| nil=>simp only[f,cb,ci] at a0;rw[<- (List.cons.inj (List.cons.inj a0).2).1,p1] at d1;cases d1| cons x2 c2=>simp only[f,cb] at a0;exact⟨c2,by rw[(List.cons.inj a0).1,(List.cons.inj (List.cons.inj a0).2).1]⟩}};rcases d2 with ⟨c2,rfl⟩;simp only[f,cb,ck] at a0;have a2:T j l c=c2++u1::l2++u2::l3:=a0.2.2;have r0:u1=w:=z u1 (Q6 a1 (a2 ▸ by simp)) d1;have p2:u2=w:=z u2 (Q6 a1 (a2 ▸ by simp)) m0;subst r0;subst p2;rw[a2] at b0;simp only[ax,AL,bq,List.nodup_append,az,bg,aw] at b0;exact b0.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl};have c1:h6 (p^^^A f) w=false:=by{unfold h6 at y ⊢;simp only[BL] at y ⊢;have m:∀ e:ℕ,(∀ r,e.testBit r=true->w.s1.testBit r=true)->beq (land (p^^^A ws) e) 0=false->beq (land (p^^^A f) e) 0=false:=by{intro e o1 h4;have m1:land (p^^^A ws) e≠0:=fun hz=>by{rw[beq_eq.mpr hz] at h4;cases h4};by_contra htr;have hz':land (p^^^A f) e=0:=beq_eq.mp (by cases h:beq (land (p^^^A f) e) 0<;>simp_all);apply m1;apply ao;intro r;rw[ch,g7,al];cases hm:e.testBit r;{simp};{simp only[CA];have b1:=o1 r hm;have p0:r < d.length:=by{have hs:=l7 t r;rw[b1] at hs;by_contra hge;simp[hge] at hs};have e1:p.testBit r=true:=by{simp[p,p0]};have h0':((p^^^A f)&&&e).testBit r=false:=by{rw[<- g7,hz',ch]};rw[al,hm,CA,aq,e1] at h0';cases hd:(A ws).testBit r;{rw[b2 r b1 hd] at h0';cases h0'};{rw[aq,e1,hd];rfl}}};refine⟨m w.s0 (fun r hr=>?_) y.1,m w.a0 (fun r hr=>?_) y.2⟩;{rw[t.hs0,al,af] at hr;exact hr.2};{rw[t.ha0,t.hs0,aq,al] at hr;cases k3:w.s1.testBit r<;>simp[k3] at hr;rfl}};rw[H7];have d3:f.all (h6 (p^^^A f))=false:=by{rw[List.all_eq_false];exact⟨w,ca _ (ca _ v),by simp[c1]⟩};simp[d3]
lemma G9 {l d e c:W F}{a b w:F}(f:l=d.reverse++a::(e.reverse++b::c))(j:w ∈ l)(i:w.tt≠a.tt)(g:w.tt≠b.tt):w ∈ T d e c:=by rw[f] at j;unfold T;simp only[bg,aw] at j ⊢;rcases j with h| rfl| h| rfl| h;{exact inl h};{exact absurd rfl i};{exact inr (inl h)};{exact absurd rfl g};{exact inr (inr h)}
lemma El {g:W F}(c:(g.map F.tt).Nodup){x y:F}(h:x ∈ g)(j:y ∈ g)(e:x.tt=y.tt):x=y:=by induction g with| nil=>cases h| cons z zs i =>{simp only[bq,az,ar] at c;rcases aw.mp h with rfl| f<;>rcases aw.mp j with rfl| d;{rfl};{exact absurd ⟨y,d,e.symm⟩ c.1};{exact absurd ⟨x,f,e⟩ c.1};{exact i c.2 f d}}
lemma Ot {r p s m:W F}{a b i h:F}(f:(r.map F.tt).Nodup)(g:r=p.reverse++a::(s.reverse++b::m))(P:F->Y)(l:r.filter P=[i,h])(t:¬ (a.tt=i.tt/\b.tt=h.tt)):∃ w ∈ T p s m,P w=true:=by have d:i ∈ r.filter P:=by{rw[l];simp};have c:h ∈ r.filter P:=by{rw[l];simp};by_cases h1:i.tt≠a.tt/\i.tt≠b.tt;{exact⟨i,G9 g (bs.mp d).1 h1.1 h1.2,(bs.mp d).2⟩};by_cases h2:h.tt≠a.tt/\h.tt≠b.tt;{exact⟨h,G9 g (bs.mp c).1 h2.1 h2.2,(bs.mp c).2⟩};exfalso;have e:((r.filter P).map F.tt).Nodup:=f.sublist (rh.map F.tt);rw[l] at e;have o:i.tt≠h.tt:=by{simp only[bq,List.map_nil,az,BU] at e;exact e.1};have b2:i.tt=a.tt\/i.tt=b.tt:=by{by_cases y:i.tt=a.tt;exact inl y;right;by_contra hb;exact h1 ⟨y,hb⟩};have b1:h.tt=a.tt\/h.tt=b.tt:=by{by_cases y:h.tt=a.tt;exact inl y;right;by_contra hb;exact h2 ⟨y,hb⟩};rcases b2 with a1| q<;>rcases b1 with a0| z;{exact o (a1.trans a0.symm)};{exact t ⟨a1.symm,z.symm⟩};{rw[g] at l f;have j:a.tt≠b.tt:=by{rw[AL,bq,AL,bq] at f;exact fun he=>(az.mp (List.nodup_append.mp f).2.1).1 (by simp[he])};have b0:P a=true:=by{rw[<- El f (g ▸ (bs.mp c).1) (by simp) a0];exact (bs.mp c).2};have a2:P b=true:=by{rw[<- El f (g ▸ (bs.mp d).1) (by simp) q];exact (bs.mp d).2};simp only[List.filter_append,AR,b0,a2,↓reduceIte] at l;cases hp:p.reverse.filter P with| nil=>rw[hp,ci] at l;exact j ((List.cons.inj l).1 ▸ q)| cons x xs=>rw[hp,cb] at l;have v:=congrArg List.length l;simp at v;omega};{exact o (q.trans z.symm)}
lemma Os {m p q l:W F}{a b j i g:F}{us:W F}(s:(m.map F.tt).Nodup)(o:m=p.reverse++a::(q.reverse++b::l))(P:F->Y)(r:m.filter P=j::i::g::us):∃ w ∈ T p q l,P w=true:=by have c:((m.filter P).map F.tt).Nodup:=s.sublist (rh.map F.tt);rw[r] at c;simp only[bq,az,aw,not_or] at c;have f:j ∈ m.filter P:=by{rw[r];simp};have e:i ∈ m.filter P:=by{rw[r];simp};have d:g ∈ m.filter P:=by{rw[r];simp};by_cases c1:j.tt≠a.tt/\j.tt≠b.tt;{exact⟨j,G9 o (bs.mp f).1 c1.1 c1.2,(bs.mp f).2⟩};by_cases c2:i.tt≠a.tt/\i.tt≠b.tt;{exact⟨i,G9 o (bs.mp e).1 c2.1 c2.2,(bs.mp e).2⟩};by_cases z:g.tt≠a.tt/\g.tt≠b.tt;{exact⟨g,G9 o (bs.mp d).1 z.1 z.2,(bs.mp d).2⟩};exfalso;have e1:j.tt=a.tt\/j.tt=b.tt:=by{by_cases h:j.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩};have e2:i.tt=a.tt\/i.tt=b.tt:=by{by_cases h:i.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩};have e3:g.tt=a.tt\/g.tt=b.tt:=by{by_cases h:g.tt=a.tt;exact inl h;right;by_contra h';exact z ⟨h,h'⟩};rcases e1 with y| y<;>rcases e2 with v| v<;>rcases e3 with t| t<;>first| exact c.1.1 (y.trans v.symm)| exact c.1.2.1 (y.trans t.symm)| exact c.2.1.1 (v.trans t.symm)
lemma Gx {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{w:F}(e:d4 M c d w)(r:ℕ)(hr:c.length<=r):w.s1.testBit r=false:=by rw[e.hs1,e.hlo,e.hhi,aq,q5,q4];have f:¬ r < c.length:=by{omega};simp[f]
lemma X9 {M g:ℕ}{d a2:W (ℕ×ℕ)}(l e f ls pz m:ℕ)(c:Y)(nD nK:ℕ->ℕ->ℕ->V->Y)(i:W F)(a4:∀ w ∈ i,d4 M d a2 w)(c0:i.length<=f)(c2:c=ble (succ i.length) f)(b4:∀ v q r,r.length=i.length->nD v q (D r) (O r)=d6 M g l (2^d.length - 1) e (m+2) false v q r)(b3:c=true->∀ v q r,r.length=succ i.length->nK v q (D r) (O r)=d6 M g l (2^d.length - 1) e (m+2) false v q r)(h:(o5 M (2^d.length - 1) e f i.length ls pz i i [] 0).any (fun s=>d6 M g l (2^d.length - 1) e (m+2) false s.ls s.pz s.ws)=true):r3 M (2^d.length - 1) e (D i) ls pz c nD nK (O i)=true:=by set t:=2^d.length - 1;obtain⟨z,a,o,hs,p⟩:=(Em _ _ _ _ _ _ _ _ _ i []).mp h;simp only[AE] at p;unfold E6 at p;dsimp only at p;cases y:A4 ls a.tt (xor M a.tt);(case false=>rw[y] at p;simp at p);cases a0:beq (land (sub pz a.c) e) e;(case false=>rw[y,a0] at p;simp at p);cases a3:q9 M (xor M a.tt) i;(case false=>rw[y,a0,a3] at p;simp at p);simp only[y,a0,a3,ag,ac,↓reduceIte,any_append,Gq,List.any_cons,any_nil,BZ,ble_eq.mpr c0,ai,<- c2,i9,ad] at p;have b1:beq (lor (D i) a.s1) t=true:=by{have qa:=a4 a (hs ▸ by simp);have hi:∀ x:ℕ,lor (lor (C false z) (C false o)) a.a0=x->(x=t\/lor x a.s0=t)->lor (D i) a.s1=t:=by{intro x hx d1;rw[i9];apply ao;intro r;rw[g3,ap];by_cases hr:r < d.length;{simp only[hr,decide_true];have b2:(x|||a.s0).testBit r=true:=d1.elim (fun h=>by rw[h,an,ap];simp[hr]) (fun h=>by rw[<- g3,h,ap];simp[hr]);rw[<- hx] at b2;have c3:C false i|||a.s1=((C false z|||C false o)|||a.a0)|||a.s0:=by{rw[hs,v6,M0,p5,<- Qd qa];apply ao;intro j;simp only[an,d8];cases (C false z).testBit j<;>cases (C false o).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl};rw[c3];exact b2};{simp only[hr,decide_false];rw[an,j6,l7 qa];have h0:i.any (fun w=>(d8 false w).testBit r)=false:=List.any_eq_false.mpr fun w hw=>by{change ¬ w.s0.testBit r=true;rw[l6 (a4 w hw)];simp[hr]};simp[h0,hr]}};exact beq_eq.mpr (p.elim (fun hd=>hi _ rfl (inl (beq_eq.mp (ae.mp hd).1))) (fun hk=>hi _ rfl (inr (beq_eq.mp (ae.mp (ae.mp hk).1).2))))};unfold r3;apply (Fu _ _ _ _ _ _ _ _ _ i []).mpr;refine⟨z,a,o,hs,b1,?_⟩;simp only[AE];rw[Ga M t e ls pz c nD nK hs];simp only[y,a0,a3,ai,ad,af];rcases p with hd| hk;{left;obtain⟨hb,hn⟩:=ae.mp hd;refine⟨by simpa[i9] using hb,?_⟩;rw[b4 _ _ _ (by rw[hs];simp;omega)];exact hn};{right;simp only[af] at hk;obtain⟨⟨⟨a1,b0⟩,c1⟩,hn⟩:=hk;refine⟨⟨⟨a1,b0⟩,by simpa[i9] using c1⟩,?_⟩;rw[b3 a1 _ _ _ (by rw[hs];simp;omega)];exact hn}
lemma Nj {M:ℕ}{c y:W (ℕ×ℕ)}{q m ls pz:ℕ}{f:Y}{nD nK:ℕ->ℕ->ℕ->V->Y}{d:W F}{u1 u2:F}(a2:∀ w ∈ d,d4 M c y w)(h1:u1 ∈ d)(h2:u2 ∈ d)(b0:u1≠u2)(a4:h6 ((2^c.length - 1)^^^A d) u1=false)(a3:h6 ((2^c.length - 1)^^^A d) u2=false):r3 q (2^c.length - 1) m (D d) ls pz f nD nK (O d)=false:=by set e:=2^c.length - 1;have ho:∀ u ∈ d,h6 (e^^^A d) u=false->∃ r,e.testBit r=true/\(D d).testBit r=false/\∀ a ∈ d,a≠u->a.s1.testBit r=false:=by{intro u hu hv;unfold h6 at hv;simp only[BL] at hv;have h4:∃ r,(land (e^^^A d) u.a0).testBit r=true:=by{by_contra k;push Not at k;have hz:land (e^^^A d) u.a0=0:=ao fun r=>by{rw[ch];cases h:(land (e^^^A d) u.a0).testBit r with| false=>rfl| true=>exact absurd h (k r)};rw[beq_eq.mpr hz] at hv;exact Bool.noConfusion hv.2};rcases h4 with ⟨r,hr⟩;rw[g7,al,af,aq] at hr;have j:=a2 u hu;have g:u.s1.testBit r=true/\u.s0.testBit r=false:=by{have h2':=hr.2;rw[j.ha0,aq] at h2';have l:u.s0.testBit r=true->u.s1.testBit r=true:=fun h0=>(af .. |>.mp (by rwa [j.hs0,al] at h0)).2;cases h1b:u.s1.testBit r<;>cases h0b:u.s0.testBit r<;>simp_all};have s:e.testBit r=true:=by{have h3:r < c.length:=by{by_contra n;rw[Gx j r (cp n)] at g;cases g.1};change (2^c.length - 1).testBit r=true;rw[ap];exact decide_eq_true h3};have z:(A d).testBit r=false:=by{have h1':=hr.1;rw[s] at h1';cases hd:(A d).testBit r<;>simp_all};have i:∀ a ∈ d,a≠u->a.s1.testBit r=false:=fun a ha c3=>by{cases c2:a.s1.testBit r with| false=>rfl| true=>exact absurd (G5 d r z a ha u hu c2 g.1) c3};refine⟨r,s,?_,i⟩;rw[i9,j6];cases h:d.any (fun w=>(d8 false w).testBit r);rfl;exfalso;obtain⟨a,ha,a1⟩:=bp.mp h;by_cases c1:a=u;{subst c1;exact absurd a1 (by simp[d8,g.2])};{have b1:=a2 a ha;rw[d8,b1.hs0,al,af] at a1;exact absurd a1.2 (by simp[i a ha c1])}};obtain⟨r1,s1,k1,e2⟩:=ho u1 h1 a4;obtain⟨r2,s2,k2,e1⟩:=ho u2 h2 a3;have hm:∀ a ∈ d,beq (lor (D d) a.s1) e=false:=fun a ha=>j9 fun a0=>by{by_cases t:a=u1;{rw[t] at a0;have h':=congrArg (·.testBit r2) a0;rw[g3,an,k2,e1 u1 h1 b0,s2] at h';cases h'};{have h':=congrArg (·.testBit r1) a0;rw[g3,an,k1,e2 a ha t,s1] at h';cases h'}};have b2:∀ p v p0,(∀ a ∈ p,a ∈ d)->H8 q e m (D d) ls pz f nD nK (O p) v p0=false:=fun p=>by{induction p with| nil=>intros;rfl| cons a tl ih=>intro v p0 o;dsimp only[H8,O];rw[hm a (o a (by simp))];exact ih (a::v) (lor p0 a.s0) (fun x hx=>o x (by simp[hx]))};exact b2 d [] 0 (fun _ hx=>hx)
lemma Pv {M d:ℕ}{b2 a4:W (ℕ×ℕ)}(g k:ℕ)(nb:Y)(c:g6)(f:(c.ws.map F.tt).Nodup)(i:∀ w ∈ c.ws,d4 M b2 a4 w)(_p:c.pz < 64^a4.length)(_s:∀ l < a4.length,32<=c5 c.pz l)(a1:c.ws.length<=k+4):(j8 d c.ws||(z6 M (2^b2.length - 1) (g8 a4.length) (k+2) (nb,c)).any (fun q=>d6 M d g (2^b2.length - 1) (g8 a4.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true->d6 M d g (2^b2.length - 1) (g8 a4.length) (k+3) nb c.ls c.pz c.ws=true:=by intro h;set m:=2^b2.length - 1;set gd:=g8 a4.length;set r5:=e9 M d g m gd k;unfold d6;dsimp only;rw[E4,w6];rw[ad] at h;cases d2:j8 d c.ws;swap;rfl;rw[d2] at h;rcases h with h0| t;cases h0;dsimp only;rw[ble_eq.mpr a1];dsimp only;unfold z6 at t;rw[w6] at t;have e0:c.ws.length=k+4->(if beq (C false c.ws) m then (l9 M m gd false (succ (succ (succ k))) c.ws.length c.ls c.pz c.ws c.ws [] 0).map (fun s=>(false,s)) else []).any (fun q=>d6 M d g m gd (k+2) q.1 q.2.ls q.2.pz q.2.ws)=true->(e9 M d g m gd (succ k)).fTight c.ls c.pz (D c.ws) (O c.ws)=true:=fun i0 hk=>by{dsimp only[e9];cases a3:beq (D c.ws) m;rw[<- i9,a3] at hk;simp at hk;dsimp only;rw[<- i9,a3] at hk;simp only[g1,AT,bj] at hk;rw[Fd];obtain⟨o,a,p,b,j,z,e,v⟩:=(B2 ..).mp hk;simp only[AE] at v;obtain⟨y,hP⟩:=(Eq e i0).mpr v;apply (v3 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;cases e;exact inl ⟨y,(Y5 false i0 z).trans hP⟩;exact inr ⟨y,(Y5 true i0 z).trans hP⟩};cases nb;{simp only[ah,aj,g1] at t ⊢;cases h4:beq c.ws.length (succ (succ (succ (succ k))));{dsimp only[e9];have p2:c.ws.length≠k+4:=fun he=>by{rw[beq_eq.mpr he] at h4;cases h4};have c0:c.ws.length<=k+3:=by{omega};have l0:beq (D c.ws) m=true/\H0 M m gd (shiftRight gd 5) (succ (succ (succ k))) c.ws.length c.ls c.pz r5.fTight r5.fMono (O c.ws)=true:=by{cases a3:beq (D c.ws) m;rw[<- i9,a3] at t;simp at t;refine⟨rfl,?_⟩;rw[<- i9,a3] at t;simp only[g1,AT,bj] at t;obtain⟨o,a,p,b,j,z,e,v⟩:=(B2 ..).mp t;simp only[AE] at v;obtain⟨y,hP⟩:=(Fa e c0).mpr v;exact (Es c0).2 f ⟨o,a,p,b,j,z,e,y,hP⟩};by_cases h1:c.ws.length=1;simp only[beq_eq.mpr h1,H2 d h1,d2,l0.1];exact l0.2;simp only[j9 h1,l0.1];exact l0.2};{exact e0 (beq_eq.mp h4) t}};{simp only[ag,ak] at t ⊢;cases h4:beq c.ws.length (succ (succ (succ (succ k))));{rw[h4] at t;simp only[ac,↓reduceIte,any_append,AT,bj,ad] at t;have p2:c.ws.length≠k+4:=fun he=>by{rw[beq_eq.mpr he] at h4;cases h4};have c0:c.ws.length<=k+3:=by{omega};cases h3:beq c.ws.length (succ (succ (succ k)));{have t3:c.ws.length≠k+3:=fun he=>by{rw[beq_eq.mpr he] at h3;cases h3};cases h2:beq (succ c.ws.length) (succ (succ (succ k)));{dsimp only[e9];have u0:succ c.ws.length≠k+3:=fun he=>by{rw[beq_eq.mpr he] at h2;cases h2};have g0:succ c.ws.length < k+3:=by{omega};have k0:N3 M m gd (shiftRight gd 5) (succ (succ (succ k))) c.ws.length (D c.ws) c.ls c.pz r5.fMono r5.fD0 r5.fD1 r5.fD2 (O c.ws)=true:=by{unfold N3;rw[f2,ad];rcases t with hB| hU;{left;rw[p3];obtain⟨o,a,p,b,j,z,e,v⟩:=(B2 ..).mp hB;simp only[AE] at v;obtain⟨y,hP⟩:=(Fl e g0).mpr v;apply (v3 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;cases e;exact inl ⟨y,(Z8 false rfl g0 z).trans hP⟩;exact inr ⟨y,(Z8 true rfl g0 z).trans hP⟩};{right;exact X9 g gd (succ (succ (succ k))) c.ls c.pz k true _ _ c.ws i c0 (ble_eq.mpr (by omega)).symm (fun _ _ r hr=>by rw[<- hr];exact B6 M d g m gd k _ _ _ (by omega)) (fun _ _ _ r hr=>by rw[<- hr];exact B6 M d g m gd k _ _ _ (by omega)) hU}};by_cases h1:c.ws.length=1;simp only[beq_eq.mpr h1,H2 d h1,d2];exact k0;simp only[j9 h1];exact k0};{dsimp only[e9];have a2:c.ws.length=k+2:=by{have:=beq_eq.mp h2;omega};have c2:(o5 M m gd (succ (succ (succ k))) c.ws.length c.ls c.pz c.ws c.ws [] 0).any (fun s=>d6 M d g m gd (k+2) false s.ls s.pz s.ws)=true->r3 M m gd (D c.ws) c.ls c.pz true (fun e2 e1 m0 l3=>r5.fMono e2 e1 (succ (succ k)) m0 l3) r5.fTight (O c.ws)=true:=fun hU=>X9 g gd (succ (succ (succ k))) c.ls c.pz k true _ _ c.ws i c0 (ble_eq.mpr (by omega)).symm (fun e2 e1 r hr=>by have hf:=B6 M d g m gd k e2 e1 r (by omega);rw[hr,a2] at hf;exact hf) (fun _ _ _ r hr=>(B3 M d g m gd k _ _ r (by omega)).1) hU;have c3:∀ (d0:Y),d0=beq (D c.ws) m->(l9 M m gd true (succ (succ (succ k))) c.ws.length c.ls c.pz c.ws c.ws [] 0).any (fun s=>d6 M d g m gd (k+2) true s.ls s.pz s.ws)=true->∃ o a p b j,c.ws=o.reverse++a::(p.reverse++b::j)/\∃ e:Y,i8 c.ls a.tt b.tt (d7 gd e a b).tt=true/\(n5 M d g m gd k c.pz e a b c.ws (T o p j)=true\/(l8 M d g m gd k c.pz d0 e a b c.ws (T o p j)=true/\(d0=true\/h8 m (d7 gd e a b::a::T o p j)=true\/h8 m (d7 gd e a b::b::T o p j)=true))):=fun d0 o1 hB=>by{obtain⟨o,a,p,b,j,z,e,v⟩:=(B2 ..).mp hB;simp only[AE] at v;rw[D5] at v;dsimp only at v;simp only[j9 (by omega:c.ws.length≠succ (succ (succ k))),beq_eq.mpr (by omega:succ c.ws.length=succ (succ (succ k))),d8,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and] at v;obtain⟨y,d1,hf,l1⟩:=v;refine⟨o,a,p,b,j,z,e,y,?_⟩;rcases l1 with ⟨_,d3,hn⟩| ⟨_,f0,s2,m1,c1,hn⟩| ⟨_,e4,s1,m1,c1,hn⟩| ⟨_,n0,b0,hn⟩;{left;unfold n5;simp only[af];exact⟨⟨⟨d3,d1⟩,hf⟩,hn⟩};{right;refine⟨by unfold l8;simp only[af,ad];exact⟨d1,inl (inl (inr ⟨⟨⟨⟨⟨s2,f0⟩,m1⟩,c1⟩,hf⟩,hn⟩))⟩,inr (inl c1)⟩};{right;refine⟨by unfold l8;simp only[af,ad];exact⟨d1,inl (inr ⟨⟨⟨⟨⟨s1,e4⟩,m1⟩,c1⟩,hf⟩,hn⟩)⟩,inr (inr c1)⟩};{right;have l2:C false (d7 gd e a b::a::b::T o p j)=lor (D c.ws) (d7 gd e a b).s0:=by{rw[X3,<- z]};have t0:a ∈ c.ws:=by{rw[z];simp};have s3:b ∈ c.ws:=by{rw[z];simp};have k1:D c.ws=m:=Oa e i t0 s3 (beq_eq.mp (by rwa [<- l2]));have p0:d0=true:=by{rw[o1,beq_eq.mpr k1]};have h0eq':lor m (d7 gd e a b).s0=C false (d7 gd e a b::a::b::T o p j):=by{rw[<- k1,<- l2]};refine⟨by unfold l8;simp only[af,ad];exact⟨d1,inr ⟨⟨⟨⟨p0,n0⟩,by rw[h0eq'];exact b0⟩,hf⟩,hn⟩⟩,inl p0⟩}};have b1:∀ {e a b o p j w},c.ws=o.reverse++a::(p.reverse++b::j)->w ∈ T o p j->h6 (m^^^A c.ws) w=false->¬ (h8 m (d7 gd e a b::a::T o p j)=true\/h8 m (d7 gd e a b::b::T o p j)=true):=fun z hw hv hd=>by{rcases hd with r0| k0;{rw[Ec f i z (inl rfl) hw hv] at r0;cases r0};{rw[Ec f i z (inr rfl) hw hv] at k0;cases k0}};unfold Aq;cases a3:beq (D c.ws) m;{dsimp only[Nat.add];rw[Jt];cases hf:c.ws.filter (fun w=>!h6 (xor m (A c.ws)) w) with| nil =>{rw[f2,ad];rcases t with hB| hU;{left;rw[p3];apply (v3 ..).2 f;obtain⟨o,a,p,b,j,z,e,y,a0⟩:=c3 false a3.symm hB;have hK:=a0.elim D6 And.left;refine⟨o,a,p,b,j,z,?_⟩;cases e;exact inl ⟨y,(B5 false false a2 z (by simp)).trans hK⟩;exact inr ⟨y,(B5 false true a2 z (by simp)).trans hK⟩};{exact inr (c2 hU)}}| cons u1 r2 =>{cases r2 with| nil =>{dsimp only;rw[f2,ad];rcases t with hB| hU;{left;rw[Go,p3];apply (v3 ..).2 f;obtain⟨o,a,p,b,j,z,e,y,a0⟩:=c3 false a3.symm hB;refine⟨o,a,p,b,j,z,?_⟩;have b4:AA (AA (n5 M d g m gd k c.pz e a b c.ws (T o p j)) (l8 M d g m gd k c.pz false e a b c.ws (T o p j)) (beq b.tt u1.tt)) (l8 M d g m gd k c.pz false e a b c.ws (T o p j)) (beq a.tt u1.tt)=true:=by{rcases a0 with hd| ⟨hk,h0| b3⟩;{cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>first| exact hd| exact D6 hd};{cases h0};{have s0:beq a.tt u1.tt=true\/beq b.tt u1.tt=true:=by{by_contra hnot;push Not at hnot;have e3:=bs.mp (hf ▸ (by simp:u1 ∈ [u1]));exact b1 z (G9 z e3.1 (fun he=>hnot.1 (beq_eq.mpr he.symm)) (fun he=>hnot.2 (beq_eq.mpr he.symm))) (by simpa using e3.2) b3};rcases s0 with t2| d3;rw[t2];exact hk;rw[d3];cases beq a.tt u1.tt<;>exact hk}};cases e;exact inl ⟨y,(Y8 false a2 z).trans b4⟩;exact inr ⟨y,(Y8 true a2 z).trans b4⟩};{exact inr (c2 hU)}}| cons u2 k3 =>{have k2:r3 M m gd (D c.ws) c.ls c.pz true (fun e2 e1 m0 l3=>r5.fMono e2 e1 (succ (succ k)) m0 l3) r5.fTight (O c.ws)=false:=by{have q0:((u1::u2::k3).map F.tt).Nodup:=hf ▸ f.sublist (rh.map F.tt);have e3:=bs.mp (hf ▸ (by simp:u1 ∈ u1::u2::k3));have p1:=bs.mp (hf ▸ (by simp:u2 ∈ u1::u2::k3));exact Nj i e3.1 p1.1 (fun he=>(az.mp q0).1 (by simp[he])) (by simpa using e3.2) (by simpa using p1.2)};have hB:=t.elim id fun hU=>by{have:=c2 hU;rw[k2] at this;cases this};obtain⟨o,a,p,b,j,z,e,y,a0⟩:=c3 false a3.symm hB;cases k3 with| nil =>{dsimp only;rw[Gp,p3];apply (v3 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;have b4:AA (AA (n5 M d g m gd k c.pz e a b c.ws (T o p j)) (AA (n5 M d g m gd k c.pz e a b c.ws (T o p j)) (l8 M d g m gd k c.pz false e a b c.ws (T o p j)) (beq b.tt u1.tt)) (beq a.tt u2.tt)) (AA (n5 M d g m gd k c.pz e a b c.ws (T o p j)) (l8 M d g m gd k c.pz false e a b c.ws (T o p j)) (beq b.tt u2.tt)) (beq a.tt u1.tt)=true:=by{rcases a0 with hd| ⟨hk,h0| b3⟩;{cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>cases beq a.tt u2.tt<;>cases beq b.tt u1.tt<;>first| exact hd| exact D6 hd};{cases h0};{have r1:a.tt=u1.tt/\b.tt=u2.tt:=by{by_contra hnot;obtain⟨w,hw,hv⟩:=Ot f z (fun w=>!h6 (m^^^A c.ws) w) hf hnot;exact b1 z hw (by simpa using hv) b3};rw[beq_eq.mpr r1.1,beq_eq.mpr r1.2];exact hk}};cases e;exact inl ⟨y,(Y9 false a2 z).trans b4⟩;exact inr ⟨y,(Y9 true a2 z).trans b4⟩}| cons u3 tl3 =>{dsimp only;rw[R7,p3];apply (v3 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;have hd:n5 M d g m gd k c.pz e a b c.ws (T o p j)=true:=by{rcases a0 with hd| ⟨_,h0| b3⟩;exact hd;cases h0;obtain⟨w,hw,hv⟩:=Os f z (fun w=>!h6 (m^^^A c.ws) w) hf;exact (b1 z hw (by simpa using hv) b3).elim};cases e;exact inl ⟨y,(L8 false a2 z).trans hd⟩;exact inr ⟨y,(L8 true a2 z).trans hd⟩}}}};{rw[f2,ad];rcases t with hB| hU;{left;rw[p3];apply (v3 ..).2 f;obtain⟨o,a,p,b,j,z,e,y,a0⟩:=c3 true a3.symm hB;have hK:=a0.elim D6 And.left;refine⟨o,a,p,b,j,z,?_⟩;cases e;exact inl ⟨y,(B5 true false a2 z (fun _=>beq_eq.mp a3)).trans hK⟩;exact inr ⟨y,(B5 true true a2 z (fun _=>beq_eq.mp a3)).trans hK⟩};{exact inr (c2 hU)}}}};{dsimp only[e9];have j0:=beq_eq.mp h3;unfold Ap;rw[f2,ad];rcases t with hB| hU;{left;obtain⟨o,a,p,b,j,z,e,v⟩:=(B2 ..).mp hB;simp only[AE] at v;rw[D5] at v;dsimp only at v;simp only[N1 (by omega:c.ws.length<=succ (succ (succ k))),ble_eq.mpr (by omega:c.ws.length<=succ (succ (succ k))),y9 (by omega:succ (succ (succ k)) < succ c.ws.length),h3,j9 (by omega:succ c.ws.length≠succ (succ (succ k))),d8,ac,↓reduceIte,ai,ag,ah,aj,ak,true_and,false_and,or_false] at v;obtain⟨y,d1,hf,l1⟩:=v;cases a3:beq (D c.ws) m;{rw[R7,p3];apply (v3 ..).2 f;refine⟨o,a,p,b,j,z,?_⟩;have hD:D8 M d g m gd k c.pz e a b c.ws (T o p j)=true:=by{rcases l1 with ⟨d3,o0,c1,hn⟩| ⟨_,b0,_⟩| ⟨_,b0,_⟩;{unfold D8;simp only[af];exact⟨⟨⟨⟨⟨d3,d1⟩,o0⟩,c1⟩,hf⟩,hn⟩};{rw[beq_eq.mpr (@Ez _ _ _ gd _ _ _ _ _ _ _ e i z (inl rfl) (beq_eq.mp b0))] at a3;cases a3};{rw[beq_eq.mpr (@Ez _ _ _ gd _ _ _ _ _ _ _ e i z (inr rfl) (beq_eq.mp b0))] at a3;cases a3}};cases e;exact inl ⟨y,(Y2 false j0 z).trans hD⟩;exact inr ⟨y,(Y2 true j0 z).trans hD⟩};{have hF:v8 M d g m gd k c.pz e a b c.ws (T o p j)=true:=by{unfold v8;simp only[af,ad];refine⟨d1,?_⟩;rcases l1 with ⟨d3,o0,c1,hn⟩| ⟨f0,b0,hn⟩| ⟨e4,b0,hn⟩;{exact inl (inl ⟨⟨⟨⟨d3,(ad ..).mp o0⟩,c1⟩,hf⟩,hn⟩)};{exact inl (inr ⟨⟨⟨by rwa [Q5,t5] at b0,f0⟩,hf⟩,hn⟩)};{exact inr ⟨⟨⟨by rwa [Q5,t5] at b0,e4⟩,hf⟩,hn⟩}};exact (Fj j0).2 f ⟨o,a,p,b,j,z,e,y,hF⟩}};{right;exact X9 g gd (succ (succ (succ k))) c.ls c.pz k false _ _ c.ws i c0 (y9 (by omega)).symm (fun _ _ r hr=>(B3 M d g m gd k _ _ r (by omega)).1) (fun h=>by cases h) hU}}};{rw[h4] at t;simp only[g1] at t;exact e0 (beq_eq.mp h4) t}}
lemma Qx {M o:ℕ}{m0:ℕ->P ℕ}{q:W (ℕ×ℕ)}{f:W (ℕ×ℕ)}(hp:∀ pq ∈ q,M.testBit pq.1=true/\o.testBit pq.1=true/\M.testBit pq.2=true/\o.testBit pq.2=false)(u2:∀ p ∈ f,p.1&&&M=p.1/\o&&&p.1≠0/\o&&&p.1≠p.1/\1<=p.2/\¬ i1 (d9 p.1) (e8 p.1) (o&&&p.1) (p.2 - 1) 1 (m0 p.1)){k ls pz:ℕ}{nb:Y}{zs:W ℕ}{t:W F}(j0:(t.map F.tt).Nodup)(f0:∀ w ∈ t,d4 M q f w)(z2:m6 m0 f (k+3) nb.toNat pz t)(zi:j4 (d9 M) (e8 M) o nb.toNat ls zs (t.map F.tt).toFinset)(xi:zs.length<=k+3)(xr:t.map F.tt≠[o]):∃ (c:g6)(nb':Y),(if !nb||beq t.length (k+4) then C false t=2^q.length - 1/\nb'=false/\c ∈ l9 M (2^q.length - 1) (g8 f.length) false (k+3) t.length ls pz t t [] 0 else (nb'=true/\c ∈ l9 M (2^q.length - 1) (g8 f.length) true (k+3) t.length ls pz t t [] 0)\/(nb'=false/\c ∈ o5 M (2^q.length - 1) (g8 f.length) (k+3) t.length ls pz t t [] 0))/\∃ k3,k3.length<=k+2/\(c.ws.map F.tt).Nodup/\(∀ w ∈ c.ws,d4 M q f w)/\m6 m0 f (k+2) nb'.toNat c.pz c.ws/\j4 (d9 M) (e8 M) o nb'.toNat c.ls k3 (c.ws.map F.tt).toFinset:=by have xg:=l5 zi;cases zs with| nil=>obtain⟨x,rfl,hx⟩:=Q2 j0 zi;exact absurd (by simp[hx]) xr| cons z k3 =>{let y:=2^q.length - 1;let gd:=g8 f.length;have x4:∀ l < f.length,32<=c5 pz l:=(x7 f.length pz z2.1).mp (G8 u2 j0 f0 z2 xg xi);have hle':k3.length<=k+2:=by{simp only[aF] at xi;omega};have t3:∀ (nu_c:ℕ)(m:P ℕ)(l3:g2 (d9 M) (e8 M) o nu_c k3 (insert z m)) (chkT chkS:Y)(cls b0:ℕ)(g:W F),(g.map F.tt).Nodup->(∀ w ∈ g,d4 M q f w)->(g.map F.tt).toFinset=insert z m->(chkT=true->g.length=k+3)->(chkS=true->g.length=k+2)->⟨cls,b0,g⟩ ∈ w5 y chkT chkS cls b0 g:=by{intro _ m l3 chkT chkS cls b0 g r1 a0 e1 hT hS;unfold w5;cases chkT;{simp only[h7];cases chkS;{simp};{simp[X4 hp r1 a0 (e1 ▸ l3) hle' (hS rfl),y]}};{simp[G7 hp r1 a0 (e1 ▸ l3) hle' (hT rfl),y]}};have a3:∀ d (nw x:F)(r:W F),C d (nw::x::r)=y->beq (lor (d8 d nw|||C d r) (d8 d x)) y=true:=by{intro d nw x r hc;rw[beq_eq,g3,<- hc,p5,p5];apply ao;intro i;simp only[an];cases (d8 d nw).testBit i<;>cases (C d r).testBit i<;>cases (d8 d x).testBit i<;>rfl};rcases zi with ⟨s',⟨⟨A,m,⟨a_tt,b_tt,xb,rfl,hz⟩,c0,u3,hs,rfl⟩,k0⟩| ⟨xp,⟨A,m,⟨a_tt,rfl,hz⟩,c0,u3,hs,rfl⟩,k0⟩⟩;({have l3:=l5 k0;have e0:z ∉ m:=fun hm=>u3 (hs ▸ bn _ hm);have t2:=m9 l3;rw[bm e0] at t2;have d0:a_tt ∈ t.map F.tt:=au.mp (hs ▸ bo _ (by simp));have xa:b_tt ∈ t.map F.tt:=au.mp (hs ▸ bo _ (by simp));obtain⟨wa,zt,rfl⟩:=ar.mp d0;obtain⟨wb,zr,rfl⟩:=ar.mp xa;have xk:wa≠wb:=fun he=>xb (congrArg F.tt he);(have go:∀ {d:Y}{nu_out:ℕ}{a b:F}{l0 l1 a1:W F},nu_out<=nb.toNat->t=l0++(a::(l1++(b::a1)))->(t.map F.tt).toFinset=({a.tt,b.tt}:P ℕ)∪m->z ∈ d9 M a.tt b.tt->(ls=0\/ls=a.tt\/ls=b.tt\/ls < z)->j4 (d9 M) (e8 M) o nu_out z k3 (insert z m)->(∀ g:W F,(g.map F.tt).Nodup->(∀ w ∈ g,d4 M q f w)->(g.map F.tt).toFinset=insert z m->C d g=y)->∃ c ∈ l9 M y gd d (k+3) t.length ls pz t t [] 0,∃ k3,k3.length<=k+2/\(c.ws.map F.tt).Nodup/\(∀ w ∈ c.ws,d4 M q f w)/\m6 m0 f (k+2) nu_out c.pz c.ws/\j4 (d9 M) (e8 M) o nu_out c.ls k3 (c.ws.map F.tt).toFinset:=by{intro d nu_out a b l0 l1 a1 zy b3 ze hz' zh s0 hcut_c;have b2:=l5 s0;let r:=l0++l1++a1;have c3:t.Perm (a::b::r):=by{rw[b3];have p1:(l0++(a::(l1++(b::a1)))).Perm (a::(l0++(l1++(b::a1)))):=BK;have p2:(l0++(l1++(b::a1))).Perm (b::r):=by{simpa[r,ax] using (BK (l₁:=l0++l1) (a:=b) (l₂:=a1))};exact p1.trans (p2.cons a)};have s1:((a::b::r).map F.tt).Nodup:=(c3.map F.tt).nodup_iff.mp j0;have u1:a.tt ∉ r.map F.tt:=fun hm=>(az.mp s1).1 (ca _ hm);have t0:b.tt ∉ r.map F.tt:=(az.mp (az.mp s1).2).1;have r0:(r.map F.tt).Nodup:=(az.mp (az.mp s1).2).2;have hab':a.tt≠b.tt:=fun he=>(az.mp s1).1 (by simp[he]);have zu:t.length=r.length+2:=by{simpa using c3.length_eq};have d2:=f0 a (c3.mem_iff.mpr (by simp));have p0:=f0 b (c3.mem_iff.mpr (by simp));have o1:∀ w ∈ r,d4 M q f w:=fun w hw=>f0 w (c3.mem_iff.mpr (by simp[hw]));have b1:=ba.mp hz';have qa:q9 M z t=true:=Gf b1.2.1 b1.2.2 (fun hm=>u3 (au.mpr hm));have zw:i8 ls a.tt b.tt z=true:=Sl ls a.tt b.tt z zh;obtain⟨e,o0⟩:∃ e:Y,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by{simp only[aN,bb] at b1;exact b1.1.elim (fun h=>⟨false,h⟩) (fun h=>⟨true,h⟩)};let nw:F:=d7 gd e a b;have v2:nw.tt=z:=by{cases e<;>simp[nw,o0]};(have e3:d4 M q f nw:=by{have xn:shiftRight gd 5=n8 f.length:=Ow f.length;cases e<;>(simp only[nw,d7,ac,↓reduceIte,xn] at o0 ⊢;subst o0;first| exact jU d2 p0| exact yI d2 p0)});have y2:∀ v,v ∈ r.map F.tt<->v ∈ m/\v≠a.tt/\v≠b.tt:=fun v=>by{have s3:(t.map F.tt).toFinset=insert a.tt (insert b.tt (r.map F.tt).toFinset):=by{ext x;simp[(c3.map F.tt).mem_iff]};have he:v ∈ insert a.tt (insert b.tt (r.map F.tt).toFinset)<->v ∈ ({a.tt,b.tt}:P ℕ)∪m:=by{rw[<- s3,<- ze]};simp only[aN,AX,bb,au] at he;constructor;{intro hv;have h1:v≠a.tt:=fun h=>u1 (h ▸ hv);have h2:v≠b.tt:=fun h=>t0 (h ▸ hv);rcases he.mp (inr (inr hv)) with (h| h)| hr;exact absurd h h1;exact absurd h h2;exact⟨hr,h1,h2⟩};{rintro⟨hv,h1,h2⟩;rcases he.mpr (inr hv) with h| h| hr;exact absurd h h1;exact absurd h h2;exact hr}};let s:Y:=decide (a.tt ∈ m);let k1:Y:=decide (b.tt ∈ m);let d1:=(pz+(a.c&&&b.c)) - nw.c;let g:W F:=match s,k1 with| false,false=>nw::r| true,false=>nw::a::r| false,true=>nw::b::r| true,true=>nw::a::b::r;let b0:ℕ:=match s,k1 with| false,false=>d1| true,false=>d1 - a.c| false,true=>d1 - b.c| true,true=>(d1 - a.c) - b.c;have m1:z ∉ r.map F.tt:=fun hm=>e0 (y2 z |>.mp hm).1;have a4:z≠a.tt:=fun he=>u3 (ze ▸ by simp[he]);have zc:z≠b.tt:=fun he=>u3 (ze ▸ by simp[he]);have r1:(g.map F.tt).Nodup:=by{cases c2:s<;>cases l2:k1<;>simp only[g,c2,l2,bq,az,v2,aw,not_or];{exact⟨m1,r0⟩};{exact⟨⟨zc,m1⟩,t0,r0⟩};{exact⟨⟨a4,m1⟩,u1,r0⟩};{exact⟨⟨a4,zc,m1⟩,⟨hab',u1⟩,t0,r0⟩}};have a0:∀ w ∈ g,d4 M q f w:=by{intro w hw;cases c2:s<;>cases l2:k1<;>simp only[g,c2,l2,aw] at hw;{rcases hw with rfl| hw;exact e3;exact o1 w hw};{rcases hw with rfl| rfl| hw;exact e3;exact p0;exact o1 w hw};{rcases hw with rfl| rfl| hw;exact e3;exact d2;exact o1 w hw};{rcases hw with rfl| rfl| rfl| hw;exact e3;exact d2;exact p0;exact o1 w hw}};(have e1:(g.map F.tt).toFinset=insert z m:=by{ext v;cases c2:s<;>cases l2:k1<;>(have u0:=c2;have hb':=l2;simp only[s,k1,decide_eq_true_eq,decide_eq_false_iff_not] at u0 hb';simp only[g,c2,l2,bq,BT,aN,au,y2,v2];constructor;{rintro (rfl| h);{exact inl rfl};{(try (rcases h with rfl| h;exact inr u0));(try (rcases h with rfl| h;exact inr hb'));exact inr h.1}};{(rintro (rfl| hv);exact inl rfl;by_cases h1:v=a.tt;all_goals try (subst h1;first| exact absurd hv u0| exact inr (inl rfl)));by_cases h2:v=b.tt;all_goals first| (subst h2;first| exact absurd hv hb'| exact inr (inl rfl)| exact inr (inr (inl rfl)))| exact inr ⟨hv,h1,h2⟩| exact inr (inr ⟨hv,h1,h2⟩)| exact inr (inr (inr ⟨hv,h1,h2⟩))})});have n0:=Nr (nw:=nw) e d2 p0 (v2.trans o0) (by cases e<;>rfl) (v2.symm ▸ hz') c3 (Ou z2 zy) x4 s k1;have a2:m6 m0 f (k+2) nu_out b0 g:=n0.1;have e2:=n0.2.1;have d3:g.length<=k+3:=by{rw[<- bt F.tt,<- br r1,e1,bm e0];omega};have c1:b0&&&gd=gd:=G8 u2 r1 a0 a2 (e1 ▸ b2) hle';have x2:d1&&&gd=gd:=by{rw[x7 f.length d1 e2];intro l hl;have y0:=(x7 f.length b0 a2.1).mp c1 l hl;have e4:=s4 d2;have w0:=s4 p0;have xc:∀ j < f.length,31<=c5 d1 j:=fun j hj=>by{have hq:c5 d1 j+c5 nw.c j=c5 pz j+c5 (a.c&&&b.c) j:=(n0.2.2 j hj).2;have h3:=x4 j hj;have hnw1:=((s4 e3).2 j hj).1;omega};have hsub_le:c5 b0 l<=c5 d1 l:=by{cases c2:s<;>cases l2:k1<;>simp only[b0,c2,l2];{exact le_refl _};{rw[(l4 f.length d1 b.c e2 w0.1 (fun j hj=>by have h1:=xc j hj;have h2:=(w0.2 j hj).1;omega)).2 l hl];omega};{rw[(l4 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xc j hj;have h2:=(e4.2 j hj).1;omega)).2 l hl];omega};{have zf:=l4 f.length d1 a.c e2 e4.1 (fun j hj=>by have h1:=xc j hj;have h2:=(e4.2 j hj).1;omega);have xo:=l4 f.length (d1 - a.c) b.c zf.1 w0.1 (fun j hj=>by rw[zf.2 j hj];have h1:=xc j hj;have h2:=(e4.2 j hj).1;have h3:=(w0.2 j hj).1;omega);rw[xo.2 l hl,zf.2 l hl];omega}};omega};have x0:C d g=y:=hcut_c g r1 a0 e1;have k2:lor (lor (lor 0 (C d l0)) (C d l1)) (C d a1)=C d r:=by{simp[r,v6,bc]};have xf:⟨z,b0,g⟩ ∈ m7 M y gd d (k+3) t.length ls pz t a b (d8 d a) (d8 d b) (lor (lor 0 (C d l0)) (C d l1)) r a1 e:=by{unfold m7;have hpor':i8 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by{cases e<;>simp only[↓reduceIte,ac] at o0 ⊢<;>simpa[g7,g3,<- o0] using zw};have hfr':(if e then E5 M z t else E1 z t)=true:=by{cases e<;>simp only[↓reduceIte,ac];exact Nv qa;exact Od qa};have zg:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc)) else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=d1:=by{have h1:=Qt (fun p hp h0=>(u2 p hp).2.1 (by rw[h0,BR])) d2 p0 z2.1 x4 (fun l hl=>(z2.2 l hl).1) e;cases e<;>simpa[d1,nw,d7] using h1};have r5:beq (land d1 gd) gd=true:=beq_eq.mpr x2;simp only[hpor',zg,r5,ag,ac,↓reduceIte];have zx:(⟨if e then lor a.tt b.tt else land a.tt b.tt,if e then lor a.lo b.lo else land a.lo b.lo,if e then lor a.hi b.hi else land a.hi b.hi,land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),if e then land a.a b.a else lor a.a b.a,if e then lor a.b b.b else land a.b b.b,lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:F)=nw:=by{cases e<;>rfl};have za:land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by{cases e<;>rfl};have zb:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by{cases e<;>rfl};have u:lor (lor (lor (lor 0 (C d l0)) (C d l1)) (C d a1)) (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi) else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=d8 d nw|||C d r:=by{rw[k2,g3,bd];cases e<;>cases d<;>rfl};rw[zx,show (if e then lor a.tt b.tt else land a.tt b.tt)=z from by cases e<;>simp[o0],u,k2,zb,za];simp only[hfr',ag,h7,bg];have w2:∀ (x:F),g=nw::x::r->b0=d1 - x.c->⟨z,b0,g⟩ ∈ (if ble t.length (k+3)&&beq (land (sub d1 x.c) gd) gd&&(d&&beq t.length (k+3)||beq (lor (d8 d nw|||C d r) (d8 d x)) y)&&(!(d&&beq (succ t.length) (k+3))||s9 y (C d r) nw.s0 nw.a0 x.s0 x.a0) then w5 y (d&&beq t.length (k+3)) (d&&beq (succ t.length) (k+3)) z (sub d1 x.c) (nw::x::r) else []):=by{intro x v1 z0;rw[v1] at r1 a0 e1 d3 x0;rw[z0] at c1;have r2:ble t.length (k+3)=true:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub d1 x.c) gd) gd=true:=beq_eq.mpr c1;have s2:=a3 d nw x r x0;have xl:(!(d&&beq (succ t.length) (k+3))||s9 y (C d r) nw.s0 nw.a0 x.s0 x.a0)=true:=by{cases xj:d&&beq (succ t.length) (k+3);{simp};{simp only[ag,ak];obtain⟨rfl,h1⟩:=ae.mp xj;have:=beq_eq.mp h1;exact Pn hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)}};rw[v1,z0];simp only[r2,y1,s2,xl,Bool.or_true,CB,g1];exact t3 nu_out m b2 _ _ z (d1 - x.c) (nw::x::r) r1 a0 e1 (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega) (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega)};cases c2:s<;>cases l2:k1;{have v1:g=nw::r:=by{simp[g,c2,l2]};have z0:b0=d1:=by{simp[b0,c2,l2]};rw[v1] at r1 a0 e1 d3 x0;rw[v1,z0];left;left;left;have r2:ble (sub t.length 1) (k+3)=true:=ble_eq.mpr (by change t.length - 1<=k+3;simp at d3;omega);have s2:beq (d8 d nw|||C d r) y=true:=by{simpa[beq_eq,p5] using x0};have xm:(!(d&&beq t.length (k+3))||(beq (lor (C d r) nw.s0) y||beq (lor (C d r) nw.a0) y))=true:=by{cases xj:d&&beq t.length (k+3);{simp};{simp only[ag,ak];obtain⟨rfl,h0⟩:=ae.mp xj;have:=beq_eq.mp h0;exact Pm hp r1 a0 (e1 ▸ b2) hle' (by simp;omega)}};simp only[r2,s2,xm,CB,g1];exact t3 nu_out m b2 false (d&&beq t.length (k+3)) z d1 (nw::r) r1 a0 e1 (by simp) (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega)};{exact inl (inr (w2 b (by simp[g,c2,l2]) (by simp[b0,c2,l2])))};{exact inl (inl (inr (w2 a (by simp[g,c2,l2]) (by simp[b0,c2,l2]))))};{have v1:g=nw::a::b::r:=by{simp[g,c2,l2]};have z0:b0=(d1 - a.c) - b.c:=by{simp[b0,c2,l2]};rw[v1] at r1 a0 e1 d3;rw[z0] at c1;rw[v1,z0];right;have r2:ble (succ t.length) (k+3)=true:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub (sub d1 a.c) b.c) gd) gd=true:=beq_eq.mpr c1;simp only[r2,y1,CB,g1];exact t3 nu_out m b2 _ _ z ((d1 - a.c) - b.c) (nw::a::b::r) r1 a0 e1 (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega) (fun h=>by have:=beq_eq.mp (ae.mp h).2;simp;omega)}};have n:⟨z,b0,g⟩ ∈ l9 M y gd d (k+3) t.length ls pz t t [] 0:=by{have zd:⟨z,b0,g⟩ ∈ l9 M y gd d (k+3) t.length ls pz t (l0++(a::(l1++(b::a1)))) [] 0:=by{apply Of l0 [] 0 l1 a1 ⟨z,b0,g⟩;rw[show T (l0.reverse++[]) l1.reverse a1=r from by simp[T,r]];cases e;exact inl xf;exact inr xf};rwa [<- b3] at zd};exact⟨⟨z,b0,g⟩,n,k3,hle',r1,a0,a2,e1 ▸ s0⟩});have g0:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by{rcases c0 with h0| hm| xh;exact inl h0;{simp only[aN,bb] at hm;exact hm.elim (inr ∘ inl) (inr ∘ inr ∘ inl)};{exact inr (inr (inr xh))}};have go2:∀ {d:Y}{nu_out:ℕ},nu_out<=nb.toNat->j4 (d9 M) (e8 M) o nu_out z k3 (insert z m)->(∀ g:W F,(g.map F.tt).Nodup->(∀ w ∈ g,d4 M q f w)->(g.map F.tt).toFinset=insert z m->C d g=y)->∃ c ∈ l9 M y gd d (k+3) t.length ls pz t t [] 0,∃ k3,k3.length<=k+2/\(c.ws.map F.tt).Nodup/\(∀ w ∈ c.ws,d4 M q f w)/\m6 m0 f (k+2) nu_out c.pz c.ws/\j4 (d9 M) (e8 M) o nu_out c.ls k3 (c.ws.map F.tt).toFinset:=fun zn xd xe=>by{obtain⟨l0,l1,a1,b3| b3⟩:=Rx zt zr xk;{exact go zn b3 hs hz g0 xd xe};{exact go zn b3 (by rw[hs,Finset.pair_comm]) (Rs M wa.tt wb.tt ▸ hz) (by tauto) xd xe}};by_cases x3:(!nb||beq t.length (k+4))=true;{have zo:C false t=y:=by{rcases Bool.or_eq_true_iff.mp x3 with zl| b4;{cases nb;exact X7 hp f0 xg;simp at zl};{exact G7 hp j0 f0 xg xi (beq_eq.mp b4)}};have h4:j4 (d9 M) (e8 M) o 0 z k3 (insert z m):=by{rcases Bool.or_eq_true_iff.mp x3 with zl| b4;{cases nb;simpa using k0;simp at zl};{have hlen_t:=beq_eq.mp b4;have hwr:t.length<=m.card+2:=by{rw[<- bt F.tt,<- br j0,hs];have:=bx ({wa.tt,wb.tt}:P ℕ) m;have:=cm wa.tt {wb.tt};simp at this;omega};exact Ny k0 (by rw[bm e0];omega)}};obtain⟨c,hc,w1⟩:=go2 (d:=false) (nu_out:=0) (Nat.zero_le _) h4 (fun _ _ a0 e1=>X7 hp a0 (e1 ▸ l5 h4));exact⟨c,false,by simp[x3,zo,hc,y,gd],w1⟩};{cases nb with| false=>simp at x3| true =>{have zj:beq t.length (k+4)=false:=by{cases hb:beq t.length (k+4);rfl;exact (x3 (by simp[hb])).elim};obtain⟨c,hc,w1⟩:=go2 (d:=true) (nu_out:=1) (le_refl _) k0 (fun _ _ a0 e1=>L7 hp a0 (e1 ▸ l3));exact⟨c,true,by simp[zj,hc,y,gd],w1⟩}}});{cases nb with| false=>simp at xp| true =>{have h4:j4 (d9 M) (e8 M) o 0 z k3 (insert z m):=by{simpa using k0};have x1:=l5 h4;have e0:z ∉ m:=fun hm=>u3 (hs ▸ bn _ hm);have t2:=m9 x1;rw[bm e0] at t2;have d0:a_tt ∈ t.map F.tt:=au.mp (hs ▸ bo _ (by simp));obtain⟨a,zp,rfl⟩:=ar.mp d0;have b1:=ba.mp hz;have z1:z=M^^^a.tt:=bb.mp b1.1;have zq:t.length<=k+3:=by{rw[<- bt F.tt,<- br j0,hs];have:=bx ({a.tt}:P ℕ) m;rw[bv] at this;omega};have qa:q9 M z t=true:=Gf b1.2.1 b1.2.2 (fun hm=>u3 (au.mpr hm));have zv:A4 ls a.tt z=true:=Rw ls a.tt z (by rcases c0 with h0| hm| xh;exact inl h0;exact inr (inl (bb.mp hm));exact inr (inr xh));obtain⟨l0,a1,b3⟩:=BC zp;let r:=l0++a1;have c3:t.Perm (a::r):=by{rw[b3];exact BK};have v0:((a::r).map F.tt).Nodup:=(c3.map F.tt).nodup_iff.mp j0;have u1:a.tt ∉ r.map F.tt:=(az.mp v0).1;have r0:(r.map F.tt).Nodup:=(az.mp v0).2;have zu:t.length=r.length+1:=by{simpa using c3.length_eq};have d2:=f0 a zp;have o1:∀ w ∈ r,d4 M q f w:=fun w hw=>f0 w (c3.mem_iff.mpr (by simp[hw]));let nw:F:=⟨z,y^^^a.lo,y^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩;have e3:d4 M q f nw:=by{subst z1;exact jV (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(u2 p h).1) d2};have y2:∀ v,v ∈ r.map F.tt<->v ∈ m/\v≠a.tt:=fun v=>by{have s3:(t.map F.tt).toFinset=insert a.tt (r.map F.tt).toFinset:=by{ext x;simp[(c3.map F.tt).mem_iff]};have he:v ∈ insert a.tt (r.map F.tt).toFinset<->v ∈ ({a.tt}:P ℕ)∪m:=by{rw[<- s3,<- hs]};simp only[aN,AX,bb,au] at he;constructor;{intro hv;have zz:v≠a.tt:=fun h=>u1 (h ▸ hv);exact (he.mp (inr hv)).elim (fun h1=>absurd h1 zz) (fun hr=>⟨hr,zz⟩)};{rintro⟨hv,zz⟩;exact (he.mpr (inr hv)).elim (fun h1=>absurd h1 zz) id}};let s:Y:=decide (a.tt ∈ m);have n0:=Nw (nw:=nw) (fun p h=>(u2 p h).1) d2 z1 rfl hz c3 z2 x4 s;have a2:=n0.1;have e2:=n0.2.1;have m1:z ∉ r.map F.tt:=fun hm=>e0 (y2 z |>.mp hm).1;have a4:z≠a.tt:=fun he=>u3 (hs ▸ by simp[he]);let g:=if s then nw::a::r else nw::r;let b0:=if s then (pz - a.c) - a.c else pz - a.c;have i0:(g.map F.tt).Nodup:=by{cases c2:s<;>simp only[g,c2,↓reduceIte,ac];{exact az.mpr ⟨m1,r0⟩};{exact az.mpr ⟨by simp[nw,a4,m1],az.mpr ⟨u1,r0⟩⟩}};have a0:∀ w ∈ g,d4 M q f w:=fun w hw=>by{cases c2:s<;>simp only[g,c2,↓reduceIte,ac,aw] at hw;{rcases hw with rfl| hw;exact e3;exact o1 w hw};{rcases hw with rfl| rfl| hw;exact e3;exact d2;exact o1 w hw}};(have e1:(g.map F.tt).toFinset=insert z m:=by{ext v;cases c2:s<;>(have u0:=c2;simp only[s,decide_eq_true_eq,decide_eq_false_iff_not] at u0;simp only[g,c2,↓reduceIte,ac,bq,BT,aN,au,y2,nw];constructor;({(rintro (rfl| h);exact inl rfl;try rcases h with rfl| h);all_goals first| exact inr u0| exact inr h.1});{rintro (rfl| hv);exact inl rfl;by_cases h1:v=a.tt;all_goals first| (subst h1;first| exact absurd hv u0| exact inr (inl rfl))| exact inr ⟨hv,h1⟩| exact inr (inr ⟨hv,h1⟩)})});have d3:g.length<=k+3:=by{rw[<- bt F.tt,<- br i0,e1,bm e0];omega};have c1:b0&&&gd=gd:=G8 u2 i0 a0 a2 (e1 ▸ x1) hle';have x2:(pz - a.c)&&&gd=gd:=by{rw[x7 f.length (pz - a.c) e2];intro l hl;have y0:=(x7 f.length b0 a2.1).mp c1 l hl;cases c2:s<;>simp only[b0,c2,↓reduceIte,ac] at y0;{exact y0};{have e4:=s4 d2;have zf:=l4 f.length (pz - a.c) a.c e2 e4.1 (fun j hj=>by rw[(n0.2.2 j hj).2];have:=x4 j hj;have:=(e4.2 j hj).1;omega);rw[zf.2 l hl] at y0;omega}};have q0:C false g=y:=X7 hp a0 (e1 ▸ x1);have k2:lor (lor 0 (C false l0)) (C false a1)=C false r:=by{simp[r,v6]};have xq:⟨z,b0,g⟩ ∈ E6 M y gd (k+3) t.length ls pz t a (lor 0 (C false l0)) r a1:=by{unfold E6;simp only[show A4 ls a.tt (xor M a.tt)=true from by simpa[q1,<- z1] using zv,show beq (land (sub pz a.c) gd) gd=true from beq_eq.mpr x2,show q9 M (xor M a.tt) t=true from by simpa[q1,<- z1] using qa,ag,h7,bg];rw[show (⟨xor M a.tt,xor y a.lo,xor y a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:F)=nw from by simp[nw,z1],show lor (lor (lor 0 (C false l0)) (C false a1)) a.a0=d8 false nw|||C false r from by rw[k2,g3,bd];rfl,show xor M a.tt=z from z1.symm];cases c2:s<;>simp only[g,b0,c2,↓reduceIte,ac] at d3 c1 q0 ⊢;{left;simp[ble_eq.mpr zq,show beq (d8 false nw|||C false r) y=true from by simpa[beq_eq,p5] using q0]};{right;have r2:ble (succ t.length) (k+3)=true:=ble_eq.mpr (by simp at d3;omega);have y1:beq (land (sub (sub pz a.c) a.c) gd) gd=true:=beq_eq.mpr c1;have s2:beq (lor (d8 false nw|||C false r) a.s0) y=true:=a3 false nw a r q0;simp only[r2,y1,s2,CB,g1,BU];rfl}};have zm:⟨z,b0,g⟩ ∈ o5 M y gd (k+3) t.length ls pz t t [] 0:=by{have zd:⟨z,b0,g⟩ ∈ o5 M y gd (k+3) t.length ls pz t (l0++(a::a1)) [] 0:=Ps l0 [] 0 a1 _ (by simpa[r] using xq);rwa [<- b3] at zd};have zk:beq t.length (k+4)=false:=j9 (by omega);exact⟨⟨z,b0,g⟩,false,by simp[zk,zm,y,gd],k3,hle',i0,a0,a2,e1 ▸ h4⟩}}}
lemma Fr {M a3:ℕ}{avM_fn:ℕ->P ℕ}{b3:W (ℕ×ℕ)}{a4:W (ℕ×ℕ)}(c1:a3≠0)(b2:a3≠M)(hp:∀ pq ∈ b3,M.testBit pq.1=true/\a3.testBit pq.1=true/\M.testBit pq.2=true/\a3.testBit pq.2=false)(a0:∀ p ∈ a4,p.1&&&M=p.1/\a3&&&p.1≠0/\a3&&&p.1≠p.1/\1<=p.2/\¬ i1 (d9 p.1) (e8 p.1) (a3&&&p.1) (p.2 - 1) 1 (avM_fn p.1)):∀ (k:ℕ)(r:Y)(ls pz:ℕ)(zs:W ℕ)(i:W F),(i.map F.tt).Nodup->(∀ w ∈ i,d4 M b3 a4 w)->m6 avM_fn a4 k r.toNat pz i->j4 (d9 M) (e8 M) a3 r.toNat ls zs (i.map F.tt).toFinset->zs.length<=k->d6 M a3 (M^^^a3) (2^b3.length - 1) (g8 a4.length) k r ls pz i=true:=by intro k;induction k with| zero =>{intro r ls pz zs i e _ _ d f;have c2:zs=[]:=AI (by omega);subst c2;obtain⟨x,rfl,hx⟩:=Q2 e d;cases r<;>simp[d6,E3,hx]}| succ k ih =>{cases k with| zero =>{intro r ls pz zs i e _ _ d f;cases r;{exact X8 e (l5 d) f};{exact X8 e (l5 d) f}}| succ k =>{cases k with| zero =>{intro r ls pz zs i e o _ d f;cases r;{exact Fn e (fun w hw=>(o w hw).sub) c1 b2 (l5 d) f};{exact Fn e (fun w hw=>(o w hw).sub) c1 b2 (l5 d) f}}| succ k =>{intro r ls pz zs i e o m d f;have s:i.length<=k+4:=by{have hc:=m9 (l5 d);rw[br e,bt] at hc;omega};have q:∀ l < a4.length,32<=c5 pz l:=(x7 a4.length pz m.1).mp (G8 a0 e o m (l5 d) f);apply @Pv M a3 b3 a4 (M^^^a3) k r ⟨ls,pz,i⟩ e o m.1 q s;rw[ad];by_cases hg:i.map F.tt=[a3];{left;simp[E3,hg]};{right;obtain⟨c,d1,j,a2,y,b0,t,h,g⟩:=Qx hp a0 e o m d f hg;unfold z6;simp only[w6];by_cases v:(!r||beq i.length (k+4))=true;{simp only[v,g1] at j ⊢;obtain⟨z,rfl,b1⟩:=j;have a1:beq (C false i) (2^b3.length - 1)=true:=beq_eq.mpr z;simp only[a1,g1,AT,bj,bp];exact⟨c,b1,ih false c.ls c.pz a2 c.ws b0 t h g y⟩};{simp only[v,ac,↓reduceIte,any_append,AT,bj,ad,bp] at j ⊢;rcases j with ⟨rfl,b1⟩| ⟨rfl,c3⟩;{left;exact⟨c,b1,ih true c.ls c.pz a2 c.ws b0 t h g y⟩};{right;exact⟨c,c3,ih false c.ls c.pz a2 c.ws b0 t h g y⟩}}}}}}
def y7 (tt:ℕ):W (ℕ×ℕ)->ℕ
|[]=>0
|(m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*y7 tt rest
def y8 (tt:ℕ):W (ℕ×ℕ)->ℕ
|[]=>0
|(m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*y8 tt rest
lemma Ol (e:ℕ)(c:W (ℕ×ℕ)):O1 (y7 e c) c.length (fun l=>e&&&(c.getD l (0,0)).1=0):=by induction c with| nil=>exact⟨by simp[y7],fun l g=>by simp at g⟩| cons p d h =>{unfold y7;have f:(if beq (land e p.1) 0 then 1 else 0)<=1:=by{split_ifs<;>decide};refine⟨?_,fun l g=>?_⟩;{simp only[aF,cf,cg];have:=h.1;omega};{cases l with| zero =>{rw[n4];simp only[AZ];have i:((if beq (land e p.1) 0 then 1 else 0)+64*y7 e d) % 64=(if beq (land e p.1) 0 then 1 else 0):=by{omega};rw[i];refine⟨f,fun j=>?_⟩;simpa[beq_eq,g7] using j}| succ l =>{rw[n3];have m:((if beq (land e p.1) 0 then 1 else 0)+64*y7 e d)/64=y7 e d:=by{omega};rw[m];simpa[BA] using h.2 l (ct g)}}}
lemma Om (e:ℕ)(c:W (ℕ×ℕ)):O1 (y8 e c) c.length (fun l=>e&&&(c.getD l (0,0)).1=(c.getD l (0,0)).1):=by induction c with| nil=>exact⟨by simp[y8],fun l g=>by simp at g⟩| cons p d h =>{unfold y8;have f:(if beq (land e p.1) p.1 then 1 else 0)<=1:=by{split_ifs<;>decide};refine⟨?_,fun l g=>?_⟩;{simp only[aF,cf,cg];have:=h.1;omega};{cases l with| zero =>{rw[n4];simp only[AZ];have i:((if beq (land e p.1) p.1 then 1 else 0)+64*y8 e d) % 64=(if beq (land e p.1) p.1 then 1 else 0):=by{omega};rw[i];refine⟨f,fun j=>?_⟩;simpa[beq_eq,g7] using j}| succ l =>{rw[n3];have m:((if beq (land e p.1) p.1 then 1 else 0)+64*y8 e d)/64=y8 e d:=by{omega};rw[m];simpa[BA] using h.2 l (ct g)}}}
lemma I0 {M:ℕ}{f:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{g:W F}(p:∀ w ∈ g,d4 M f c w)(h:g.length<=63):f3 g < 64^c.length/\∀ l < c.length,c5 (f3 g) l=g5 g l/\g5 g l<=g.length:=by
 induction g with
 | nil=>exact⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[f3,g5,R4],by simp[g5]⟩⟩
 | cons w d q =>
  have m:=p w (by simp);have o:∀ x ∈ d,d4 M f c x:=fun x r=>p x (ca _ r);have ⟨n,k⟩:=q o (by simp only[aF] at h;omega);have e:=s4 m
  have j:=X2 c.length w.c (f3 d) e.1 n (fun l i=>by
   have:=(e.2 l i).1;have:=(k l i).1;have:=(k l i).2;simp only[aF] at h;omega)
  refine⟨j.1,fun l i=>?_⟩
  change c5 (w.c+f3 d) l=c5 w.c l+g5 d l /\
   c5 w.c l+g5 d l<=d.length+1
  rw[j.2 l i,(k l i).1];have:=(e.2 l i).1;have:=(k l i).2;exact⟨rfl,by omega⟩
end Soundness
section CircP
def i2:ℕ:=36
def Q:ℕ:=68719476735
def f8:ℕ:=8402758131
lemma Ru:Q=2^i2 - 1:=by decide +kernel
lemma H5 (r:ℕ):Q.testBit r=decide (r < i2):=by rw[Ru,ap]
def Hd:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def yM (p:Fin 6×Fin 6):W Y:=PEqualNP.Represents.oneEach p.1 p.2
def A0:W (W Y):=Hd.map yM
def k7:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def K7 (M:ℕ):P ℕ:=(k7.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def R5 (M k:ℕ):Prop:=¬ i1 (d9 M) (e8 M) (f8&&&M) k 1 (K7 M)
def G0 (M:ℕ)(e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:F):Y:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (o9 e w.tt)&&beq w.hi (o8 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (y7 w.tt d)&&beq w.b (y8 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (n8 d.length) w.c)
def G4 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):F :=
 let lo:=o9 e w
 let hi:=o8 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=y7 w d
 let b:=y8 w d
 let c:=lor a b
 let nc:=xor (n8 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def q8:W ℕ->W ℕ->W ℕ
|[],d=>d.reverse
|x::xs,d=>if d.contains x then q8 xs d else q8 xs (x::d)
lemma M7 {M:ℕ}{d:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}{w:F}(h:G0 M d c w=true):d4 M d c w:=by
 unfold G0 at h;simp only[af,cc,beq_eq,g7,g3,q1] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,j⟩,l⟩,f⟩,g⟩,m⟩,q⟩,p⟩,o⟩,i⟩:=h;refine ⟨e,j,l,f,g,m,?_,?_,o,i⟩
 . rw[q];exact Ol w.tt c
 . rw[p];exact Om w.tt c
def step (w:W Y)(g:Gate):W Y:=w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def f7 (F:W (W Y)) (i:ℕ):ℕ:=u9 (F.map fun w=>w.getD i false)
lemma Qh (F:W (W Y)) (i r:ℕ):(F.map fun w=>w.getD i false).getD r false=(F.getD r []).getD i false:=by simp only[cn,BX];cases F[r]?<;>simp
lemma t6 (F:W (W Y)) (i r:ℕ):(f7 F i).testBit r=(F.getD r []).getD i false:=by rw[f7,Z6,Qh]
lemma Af {F:W (W Y)}{r:ℕ}(h:r < F.length):F.getD r [] ∈ F:=by simp only[cn,co h,Option.getD_some];exact bu h
lemma Ae {F:W (W Y)}{r:ℕ}(h:F.length<=r):F.getD r []=[]:=by simp[BG h]
lemma Qj {w:W Y}{g:Gate}{i:ℕ}(c:i≠w.length):(step w g).getD i false=w.getD i false:=by
 simp only[step,cn];rcases Nat.lt_or_gt_of_ne c with h| h
 . rw[List.getElem?_append_left h]
 . rw[BG (by simp;omega),BG (by omega)]
lemma Qi {w:W Y}{g:Gate}:(step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by simp[step]
lemma Gs (F:W (W Y)) (g:Gate)(r:ℕ):(F.map (fun w=>step w g)).getD r []=if r < F.length then step (F.getD r []) g else []:=by
 simp only[cn,BX];by_cases h:r < F.length
 . simp[h]
 . simp[h]
lemma Ca {F:W (W Y)}{L:ℕ}(c:∀ w ∈ F,w.length=L) (g:Gate){i:ℕ}(d:i≠L):f7 (F.map (fun w=>step w g)) i=f7 F i:=by
 apply ao;intro r;rw[t6,t6,Gs];by_cases h:r < F.length
 . simp only[h,↓reduceIte];rw[Qj (by rw[c _ (Af h)];exact d)]
 . simp only[h,↓reduceIte];rw[Ae (cp h)]
lemma Rc {F:W (W Y)}{L:ℕ}(c:∀ w ∈ F,w.length=L) {i:ℕ}(d:L<=i):f7 F i=0:=by
 apply ao;intro r;rw[t6,ch];by_cases h:r < F.length
 . exact List.getD_eq_default _ _ (by rw[c _ (Af h)];exact d)
 . rw[Ae (cp h)];rfl
lemma Sb {F:W (W Y)}(hN:F.length=i2) (i r:ℕ)(hr:i2<=r):(f7 F i).testBit r=false:=by rw[t6,Ae (by omega)];rfl
lemma Ha {x:ℕ}(c:∀ r,i2<=r->x.testBit r=false):x&&&Q=x:=by apply ao;intro r;rw[al,H5];by_cases h:r < i2<;>simp[h];exact c r (cp h)
lemma He {x:ℕ}(c:∀ r,i2<=r->x.testBit r=false):x|||Q=Q:=by apply ao;intro r;rw[an,H5];by_cases h:r < i2<;>simp[h];exact c r (cp h)
def Cc (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma z5 {F:W (W Y)}{L:ℕ}(d:∀ w ∈ F,w.length=L) (e:F.length=i2) (g:Gate)(z:ℕ)(c:∀ r,(r < i2->z.testBit r=g.op.eval (g.inputs.map fun i=>(F.getD r []).getD i false))/\(i2<=r->z.testBit r=false)):f7 (F.map (fun w=>step w g)) L=z:=by
 apply ao;intro r;rw[t6,Gs];by_cases h:r < F.length
 . simp only[h,↓reduceIte];have:=Qi (w:=F.getD r []) (g:=g);rw[d _ (Af h)] at this;rw[this,(c r).1 (e ▸ h)]
 . simp only[h,↓reduceIte];rw[(c r).2 (by omega)];rfl
def Jv:GateOp->Y
|GateOp.not=>true
|_=>false
def t8 (gs:W Gate):ℕ:=(gs.filter fun g=>Jv g.op).length
lemma Nq (C:Circuit):t8 C.gates=PEqualNP.NotBracket.notCount C:=by unfold t8 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _;cases g.op<;>rfl
lemma Re {F:W (W Y)}{L:ℕ}(t:∀ w ∈ F,w.length=L) (o:F.length=i2) (av:P ℕ)(c:∀ i,g9 Q av (f7 F i)) (g:Gate)(hg:Cc g):∃ z,(g9 Q av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ d9 Q a b)\/(g.op=GateOp.not/\∃ a ∈ av,z ∈ e8 Q a))/\f7 (F.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,p⟩:=g;obtain ⟨q,v⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at q;simp only at v;have m:=Sb o;have s:∀ r,i2<=r->Q.testBit r=false:=fun r f=>by rw[H5];simp;omega
 have hmk':∀ r,r < i2->Q.testBit r=true:=fun r f=>by rw[H5];simp;omega
 match p,v with
 | [],_ =>
  rcases q with rfl| rfl| rfl
  . refine ⟨Q,inl (inr (inl rfl)),z5 t o _ _ ?_⟩;intro r;exact ⟨fun f=>by simp[hmk' r f,GateOp.eval],s r⟩
  . refine ⟨0,inl (inl rfl),z5 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨Q,inl (inr (inl rfl)),z5 t o _ _ ?_⟩;intro r;exact ⟨fun f=>by simp[hmk' r f,GateOp.eval],s r⟩
 | [i],_ =>
  rcases q with rfl| rfl| rfl
  . refine ⟨f7 F i,inl (c i),z5 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[t6,GateOp.eval],m i r⟩
  . refine ⟨f7 F i,inl (c i),z5 t o _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[t6,GateOp.eval],m i r⟩
  . refine ⟨Q^^^f7 F i,?_,z5 t o _ _ ?_⟩
    . rcases c i with h0| h1| l
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases e:Q^^^f7 F i=0
        . exact inl (inl e)
        . by_cases d:Q^^^f7 F i=Q
          . exact inl (inr (inl d))
          . exact inr (inr ⟨rfl,f7 F i,l,ba.mpr ⟨cu _,e,d⟩⟩)
    . intro r;exact ⟨fun f=>by simp[hmk' r f,t6,GateOp.eval],
       fun f=>by simp[s r f,m i r f]⟩
 | [i,j],_ =>
  rcases q with rfl| rfl| rfl
  . refine ⟨f7 F i&&&f7 F j,?_,z5 t o _ _ ?_⟩
    . by_cases e:f7 F i&&&f7 F j=0
      . exact inl (inl e)
      . by_cases d:f7 F i&&&f7 F j=Q
        . exact inl (inr (inl d))
        . rcases c i with b1| b0| a2
          . simp[b1] at e
          . left;rw[b0,bf,Ha (m j)];exact c j
          . rcases c j with a1| a0| y
            . simp[a1] at e
            . left;rw[a0,Ha (m i)];exact c i
            . by_cases he:f7 F i=f7 F j
              . left;rw[he,ce];exact c j
              . exact inr (inl ⟨_,a2,_,y,he,ba.mpr ⟨by simp,e,d⟩⟩)
    . intro r;exact ⟨fun _=>by simp[t6,GateOp.eval],fun f=>by simp[m i r f]⟩
  . refine ⟨f7 F i|||f7 F j,?_,z5 t o _ _ ?_⟩
    . by_cases e:f7 F i|||f7 F j=0
      . exact inl (inl e)
      . by_cases d:f7 F i|||f7 F j=Q
        . exact inl (inr (inl d))
        . rcases c i with b1| b0| a2
          . left;rw[b1,BW];exact c j
          . rw[b0,bd,He (m j)] at d;exact absurd rfl d
          . rcases c j with a1| a0| y
            . left;rw[a1,cl];exact c i
            . rw[a0,He (m i)] at d;exact absurd rfl d
            . by_cases he:f7 F i=f7 F j
              . left;rw[he,Nat.or_self];exact c j
              . exact inr (inl ⟨_,a2,_,y,he,ba.mpr ⟨by simp,e,d⟩⟩)
    . intro r;exact ⟨fun _=>by simp[t6,GateOp.eval],fun f=>by simp[m i r f,m j r f]⟩
  . refine ⟨Q^^^f7 F i,?_,z5 t o _ _ ?_⟩
    . rcases c i with h0| h1| l
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases e:Q^^^f7 F i=0
        . exact inl (inl e)
        . by_cases d:Q^^^f7 F i=Q
          . exact inl (inr (inl d))
          . exact inr (inr ⟨rfl,f7 F i,l,ba.mpr ⟨cu _,e,d⟩⟩)
    . intro r;exact ⟨fun f=>by simp[hmk' r f,t6,GateOp.eval],
       fun f=>by simp[s r f,m i r f]⟩
 | _::_::_::_,h=>simp at h
def P3 (gs:W Gate)(F:W (W Y)):W (W Y):=gs.foldl (fun F g=>F.map (fun w=>step w g)) F
lemma Rl (c:W Gate):∀ F,P3 c F=F.map (fun w=>c.foldl step w):=by
 induction c with
 | nil=>intro F;simp[P3]
 | cons g c d=>intro F;show P3 c (F.map (fun w=>step w g))=_;rw[d,List.map_map];rfl
lemma Rm (tgt:ℕ)(gs:W Gate)(hg:∀ g ∈ gs,Cc g)
  (m:tgt≠0)(l:tgt≠Q) :
  ∀ (L:ℕ)(F:W (W Y)) (av:P ℕ),(∀ w ∈ F,w.length=L)->F.length=i2 ->
   (∀ i,g9 Q av (f7 F i))->∀ o,f7 (P3 gs F) o=tgt ->
   i1 (d9 Q) (e8 Q) tgt gs.length (t8 gs) av:=by
 induction gs with
|nil =>
  intro L F av _ _ d o ho;rcases (ho ▸ d o) with h0| h1| hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
|cons g gs ih =>
  intro L F av hl hN d o ho;obtain ⟨z,hz,f⟩:=Re hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ F.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=ar.mp hw;simp[step,hl w0 k]
  have hN':(F.map (fun w=>step w g)).length=i2:=by simp[hN]
  have e:t8 gs<=t8 (g::gs):=by
   unfold t8;rw[AR];split_ifs<;>simp
  rw[aF];rcases hz with hin| ⟨a,ha,b,hb,n,hz⟩| ⟨j,a,ha,hz⟩
  . have hinv':∀ i,g9 Q av (f7 (F.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Ca hl g hi];exact d i
    exact inl (D7 (ih (fun g hg'=>hg g (ca _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,g9 Q (insert z av) (f7 (F.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (bz _ _))
     . rw[Ca hl g hi];rcases d i with h0| h1| hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (AM hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     D7 (ih (fun g hg'=>hg g (ca _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,g9 Q (insert z av) (f7 (F.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (bz _ _))
     . rw[Ca hl g hi];rcases d i with h0| h1| hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (AM hm))
    have hnc_succ:t8 (g::gs)=t8 gs+1:=by
     unfold t8;rw[AR,ite_eq_left (by simp[Jv,j])];simp
    have h:t8 (g::gs) - 1=t8 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (ca _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma yJ:A0.length=i2:=by decide +kernel
lemma Ju:∀ w ∈ A0,w.length=12:=by decide +kernel
lemma Fw:f8≠0/\f8≠Q/\f8&&&Q=f8:=by decide +kernel
lemma Sf:(AF 12).all (fun i=>let x:=f7 A0 i
 beq x 0||beq x Q||(k7.map (fun u=>land u Q)).contains x)=true:=by decide +kernel
def R0 (i j w:Nat):Nat:=P8 (CE 2 i) fun pi=>P8 (CE 2 j) fun pj=>AA (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q1b (i j w:Nat):R0 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by unfold R0;rw[Do,Do,W5,W5];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma Pb (i j w k:Nat):(R0 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[q1b];by_cases e:i=j
 . subst j;simp
 by_cases d:k=i
 . subst k;simp only[Equiv.swap_apply_left];by_cases h:w.testBit i=w.testBit j
   . simpa only[ite_eq_left h] using h
   . simp only[ite_eq_right h,aq,an,Nat.testBit_two_pow_self,aj];cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 by_cases c:k=j
 . subst k;simp only[Equiv.swap_apply_right];by_cases h:w.testBit i=w.testBit j
   . simpa only[ite_eq_left h] using h.symm
   . simp only[ite_eq_right h,aq,an,
      Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 . rw[Equiv.swap_apply_of_ne_of_ne d c]
   split
   . rfl
   . simp[Nat.testBit_two_pow_of_ne (Ne.symm d),
      Nat.testBit_two_pow_of_ne (Ne.symm c)]
def j7:W (Nat×Nat)->Nat->Nat
|[],w=>w
|(i,j)::xs,w=>R0 i j (j7 xs w)
def Y6:W (Nat×Nat)->Equiv.Perm Nat
|[]=>Equiv.refl _
|(i,j)::xs=>(Equiv.swap i j).trans (Y6 xs)
lemma L6 (c:W (Nat×Nat)) (w k:Nat):(j7 c w).testBit k=w.testBit (Y6 c k):=by
 induction c generalizing k with
 | nil=>rfl
 | cons p d e=>rcases p with ⟨i,j⟩;exact (Pb i j _ k).trans (e _)
lemma Oy (c:W (Nat×Nat)):Function.Injective (j7 c):=by intro x y d;apply ao;intro k;obtain ⟨j,rfl⟩:=(Y6 c).surjective k;simpa only[L6] using congrArg (fun z:Nat=>z.testBit j) d
lemma Ox (c:W (Nat×Nat)) (a b:Nat):j7 c (a&&&b)=j7 c a&&&j7 c b:=by apply ao;intro j;simp only[L6,al]
lemma Pj (c:W (Nat×Nat)) (a b:Nat):j7 c (a|||b)=j7 c a|||j7 c b:=by apply ao;intro j;simp only[L6,an]
lemma Oz (c:W (Nat×Nat)) (a b:Nat):j7 c (a^^^b)=j7 c a^^^j7 c b:=by apply ao;intro j;simp only[L6,aq]
lemma On (c:W (Nat×Nat)):j7 c 0=0:=by apply ao;intro j;simp[L6]
lemma Er (i:W (Nat×Nat)) (m g:Nat)(k nu:Nat)(s:P Nat):i1 (d9 m) (e8 m) g k nu s->i1 (d9 (j7 i m)) (e8 (j7 i m)) (j7 i g) k nu (s.image (j7 i)):=by
 let f:=j7 i;have t:Function.Injective f:=Oy i;have z0:f 0=0:=On i
 have d {x:Nat}(y:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun v=>y.1 (t (v.trans z0.symm)),fun v=>y.2 (t v)⟩
 induction k generalizing nu s with
 | zero=>intro h;exact AS f h
 | succ k p =>
  rintro (j| ⟨a,r,b,hb,ne,z,q,n⟩| ⟨l,a,r,z,q,n⟩)
  . exact inl (p nu s j)
  . obtain ⟨c,o⟩:=ba.mp q
    refine inr (inl ⟨f a,AS f r,f b,AS f hb,
     fun e=>ne (t e),f z,ba.mpr ⟨?_,d o⟩,?_⟩)
    . rcases aN.mp c with rfl| h
      . exact aN.mpr (inl (Ox i a b))
      . rcases bb.mp h with rfl;exact aN.mpr (inr (bb.mpr (Pj i a b)))
    . simpa only[BQ] using p nu _ n
  . obtain ⟨c,o⟩:=ba.mp q
    refine inr (inr ⟨l,f a,AS f r,f z,ba.mpr
     ⟨?_,d o⟩,?_⟩)
    . rcases bb.mp c with rfl;exact bb.mpr (Oz i m a)
    . simpa only[BQ] using p (nu - 1) _ n
def h9 (M:ℕ)(A:W ℕ):P ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def x8 (M:ℕ)(A:W ℕ)(k:ℕ):Prop:=¬ i1 (d9 M) (e8 M) (f8&&&M) k 1 (h9 M A)
def I5:W ℕ->ℕ->W ℕ
|[],_=>[]
|x::xs,am=>if am % 2=1 then x::I5 xs (am/2) else I5 xs (am/2)
def u (am:ℕ):W ℕ:=I5 k7 am
lemma Pa {M k:ℕ}(h:x8 M k7 k):R5 M k:=h
lemma Qm (L:W ℕ):∀ (d a:ℕ),a ∈ I5 L d->a ∈ L:=by
 induction L with
 | nil=>intro d a c;simp[I5] at c
 | cons x xs e =>
  intro d a c;simp only[I5] at c;split_ifs at c
  . rcases aw.mp c with rfl| f
    . exact aw.mpr (inl rfl)
    . exact aw.mpr (inr (e _ _ f))
  . exact aw.mpr (inr (e _ _ c))
def c4 (M:ℕ)(A:W ℕ)(K:ℕ)(d:W ℕ):Prop:=∀ (zs:W ℕ)(S:P ℕ),zs.length<=K->S ⊆ h9 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ j4 (d9 M) (e8 M) (f8&&&M) 1 0 zs S
lemma Ed {M K:ℕ}{A:W ℕ}(h:c4 M A K []):x8 M A K:=by intro g;obtain ⟨e,d,S,i,c⟩:=Fp g;exact h e S d i (fun _ f=>nomatch f) c
lemma Pu (w:ℕ){M K:ℕ}{A s e:W ℕ}(y:A.all (fun a=>a==w||s.contains a)=true) (h1:c4 M s K e)(z:c4 M A K (w::e)):c4 M A K e:=by
 intro l S h q c d;by_cases o:w&&&M ∈ S
 . refine z l S h q ?_ d;intro r t;rcases aw.mp t with rfl| i
   . exact o
   . exact c r i
 . refine h1 l S h ?_ c d;intro x m;have f:=q m;simp only[h9,ba,au,ar] at f ⊢;obtain ⟨⟨a,v,rfl⟩,h0,j⟩:=f;refine ⟨⟨a,?_,rfl⟩,h0,j⟩;have p:=bk.mp y a v;simp only[ad,beq_iff_eq,bl] at p;rcases p with rfl| g
   . exact absurd m o
   . exact g
def A5 (M:ℕ)(d:W ℕ)(l:W F):Y:=d.all (fun r=>(l.map F.tt).contains (land r M))
def p7 (M d:ℕ)(f:W (ℕ×ℕ)) (A:W ℕ):W F :=
 let e:=o4 M d (AF i2)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (q8 raw []).map (G4 e f)
def D9 (M d h k i j K:ℕ)(e:W (ℕ×ℕ)) (f:W F)
  (A:W ℕ):Y :=
 let g:=o4 M d (AF i2)
 beq (land M Q) M &&
 beq d (land f8 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (g8 e.length) &&
 beq j (i6 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land f8 p.1) 0&&!beq (land f8 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map F.tt).Nodup &&
 f.all (G0 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map F.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def E0 (M d g j h i K:ℕ)(e:W (ℕ×ℕ)):Y :=
 let f:=o4 M d (AF i2)
 beq (land M Q) M &&
 beq d (land f8 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (g8 e.length) &&
 beq i (i6 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land f8 p.1) 0&&!beq (land f8 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma Po (M c f i g h K:ℕ)(e:W (ℕ×ℕ)) (d:W F)(A:W ℕ):D9 M c f i g h K e d A=(E0 M c f i g h K e&&decide (d.map F.tt).Nodup&&d.all (G0 M (o4 M c (AF i2)) e)&&A.all (fun x=>let y:=land x M;beq y 0||beq y M||(d.map F.tt).contains y) &&
   d.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Gj:∀ (d c:W ℕ)(y:ℕ),y ∈ q8 d c<->y ∈ d\/y ∈ c:=by
 intro d;induction d with
 | nil=>intro c y;simp[q8]
 | cons x d f =>
  intro c y;by_cases e:c.contains x=true
  . have g:x ∈ c:=bl.mp e;rw[q8,ite_eq_left e,f,aw];constructor
    . rintro (h| h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl| h)| h)
      . exact inr g
      . exact inl h
      . exact inr h
  . rw[q8,ite_eq_right e,f,aw,aw];tauto
lemma Pp:∀ (d c:W ℕ),c.Nodup->(q8 d c).Nodup:=by
 intro d;induction d with
 | nil=>intro c h;rw[q8];exact List.nodup_reverse.mpr h
 | cons x d f =>
  intro c h;by_cases e:c.contains x=true
  . rw[q8,ite_eq_left e];exact f c h
  . rw[q8,ite_eq_right e];exact f _ (az.mpr ⟨fun g=>e (bl.mpr g),h⟩)
lemma yL (c d:W (ℕ×ℕ)) (w:ℕ):(G4 c d w).tt=w:=rfl
lemma Ri (c d:W (ℕ×ℕ)):∀ L:W ℕ,(L.map (G4 c d)).map F.tt=L:=by
 intro L;induction L with
 | nil=>rfl
 | cons x L e=>simp only[bq,e,yL]
lemma Gu (M c:ℕ)(d:W (ℕ×ℕ)) (A:W ℕ):(p7 M c d A).map F.tt=q8 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 Ri _ _ _
lemma Rd {M:ℕ}{c d:W (ℕ×ℕ)}{y:ℕ}(e:land y M=y) (g:beq y 0=false) (f:beq y M=false):G0 M c d (G4 c d y)=true:=by unfold G0 G4;simp only[e,g,f,ah,CD,CA]
lemma Gt {M c:ℕ}{d:W (ℕ×ℕ)}{A:W ℕ}{w:F}(e:w ∈ p7 M c d A):∃ x ∈ A,w=G4 (o4 M c (AF i2)) d (land x M)/\beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only[p7,ar] at e;obtain ⟨y,f,rfl⟩:=e;have h:=(Gj _ [] y).mp f
 simp only[List.not_mem_nil,or_false,bs,ar,af,
  cc] at h
 obtain ⟨⟨x,g,rfl⟩,j,i⟩:=h;exact ⟨x,g,rfl,j,i⟩
lemma Gb {M c e i f g K:ℕ}{d:W (ℕ×ℕ)}{A:W ℕ}(h:E0 M c e i f g K d=true):D9 M c e i f g K d (p7 M c d A) A=true:=by
 rw[Po,h,ai];simp only[af,decide_eq_true_eq,bk];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Gu];exact Pp _ _ List.nodup_nil
 . intro w l;obtain ⟨x,_,rfl,o,m⟩:=Gt l;exact Rd (by rw[g7,g7,be,ce]) o m
 . intro x j
   show (beq (land x M) 0||beq (land x M) M ||
    ((p7 M c d A).map F.tt).contains (land x M))=true
   rw[Gu];cases o:beq (land x M) 0
   . cases m:beq (land x M) M
     . simp only[ak];apply bl.mpr;apply (Gj _ _ _).mpr;left;simp only[bs,ar,af,cc];exact ⟨⟨x,j,rfl⟩,o,m⟩
     . simp
   . simp
 . intro w l;obtain ⟨x,j,rfl,_,_⟩:=Gt l;exact bl.mpr (ar.mpr ⟨x,j,rfl⟩)
lemma I {α:Type}{P:α->Prop}{a:α}{l:W α}(d:P a)(c:∀ x ∈ l,P x):∀ x ∈ a::l,P x:=Rq d c
lemma Oo {M K:ℕ}{A d c:W ℕ}(e:c.all (fun r=>d.contains r)=true) (h:c4 M A K c):c4 M A K d :=
 fun j S i m f g =>
  h j S i m (fun r l=>f r (bl.mp (bk.mp e r l))) g
lemma Nk {M K:ℕ}{A:W ℕ}(d:W ℕ)(h:x8 M A K):c4 M A K d:=by intro zs S e f _ c;exact h (L9 (R1 (Eo (l5 c)) e (le_refl 1)) f)
lemma Gh {M c p0 k1 m o K:ℕ}{d:W (ℕ×ℕ)}{z:W F}{A k0:W ℕ}(h2:D9 M c p0 k1 m o K d z A=true) (hL:∀ p ∈ d,x8 p.1 A (p.2 - 1)) (m1:∀ l ∈ z.sublists.filter (fun l=>A5 M k0 l&&u8 k1 m o K l),∀ zs:W ℕ,zs.length<=K->¬ j4 (d9 M) (e8 M) c 1 0 zs (l.map F.tt).toFinset):c4 M A K k0:=by
 unfold D9 at h2
 simp only[af,cc,beq_eq,ble_eq,g7,q1,
  decide_eq_true_eq,bk,ad,bl] at h2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c3,j⟩,r1⟩,r0⟩,x1⟩,o1⟩,l2⟩,l3⟩,hK15⟩,d1⟩,
  zc⟩,zb⟩,c1⟩,za⟩:=h2
 have z1:c≠0:=fun he=>by simp[he] at r1
 have z0:c≠M:=fun he=>by simp[he] at r0
 let g:=o4 M c (AF i2)
 have v:∀ pq ∈ g,M.testBit pq.1=true/\c.testBit pq.1=true /\
   M.testBit pq.2=true/\c.testBit pq.2=false:=Q8 M c (AF i2)
 have a1:∀ p ∈ d,p.1&&&M=p.1/\c&&&p.1≠0/\c&&&p.1≠p.1 /\
   1<=p.2/\¬ i1 (d9 p.1) (e8 p.1) (c&&&p.1) (p.2 - 1) 1 (h9 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨c2,u2⟩,u1⟩,s0⟩,_⟩:=d1 p hp
  have a2:c&&&p.1=f8&&&p.1:=by
   rw[j,be,bf M p.1,c2]
  refine ⟨c2,?_,?_,s0,?_⟩
  . rw[a2];intro he;simp[he] at u2
  . rw[a2];intro he;simp[he] at u1
  . rw[a2];exact hL p hp
 have y:∀ p ∈ d,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=d1 p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t m0 u3 o0;rw[<- j] at o0;let l:=z.filter (fun w=>decide (w.tt ∈ S));have l0:l ∈ z.sublists:=rc.mpr BB
 have b0:(l.map F.tt).Nodup:=by
  have r2:(l.map F.tt).Sublist (z.map F.tt):=List.Sublist.map F.tt BB;exact zc.sublist r2
 have i:∀ w ∈ l,d4 M g d w:=fun w hw =>
  M7 (zb w (bs.mp hw).1)
 have e4:(l.map F.tt).toFinset=S:=by
  ext x;simp only[l,au,ar,bs,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,y1⟩,rfl⟩;exact y1
  . intro t3;have d2:=m0 t3;simp only[h9,ba,au,ar] at d2;rcases d2 with ⟨⟨u,b2,rfl⟩,x3,x2⟩;rcases c1 u b2 with (h0| h1)| s
    . exact absurd h0 x3
    . exact absurd h1 x2
    . obtain ⟨w,p1,d3⟩:=ar.mp s;exact ⟨w,⟨p1,d3.symm ▸ t3⟩,d3⟩
 have hpor':j4 (d9 M) (e8 M) c 1 0 zs (l.map F.tt).toFinset:=e4 ▸ o0;have htr':=l5 hpor'
 have h3:l.length<=K+1:=by
  have:=m9 htr';rw[br b0,bt] at this;omega
 have t2:=L4 K d (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have e2:=I0 i (by omega)
 have b1:=l4 d.length (i6 K d) (f3 l) t2.1 e2.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cn,co e];exact bu e
  have:=y _ s;rw[t2.2 f e,(e2.2 f e).1];have:=(e2.2 f e).2;omega)
 have l1:m6 (fun M'=>h9 M' A) d K 1 (o - f3 l) l:=by
  rw[l3];refine ⟨b1.1,fun f e=>?_⟩
  have s:d.getD f (0,0) ∈ d:=by
   rw[cn,co e];exact bu e
  have zj:=a1 _ s;have hlb:=y _ s;rw[b1.2 f e,t2.2 f e,(e2.2 f e).1];have hsl:=(e2.2 f e).2;refine ⟨by omega,0,0,h9 (d.getD f (0,0)).1 A,by omega,cv _,?_,by omega⟩;intro w hw;have e1:w ∈ z:=(bs.mp hw).1;obtain ⟨u,b2,p2⟩:=ar.mp (za w e1)
  have x4:w.tt&&&(d.getD f (0,0)).1=u&&&(d.getD f (0,0)).1:=by
   rw[<- p2,be,bf M _,zj.1]
  rw[x4];by_cases h0:u&&&(d.getD f (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD f (0,0)).1=(d.getD f (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (ba.mpr ⟨au.mpr (ar.mpr ⟨u,b2,rfl⟩),h0,h1⟩))
 have s2:(o - f3 l)&&&m=m:=by
  rw[l2];exact G8 (avM_fn:=fun M'=>h9 M' A) a1 b0 i l1 htr' t
 have zi:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=L7 v i htr';rw[hl,C2] at h1
    have k3:0 < g.length:=by
     have v2:∃ b < i2,M.testBit b=true/\c.testBit b=true:=by
      by_contra k;push Not at k;apply z1;apply ao;intro b;rw[ch];by_cases h4:b < i2
      . by_cases a0:M.testBit b=true
        . exact cw.mpr (k b h4 a0)
        . have s1:M.testBit b=false:=cw.mpr a0;rw[j,al,s1,bh]
      . have a0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) c3;rw[al,H5] at this;simp[h4] at this;exact this
        rw[j,al,a0,bh]
     have w0:∃ b < i2,M.testBit b=true/\c.testBit b=false:=by
      by_contra k;push Not at k;apply z0;apply ao;intro b;by_cases h4:b < i2
      . by_cases a0:M.testBit b=true
        . have y2:c.testBit b=true:=by
           cases h:c.testBit b
           . exact absurd h (k b h4 a0)
           . rfl
          rw[y2,a0]
        . have s1:M.testBit b=false:=cw.mpr a0;rw[j,al,s1,bh]
      . have a0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) c3;rw[al,H5] at this;simp[h4] at this;exact this
        rw[j,al,a0,bh]
     obtain ⟨p,s0,zg,zf⟩:=v2;obtain ⟨q,ze,zd,z2⟩:=w0
     have s:(p,q) ∈ g:=by
      simp only[g,Y0,M9,BI,ar,bs,rg,
       af,cc]
      exact ⟨p,⟨s0,zg,zf⟩,q,⟨ze,zd,z2⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^g.length:=Nat.one_lt_pow (Nat.ne_of_gt k3) (by decide);omega
  . rfl
 have zh:u8 k1 m o K l=true:=by
  unfold u8;simp only[zi,ah,ai,af,ble_eq,beq_eq,g7];refine ⟨⟨⟨h3,s2⟩,?_⟩,?_⟩
  . rw[o1];cases w1:beq l.length (K+1)
    . simp only[ah];exact L7 v i htr'
    . simp only[ag];exact G7 v b0 i htr' t (beq_eq.mp w1)
  . split_ifs with h
    . rw[o1];exact X4 v b0 i htr' t h
    . rfl
 have k2:A5 M k0 l=true:=by
  simp only[A5,bk,g7,bl];intro r hr;have v1:=u3 r hr;rw[<- e4] at v1;exact au.mp v1
 have e3:l ∈ z.sublists.filter (fun l=>A5 M k0 l&&u8 k1 m o K l) :=
  bs.mpr ⟨l0,by simp[k2,zh]⟩
 exact m1 l e3 zs t hpor'
lemma Oc {K m:ℕ}(d:k7.all (fun x=>(land x Q==x)&&(x != 0)&&(x != Q))=true) (h:c4 Q (u m) K (u m)) (g:W ℕ)(l:g.length<=K):¬ j4 (d9 Q) (e8 Q) f8 1 0 g (u m).toFinset:=by
 have c {x:ℕ}(e:x ∈ u m):x&&&Q=x/\x≠0/\x≠Q:=by
  have f:=bk.mp d x (Qm k7 m x e);simpa[af,g7,and_assoc] using f
 have j:f8&&&Q=f8:=Fw.2.2;rw[<- j];apply h g (u m).toFinset l
 . intro x e;have i:=au.mp e;have f:=c i;exact ba.mpr ⟨au.mpr (ar.mpr ⟨x,i,f.1⟩),f.2⟩
 . intro x e;rw[(c e).1];exact au.mpr e
lemma q1a {M k:ℕ}(h:x8 M k7 k):R5 M k:=h
lemma q1p (w:ℕ){M K:ℕ}{A d c:W ℕ}(e:A.all (fun a=>a==w||d.contains a)=true) (g:c4 M d K c)(f:c4 M A K (w::c)):c4 M A K c:=Pu w e g f
lemma q1o {M K:ℕ}{A d c:W ℕ}(e:c.all (fun r=>d.contains r)=true) (h:c4 M A K c):c4 M A K d:=Oo e h
lemma K6 {M K:ℕ}{A:W ℕ}(c:W ℕ)(h:x8 M A K):c4 M A K c:=Nk c h
lemma D4 {M K:ℕ}{A:W ℕ}(h:c4 M A K []):x8 M A K:=Ed h
def V6 (M:ℕ)(A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Eg {M:ℕ}{A:W ℕ}{x:ℕ}:x ∈ V6 M A<->x ∈ h9 M A:=by
 simp only[V6,h9,bs,ar,ba,au,
  af,cc,g7]
 constructor
 . rintro ⟨⟨a,c,rfl⟩,e,d⟩;exact ⟨⟨a,c,rfl⟩,fun h=>by simp[h] at e,fun h=>by simp[h] at d⟩
 . rintro ⟨⟨a,c,rfl⟩,e,d⟩;exact ⟨⟨a,c,rfl⟩,cw.mpr (fun h=>e (beq_eq.mp h)),cw.mpr (fun h=>d (beq_eq.mp h))⟩
def H9 (e d K:ℕ)(g:W ℕ)(M:ℕ) :
  W F->W ℕ->ℕ->ℕ->ℕ->W F->W g6
|[],_,len,pz,cut1,f =>
   AA (motive:=fun _=>W g6) []
    (let l:=f.reverse
     AA (motive:=fun _=>W g6) [] [⟨0,pz,l⟩]
      (AA
       (AA true (h8 e l) (beq len K))
       (beq (C false l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
|w::ws,sufs,len,pz,cut1,f =>
   AG (motive:=fun _=>W g6) []
    (fun h sufsTl _ =>
     let om :=
      AA (motive:=fun _=>W g6)
       (AA (motive:=fun _=>W g6) []
        (H9 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      AA (motive:=fun _=>W g6) []
       (P8 (sub pz w.c) fun pz' =>
        AA (motive:=fun _=>W g6) []
         (P8 (lor cut1 w.s1) fun cut1' =>
          AA (motive:=fun _=>W g6) []
           (H9 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def n6 (h e f K:ℕ)(g:W ℕ)(M:ℕ)(d:W F):W g6:=H9 h e K g M d (K1 true d) 0 f 0 []
lemma Qy (d c:W F):f3 (d++c)=f3 d+f3 c:=by
 induction d with
 | nil=>simp[f3]
 | cons w e ih=>change w.c+f3 (e++c)=(w.c+f3 e)+f3 c;omega
lemma W9 {M:ℕ}{c:W (ℕ×ℕ)}{e:W (ℕ×ℕ)}{d:Y}{g:W F}(f:∀ w ∈ g,d4 M c e w)(r:ℕ)(j:c.length<=r):(C d g).testBit r=false:=by
 rw[j6];simp only[BF];intro w h;have i:=Gx (f w h) r j;cases d
 . change ¬ (w.s0.testBit r=true);rw[(f w h).hs0,al,i,bh];decide
 . change ¬ (w.s1.testBit r=true);rw[i];decide
lemma Ep {M:ℕ}{c:W (ℕ×ℕ)}{e:W (ℕ×ℕ)}{g:W F}(f:∀ w ∈ g,d4 M c e w)(h:C false g=2^c.length - 1):C true g=2^c.length - 1:=by
 apply ao;intro r;by_cases l:r < c.length
 . have m:(2^c.length - 1).testBit r=true:=by rw[ap];simpa using l
   rw[m];have o:=congrArg (fun x=>x.testBit r) h;rw[m,j6,bp] at o;obtain ⟨w,j,d⟩:=o;rw[j6,bp];refine ⟨w,j,?_⟩;change w.s0.testBit r=true at d;rw[(f w j).hs0,al,af] at d;exact d.2
 . have i:c.length<=r:=by omega
   rw[W9 f r i,ap];simp[l]
lemma Ee {M:ℕ}{c:W (ℕ×ℕ)}{d:W (ℕ×ℕ)}{l p f:W F}(i:p.Sublist f)(h:∀ w ∈ l,d4 M c d w)(g:∀ w ∈ f,d4 M c d w)(e:C true (l++p)=2^c.length - 1):lor (C true l) (C true f)=2^c.length - 1:=by
 apply ao;intro r;change ((C true l)|||(C true f)).testBit r=_;rw[an];by_cases q:r < c.length
 . have s:(2^c.length - 1).testBit r=true:=by rw[ap];simpa using q
   rw[s];have t:=congrArg (fun x=>x.testBit r) e;rw[s,v6,an,ad] at t;rcases t with z| v
   . rw[z,aj]
   . rw[j6,bp] at v;obtain ⟨w,y,o⟩:=v
     have m:(C true f).testBit r=true:=by
      rw[j6,bp];exact ⟨w,i.subset y,o⟩
     rw[m,Bool.or_true]
 . have j:c.length<=r:=by omega
   rw[W9 h r j,W9 g r j,ap];simp[q]
lemma Ok {M K:ℕ}{l:W (ℕ×ℕ)}{c:W (ℕ×ℕ)}(a0:K<=15) (g:∀ p ∈ c,1<=p.2/\p.2<=16+K) {p q:W F}(m:∀ w ∈ p,d4 M l c w)(s:∀ w ∈ q,d4 M l c w)(v:(p++q).length<=K+1) (hg:(i6 K c - f3 (p++q))&&&g8 c.length=g8 c.length):(i6 K c - f3 p)&&&g8 c.length=g8 c.length:=by
 have y:=L4 K c (by omega)
  (fun r hr=>⟨(g r hr).1,by have:=(g r hr).2;omega⟩)
 have o:∀ w ∈ p++q,d4 M l c w:=fun w hw=>by
  rcases bg.mp hw with hp| hq
  . exact m w hp
  . exact s w hq
 have f:=I0 o (by omega);have i:=I0 m (by simp at v;omega)
 have h:=l4 c.length (i6 K c) (f3 (p++q)) y.1 f.1 (fun e d=>by
  have t:c.getD e (0,0) ∈ c:=by
   rw[cn,co d];exact bu d
  have:=g _ t;rw[y.2 e d,(f.2 e d).1];have:=(f.2 e d).2;omega)
 have j:=l4 c.length (i6 K c) (f3 p) y.1 i.1 (fun e d=>by
  have t:c.getD e (0,0) ∈ c:=by
   rw[cn,co d];exact bu d
  have:=g _ t;rw[y.2 e d,(i.2 e d).1];have:=(i.2 e d).2;simp at v;omega)
 rw[x7 c.length _ h.1] at hg;rw[x7 c.length _ j.1];intro e d;have h1:=hg e d;rw[h.2 e d,(f.2 e d).1] at h1;rw[j.2 e d,(i.2 e d).1]
 have z:g5 p e<=g5 (p++q) e:=by
  clear h1 h j f i y hg o m s v;induction p with
  | nil=>simp[g5]
  | cons w ws ih=>simp only[cb,g5];exact Nat.add_le_add_left ih _
 omega
lemma W8 {M K:ℕ}{d:W (ℕ×ℕ)}{lanes:W (ℕ×ℕ)}{c3:W ℕ}(o0:K<=15) (h3:∀ p ∈ lanes,1<=p.2/\p.2<=16+K):∀ (s c l2:W F),l2.Sublist s->((c.reverse++s).map F.tt).Nodup->(∀ w ∈ c.reverse++s,d4 M d lanes w)->A5 M c3 (c.reverse++l2)=true->u8 (2^d.length - 1) (g8 lanes.length) (i6 K lanes) K (c.reverse++l2)=true->(⟨0,i6 K lanes - f3 (c.reverse++l2),c.reverse++l2⟩:g6) ∈ H9 (2^d.length - 1) (g8 lanes.length) K c3 M s (K1 true s) c.length (i6 K lanes - f3 c.reverse) (C true c.reverse) c:=by
 intro s;induction s with
 | nil =>
  intro c l2 z _ t _ v;cases z;simp only[AE] at t v ⊢;unfold u8 at v;simp only[af,cc,ble_eq,beq_eq,g7] at v;obtain ⟨⟨⟨⟨p0,p2⟩,hgd⟩,l⟩,m0⟩:=v
  have c1:(!c.isEmpty)=true:=by
   cases c with
   | nil=>simp at p0
   | cons _ _=>rfl
  have l1:C true c.reverse=2^d.length - 1:=by
   cases e:c.length.beq (K+1)
   . simp[e] at l;exact l
   . simp[e] at l;exact Ep t l
  unfold H9
  have h0:(!c.isEmpty&&beq (C true c.reverse) (2^d.length - 1))=true:=by
   simp[c1,l1]
  have e4:AA
    (AA true (h8 (2^d.length - 1) c.reverse) (beq c.length K))
    (beq (C false c.reverse) (2^d.length - 1))
    (beq c.length (K+1))=true:=by
   cases h1:c.length.beq (K+1)
   . simp only[k5];cases h2:c.length.beq K
     . rfl
     . simp only[↓reduceIte];have m1:c.length=K:=beq_eq.mp h2;simp[m1] at m0;exact m0
   . simp[h1] at l;exact beq_eq.mpr l
  rw[h0]
  change (⟨0,i6 K lanes - f3 c.reverse,c.reverse⟩:g6) ∈
   AA (motive:=fun _=>W g6) [] [⟨0,i6 K lanes - f3 c.reverse,c.reverse⟩]
    (AA
     (AA true (h8 (2^d.length - 1) c.reverse) (beq c.length K))
     (beq (C false c.reverse) (2^d.length - 1))
     (beq c.length (K+1)))
  rw[e4];exact List.mem_singleton_self _
 | cons w s ih =>
  intro c l2 z e3 t b2 v;have g:∀ x ∈ c.reverse,d4 M d lanes x:=fun x hx=>t x (List.mem_append_left _ hx);have k0:d4 M d lanes w:=t w (BH _ (List.mem_cons_self));have i:∀ x ∈ s,d4 M d lanes x:=fun x hx=>t x (BH _ (ca _ hx))
  have k1:∀ x ∈ c.reverse++l2,d4 M d lanes x:=fun x hx=>by
   rcases bg.mp hx with ha| hl
   . exact g x ha
   . exact t x (BH _ (z.subset hl))
  have h:=v;unfold u8 at h;simp only[af,cc,ble_eq,beq_eq,g7] at h
  have m:C true (c.reverse++l2)=2^d.length - 1:=by
   have l:=h.1.2;cases e:(c.length+l2.length).beq (K+1)
   . simp[e] at l;exact l
   . simp[e] at l;exact Ep k1 l
  rw[Qv true (w::s)];unfold H9;simp only[bg];cases z with
  | cons _ hsub' =>
   left
   have a1:c3.any (fun r=>beq (land r M) w.tt)=false:=by
    cases e1:c3.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,k2,k3⟩:=bp.mp e1;have f:=bk.mp b2 r k2;rw[bl] at f;have d2:land r M=w.tt:=beq_eq.mp k3;rw[d2] at f;rw[AL,List.nodup_append] at e3;obtain ⟨p1,h4,l0⟩:=e3;rw[bq,az] at h4;rw[AL,bg] at f;rcases f with b1| c2
      . exact l0 w.tt b1 w.tt (List.mem_cons_self) rfl
      . exact h4.1 ((List.Sublist.map F.tt hsub').subset c2)
   have j:lor (C true c.reverse) (C true s)=2^d.length - 1 :=
    Ee hsub' g i m
   simp only[a1,j,CD]
   have hnd':((c.reverse++s).map F.tt).Nodup:=by
    have a0:(c.reverse++s).Sublist (c.reverse++(w::s)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w s)
    exact e3.sublist (a0.map F.tt)
   have hwf':∀ x ∈ c.reverse++s,d4 M d lanes x:=fun x hx=>by
    rcases bg.mp hx with ha| o1
    . exact g x ha
    . exact i x o1
   exact ih c l2 hsub' hnd' hwf' b2 v
  | cons_cons _ hsub' =>
   rename_i d1
   right
   have y:ble (succ c.length) (K+1)=true:=by
    apply ble_eq.mpr;have hl:=h.1.1.1.2;simp only[length_append,List.length_reverse,aF] at hl;omega
   have q:(w::c).reverse++d1=c.reverse++(w::d1):=by simp
   have d3:f3 (w::c).reverse=f3 c.reverse+w.c:=by
    rw[ay,Qy];change f3 c.reverse+(w.c+0)=_;omega
   have e2:sub (i6 K lanes - f3 c.reverse) w.c =
     i6 K lanes - f3 (w::c).reverse:=by
    rw[d3];exact Nat.sub_sub _ _ _
   have o:∀ x ∈ (w::c).reverse,d4 M d lanes x:=fun x hx=>by
    rw[ay,bg,BU] at hx;rcases hx with ha| rfl
    . exact g x ha
    . exact k0
   have hwf_l2':∀ x ∈ d1,d4 M d lanes x:=fun x hx=>i x (hsub'.subset hx)
   have a2:(i6 K lanes - f3 (w::c).reverse)&&&g8 lanes.length =
     g8 lanes.length:=by
    apply Ok o0 h3 o hwf_l2'
    . rw[q];exact h.1.1.1.2
    . rw[q];exact h.1.1.2
   have b0:lor (C true c.reverse) w.s1=C true (w::c).reverse:=by
    rw[ay,v6];change (C true c.reverse)|||w.s1=(C true c.reverse)|||(w.s1|||0);simp
   have j:lor (C true (w::c).reverse) (C true s)=2^d.length - 1:=by
    apply Ee hsub' o i;rw[q];exact m
   simp only[y,k5,↓reduceIte,Do,e2,g7,a2,CD,b0,j]
   have hnd':(((w::c).reverse++s).map F.tt).Nodup:=by
    simpa[ay,ax] using e3
   have hwf':∀ x ∈ (w::c).reverse++s,d4 M d lanes x:=by
    simpa[ay,ax] using t
   have l3:=ih (w::c) d1 hsub' hnd' hwf' (by rw[q];exact b2) (by rw[q];exact v);simpa[q] using l3
lemma Pk {M d a2 c2 j f K:ℕ}{c:W (ℕ×ℕ)}{m:W F}{A k2:W ℕ}(b2:D9 M d a2 c2 j f K c m A=true) (hL:∀ p ∈ c,x8 p.1 A (p.2 - 1)) (k1:(n6 c2 j f K k2 M m).all (fun s=>!d6 M d a2 c2 j K true s.ls s.pz s.ws)=true):c4 M A K k2:=by
 have m1:=b2;unfold D9 at b2
 simp only[af,cc,beq_eq,ble_eq,g7,q1,
  decide_eq_true_eq,bk,ad,bl] at b2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨r0,l1⟩,l3⟩,l2⟩,h4⟩,d3⟩,r⟩,t⟩,p2⟩,v⟩,
  k⟩,x⟩,hcov_inpw⟩,n⟩:=b2
 have s0:d≠0:=fun he=>by simp[he] at l3
 have r2:d≠M:=fun he=>by simp[he] at l2
 let a1:=o4 M d (AF i2)
 have h3:∀ pq ∈ a1,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=Q8 M d (AF i2)
 have o:∀ p ∈ c,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ i1 (d9 p.1) (e8 p.1) (d&&&p.1) (p.2 - 1) 1 (h9 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨b0,p0⟩,o1⟩,s1⟩,_⟩:=v p hp
  have q:d&&&p.1=f8&&&p.1:=by
   rw[l1,be,bf M p.1,b0]
  refine ⟨b0,?_,?_,s1,?_⟩
  . rw[q];intro he;simp[he] at p0
  . rw[q];intro he;simp[he] at o1
  . rw[q];exact hL p hp
 have h:∀ p ∈ c,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have y:∀ w ∈ m,d4 M a1 c w:=fun w hw=>M7 (x w hw);apply Gh m1 hL;intro l hl zs e3 d2;obtain ⟨a0,e2⟩:=bs.mp hl;have i:l.Sublist m:=rc.mp a0;obtain ⟨e4,m0⟩:=af _ _ ▸ e2
 have c1:(⟨0,f - f3 l,l⟩:g6) ∈ n6 c2 j f K k2 M m:=by
  unfold n6;rw[d3,r,t]
  have h1:=W8 p2 h m [] l i
   (by simpa using k) (by simpa using y)
   (by simpa using e4) (by simpa[d3,r,t] using m0)
  simpa[f3,C] using h1
 have c3:∀ w ∈ l,d4 M a1 c w:=fun w hw=>y w (i.subset hw);have e1:(l.map F.tt).Nodup:=k.sublist (i.map F.tt);have htr':=l5 d2
 have p1:l.length<=K+1:=by
  have:=m9 htr';rw[br e1,bt] at this;omega
 have o0:=L4 K c (by omega)
  (fun p hp=>⟨(h p hp).1,by have:=(h p hp).2;omega⟩)
 have d1:=I0 c3 (by omega)
 have z:=l4 c.length (i6 K c) (f3 l) o0.1 d1.1 (fun g e=>by
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cn,co e];exact bu e
  have:=h _ b1;rw[o0.2 g e,(d1.2 g e).1];have:=(d1.2 g e).2;omega)
 have k0:m6 (fun t2=>h9 t2 A) c K 1 (f - f3 l) l:=by
  rw[t];refine ⟨z.1,fun g e=>?_⟩
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cn,co e];exact bu e
  have s2:=o _ b1;have hlb:=h _ b1;rw[z.2 g e,o0.2 g e,(d1.2 g e).1];have hsl:=(d1.2 g e).2;refine ⟨by omega,0,0,h9 (c.getD g (0,0)).1 A,by omega,cv _,?_,by omega⟩;intro w hw;obtain ⟨u,k3,l0⟩:=ar.mp (n w (i.subset hw))
  have r1:w.tt&&&(c.getD g (0,0)).1=u&&&(c.getD g (0,0)).1:=by
   rw[<- l0,be,bf M _,s2.1]
  rw[r1];by_cases h0:u&&&(c.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(c.getD g (0,0)).1=(c.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (ba.mpr ⟨au.mpr (ar.mpr ⟨u,k3,rfl⟩),h0,h1⟩))
 have h1:=Fr (avM_fn:=fun t2=>h9 t2 A) s0 r2 h3 o K true 0
  (f - f3 l) zs l e1 c3 k0 d2 e3
 rw[<- h4,<- d3,<- r] at h1;have h2:=bk.mp k1 ⟨0,f - f3 l,l⟩ c1;change !d6 M d a2 c2 j K true 0 (f - f3 l) l=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma Fm {M c f i e g K:ℕ}{d:W (ℕ×ℕ)}{A j:W ℕ}(l:E0 M c f i e g K d=true) (m:∀ p ∈ d,x8 p.1 A (p.2 - 1)) (h:(n6 i e g K j M (p7 M c d A)).all (fun s=>!d6 M c f i e K true s.ls s.pz s.ws)=true):c4 M A K j :=
 Pk (Gb l) m h
abbrev yK (cell target ngoal m60 guard k:ℕ)(s:g6):Y :=
 !d6 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev jZ (cell target ngoal m60 guard k:ℕ)(q:Y×g6):Y :=
 !d6 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
lemma Qr {K v t:ℕ}{g:W ℕ}(b0:E0 Q f8 t v 0 0 K []=true) (y:k7.all (fun x=>(land x Q==x)&&(x != 0)&&(x != Q))=true) (a2:(n6 v 0 0 K [] Q (p7 Q f8 [] k7)).all (fun s=>g.any (fun m=>s.ws.map F.tt==u m))=true) (a1:∀ m ∈ g,c4 Q (u m) K (u m)):R5 Q K:=by
 have c:=Gb (A:=k7) b0;have a0:=c;unfold D9 at c
 simp only[af,cc,beq_eq,ble_eq,g7,q1,
  decide_eq_true_eq,bk,ad,bl] at c
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,b2⟩,c1⟩,b1⟩,_⟩,
  n⟩,k⟩,_⟩,_⟩:=c
 let r:=o4 Q f8 (AF i2)
 have i:∀ w ∈ p7 Q f8 [] k7,d4 Q r [] w :=
  fun w hw=>M7 (k w hw)
 apply Pa;apply Ed;apply Gh a0 e6;intro l hl zs hz hp;obtain ⟨d,j⟩:=bs.mp hl;have p:l.Sublist (p7 Q f8 [] k7):=rc.mp d;obtain ⟨o,z⟩:=af _ _ ▸ j
 have f:(⟨0,0 - f3 l,l⟩:g6) ∈
   n6 v 0 0 K [] Q (p7 Q f8 [] k7):=by
  unfold n6
  have h1:=W8 (lanes:=[]) b1 (fun _ h=>by cases h)
   (p7 Q f8 [] k7) [] l p
   (by simpa using n) (by simpa using i)
   (by simpa using o) (by simpa[q,g8,i6] using z)
  rw[q];simpa[f3,C,g8,i6] using h1
 have h:=bk.mp a2 ⟨0,0 - f3 l,l⟩ f;obtain ⟨m,hm,he⟩:=bp.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact Oc y (a1 m hm) zs hz hp
lemma Pg:k7.all (fun x=>(Nat.land x Q==x)&&(x != 0)&&(x != Q))=true:=by decide +kernel
def c8 (Q M:Nat)(A:W Nat)(k:Nat):=¬ i1 (d9 M) (e8 M) (Q&&&M) k 1 (h9 M A)
def I1 (M d:ℕ)(f:W (ℕ×ℕ)) (A:W ℕ):W F :=
 let e:=o4 M d (AF 42)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (q8 raw []).map (G4 e f)
lemma Gy (r:Nat):((2^42-1:Nat)).testBit r=decide (r < 42):=ap 42 r
def F9 (Q:Nat)(M d h k i j K:ℕ)(e:W (ℕ×ℕ)) (f:W F)
  (A:W ℕ):Y :=
 let g:=o4 M d (AF 42)
 beq (land M (2^42-1)) M &&
 beq d (land Q M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (g8 e.length) &&
 beq j (i6 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land Q p.1) 0&&!beq (land Q p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map F.tt).Nodup &&
 f.all (G0 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map F.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def Mz (Q:Nat)(M:ℕ)(A:W ℕ)(K:ℕ)(d:W ℕ):Prop:=∀ (zs:W ℕ)(S:P ℕ),zs.length<=K->S ⊆ h9 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ j4 (d9 M) (e8 M) (Q&&&M) 1 0 zs S
lemma Py {Q:Nat}{M c p0 k1 m o K:ℕ}{d:W (ℕ×ℕ)}{z:W F}{A k0:W ℕ}(h2:F9 Q M c p0 k1 m o K d z A=true) (hL:∀ p ∈ d,c8 Q p.1 A (p.2 - 1)) (m1:∀ l ∈ z.sublists.filter (fun l=>A5 M k0 l&&u8 k1 m o K l),∀ zs:W ℕ,zs.length<=K->¬ j4 (d9 M) (e8 M) c 1 0 zs (l.map F.tt).toFinset):Mz Q M A K k0:=by
 unfold F9 at h2
 simp only[af,cc,beq_eq,ble_eq,g7,q1,
  decide_eq_true_eq,bk,ad,bl] at h2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c3,j⟩,r1⟩,r0⟩,x1⟩,o1⟩,l2⟩,l3⟩,hK15⟩,d1⟩,
  zc⟩,zb⟩,c1⟩,za⟩:=h2
 have z1:c≠0:=fun he=>by simp[he] at r1
 have z0:c≠M:=fun he=>by simp[he] at r0
 let g:=o4 M c (AF 42)
 have v:∀ pq ∈ g,M.testBit pq.1=true/\c.testBit pq.1=true /\
   M.testBit pq.2=true/\c.testBit pq.2=false:=Q8 M c (AF 42)
 have a1:∀ p ∈ d,p.1&&&M=p.1/\c&&&p.1≠0/\c&&&p.1≠p.1 /\
   1<=p.2/\¬ i1 (d9 p.1) (e8 p.1) (c&&&p.1) (p.2 - 1) 1 (h9 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨c2,u2⟩,u1⟩,s0⟩,_⟩:=d1 p hp
  have a2:c&&&p.1=Q&&&p.1:=by
   rw[j,be,bf M p.1,c2]
  refine ⟨c2,?_,?_,s0,?_⟩
  . rw[a2];intro he;simp[he] at u2
  . rw[a2];intro he;simp[he] at u1
  . rw[a2];exact hL p hp
 have y:∀ p ∈ d,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=d1 p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t m0 u3 o0;rw[<- j] at o0;let l:=z.filter (fun w=>decide (w.tt ∈ S));have l0:l ∈ z.sublists:=rc.mpr BB
 have b0:(l.map F.tt).Nodup:=by
  have r2:(l.map F.tt).Sublist (z.map F.tt):=List.Sublist.map F.tt BB;exact zc.sublist r2
 have i:∀ w ∈ l,d4 M g d w:=fun w hw =>
  M7 (zb w (bs.mp hw).1)
 have e4:(l.map F.tt).toFinset=S:=by
  ext x;simp only[l,au,ar,bs,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,y1⟩,rfl⟩;exact y1
  . intro t3;have d2:=m0 t3;simp only[h9,ba,au,ar] at d2;rcases d2 with ⟨⟨u,b2,rfl⟩,x3,x2⟩;rcases c1 u b2 with (h0| h1)| s
    . exact absurd h0 x3
    . exact absurd h1 x2
    . obtain ⟨w,p1,d3⟩:=ar.mp s;exact ⟨w,⟨p1,d3.symm ▸ t3⟩,d3⟩
 have hpor':j4 (d9 M) (e8 M) c 1 0 zs (l.map F.tt).toFinset:=e4 ▸ o0;have htr':=l5 hpor'
 have h3:l.length<=K+1:=by
  have:=m9 htr';rw[br b0,bt] at this;omega
 have t2:=L4 K d (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have e2:=I0 i (by omega)
 have b1:=l4 d.length (i6 K d) (f3 l) t2.1 e2.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cn,co e];exact bu e
  have:=y _ s;rw[t2.2 f e,(e2.2 f e).1];have:=(e2.2 f e).2;omega)
 have l1:m6 (fun M'=>h9 M' A) d K 1 (o - f3 l) l:=by
  rw[l3];refine ⟨b1.1,fun f e=>?_⟩
  have s:d.getD f (0,0) ∈ d:=by
   rw[cn,co e];exact bu e
  have zj:=a1 _ s;have hlb:=y _ s;rw[b1.2 f e,t2.2 f e,(e2.2 f e).1];have hsl:=(e2.2 f e).2;refine ⟨by omega,0,0,h9 (d.getD f (0,0)).1 A,by omega,cv _,?_,by omega⟩;intro w hw;have e1:w ∈ z:=(bs.mp hw).1;obtain ⟨u,b2,p2⟩:=ar.mp (za w e1)
  have x4:w.tt&&&(d.getD f (0,0)).1=u&&&(d.getD f (0,0)).1:=by
   rw[<- p2,be,bf M _,zj.1]
  rw[x4];by_cases h0:u&&&(d.getD f (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD f (0,0)).1=(d.getD f (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (ba.mpr ⟨au.mpr (ar.mpr ⟨u,b2,rfl⟩),h0,h1⟩))
 have s2:(o - f3 l)&&&m=m:=by
  rw[l2];exact G8 (avM_fn:=fun M'=>h9 M' A) a1 b0 i l1 htr' t
 have zi:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=L7 v i htr';rw[hl,C2] at h1
    have k3:0 < g.length:=by
     have v2:∃ b < 42,M.testBit b=true/\c.testBit b=true:=by
      by_contra k;push Not at k;apply z1;apply ao;intro b;rw[ch];by_cases h4:b < 42
      . by_cases a0:M.testBit b=true
        . exact cw.mpr (k b h4 a0)
        . have s1:M.testBit b=false:=cw.mpr a0;rw[j,al,s1,bh]
      . have a0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) c3;rw[al,Gy] at this;simp[h4] at this;exact this
        rw[j,al,a0,bh]
     have w0:∃ b < 42,M.testBit b=true/\c.testBit b=false:=by
      by_contra k;push Not at k;apply z0;apply ao;intro b;by_cases h4:b < 42
      . by_cases a0:M.testBit b=true
        . have y2:c.testBit b=true:=by
           cases h:c.testBit b
           . exact absurd h (k b h4 a0)
           . rfl
          rw[y2,a0]
        . have s1:M.testBit b=false:=cw.mpr a0;rw[j,al,s1,bh]
      . have a0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) c3;rw[al,Gy] at this;simp[h4] at this;exact this
        rw[j,al,a0,bh]
     obtain ⟨p,s0,zg,zf⟩:=v2;obtain ⟨q,ze,zd,z2⟩:=w0
     have s:(p,q) ∈ g:=by
      simp only[g,Y0,M9,BI,ar,bs,rg,
       af,cc]
      exact ⟨p,⟨s0,zg,zf⟩,q,⟨ze,zd,z2⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^g.length:=Nat.one_lt_pow (Nat.ne_of_gt k3) (by decide);omega
  . rfl
 have zh:u8 k1 m o K l=true:=by
  unfold u8;simp only[zi,ah,ai,af,ble_eq,beq_eq,g7];refine ⟨⟨⟨h3,s2⟩,?_⟩,?_⟩
  . rw[o1];cases w1:beq l.length (K+1)
    . simp only[ah];exact L7 v i htr'
    . simp only[ag];exact G7 v b0 i htr' t (beq_eq.mp w1)
  . split_ifs with h
    . rw[o1];exact X4 v b0 i htr' t h
    . rfl
 have k2:A5 M k0 l=true:=by
  simp only[A5,bk,g7,bl];intro r hr;have v1:=u3 r hr;rw[<- e4] at v1;exact au.mp v1
 have e3:l ∈ z.sublists.filter (fun l=>A5 M k0 l&&u8 k1 m o K l) :=
  bs.mpr ⟨l0,by simp[k2,zh]⟩
 exact m1 l e3 zs t hpor'
lemma wK {Q:Nat}{M d a2 c2 j f K:ℕ}{c:W (ℕ×ℕ)}{m:W F}{A k2:W ℕ}(b2:F9 Q M d a2 c2 j f K c m A=true) (hL:∀ p ∈ c,c8 Q p.1 A (p.2 - 1)) (k1:(n6 c2 j f K k2 M m).all (fun s=>!d6 M d a2 c2 j K true s.ls s.pz s.ws)=true):Mz Q M A K k2:=by
 have m1:=b2;unfold F9 at b2
 simp only[af,cc,beq_eq,ble_eq,g7,q1,
  decide_eq_true_eq,bk,ad,bl] at b2
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨r0,l1⟩,l3⟩,l2⟩,h4⟩,d3⟩,r⟩,t⟩,p2⟩,v⟩,
  k⟩,x⟩,hcov_inpw⟩,n⟩:=b2
 have s0:d≠0:=fun he=>by simp[he] at l3
 have r2:d≠M:=fun he=>by simp[he] at l2
 let a1:=o4 M d (AF 42)
 have h3:∀ pq ∈ a1,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=Q8 M d (AF 42)
 have o:∀ p ∈ c,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ i1 (d9 p.1) (e8 p.1) (d&&&p.1) (p.2 - 1) 1 (h9 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨b0,p0⟩,o1⟩,s1⟩,_⟩:=v p hp
  have q:d&&&p.1=Q&&&p.1:=by
   rw[l1,be,bf M p.1,b0]
  refine ⟨b0,?_,?_,s1,?_⟩
  . rw[q];intro he;simp[he] at p0
  . rw[q];intro he;simp[he] at o1
  . rw[q];exact hL p hp
 have h:∀ p ∈ c,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have y:∀ w ∈ m,d4 M a1 c w:=fun w hw=>M7 (x w hw);apply Py m1 hL;intro l hl zs e3 d2;obtain ⟨a0,e2⟩:=bs.mp hl;have i:l.Sublist m:=rc.mp a0;obtain ⟨e4,m0⟩:=af _ _ ▸ e2
 have c1:(⟨0,f - f3 l,l⟩:g6) ∈ n6 c2 j f K k2 M m:=by
  unfold n6;rw[d3,r,t]
  have h1:=W8 p2 h m [] l i
   (by simpa using k) (by simpa using y)
   (by simpa using e4) (by simpa[d3,r,t] using m0)
  simpa[f3,C] using h1
 have c3:∀ w ∈ l,d4 M a1 c w:=fun w hw=>y w (i.subset hw);have e1:(l.map F.tt).Nodup:=k.sublist (i.map F.tt);have htr':=l5 d2
 have p1:l.length<=K+1:=by
  have:=m9 htr';rw[br e1,bt] at this;omega
 have o0:=L4 K c (by omega)
  (fun p hp=>⟨(h p hp).1,by have:=(h p hp).2;omega⟩)
 have d1:=I0 c3 (by omega)
 have z:=l4 c.length (i6 K c) (f3 l) o0.1 d1.1 (fun g e=>by
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cn,co e];exact bu e
  have:=h _ b1;rw[o0.2 g e,(d1.2 g e).1];have:=(d1.2 g e).2;omega)
 have k0:m6 (fun t2=>h9 t2 A) c K 1 (f - f3 l) l:=by
  rw[t];refine ⟨z.1,fun g e=>?_⟩
  have b1:c.getD g (0,0) ∈ c:=by
   rw[cn,co e];exact bu e
  have s2:=o _ b1;have hlb:=h _ b1;rw[z.2 g e,o0.2 g e,(d1.2 g e).1];have hsl:=(d1.2 g e).2;refine ⟨by omega,0,0,h9 (c.getD g (0,0)).1 A,by omega,cv _,?_,by omega⟩;intro w hw;obtain ⟨u,k3,l0⟩:=ar.mp (n w (i.subset hw))
  have r1:w.tt&&&(c.getD g (0,0)).1=u&&&(c.getD g (0,0)).1:=by
   rw[<- l0,be,bf M _,s2.1]
  rw[r1];by_cases h0:u&&&(c.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(c.getD g (0,0)).1=(c.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (ba.mpr ⟨au.mpr (ar.mpr ⟨u,k3,rfl⟩),h0,h1⟩))
 have h1:=Fr (avM_fn:=fun t2=>h9 t2 A) s0 r2 h3 o K true 0
  (f - f3 l) zs l e1 c3 k0 d2 e3
 rw[<- h4,<- d3,<- r] at h1;have h2:=bk.mp k1 ⟨0,f - f3 l,l⟩ c1;change !d6 M d a2 c2 j K true 0 (f - f3 l) l=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma Na {M T ng d gd bi k:Nat}{A:W Nat}{ds:W (Nat×Nat)}
 (h:F9 T M T ng d gd bi k ds (I1 M T ds A) A=true)
 (hs:∀ p ∈ ds,c8 T p.1 A (p.2-1))
 (hd:(n6 d gd bi k [] M (I1 M T ds A)).all
 (fun s=>!d6 M T ng d gd k true s.ls s.pz s.ws)=true):c8 T M A k:=by
 have e:=wK h hs hd;intro hb;obtain ⟨zs,hl,S,hS,f⟩:=Fp hb;exact e zs S hl hS (fun _ hh=>nomatch hh) f
lemma Ro {M E z:Nat}{A:P Nat}
  (sub:M&&&E=M) (b:Y)
  (h:V5 (d9 M) (e8 M) b A z) (f:Nat->Nat)
  (agree:∀ x ∈ A,f x&&&M=x) :
  ∃ w,w&&&M=z/\V5 (d9 E) (e8 E) b (A.image f) w:=by
 have nonflat (w:Nat)(hw:w&&&M=z) (hz:z≠0/\z≠M):w≠0/\w≠E:=by
  constructor
  . rintro rfl;simp at hw;exact hz.1 hw.symm
  . rintro rfl;rw[bf,sub] at hw;exact hz.2 hw.symm
 cases b with
|false =>
  obtain ⟨x,y,i,rfl,g⟩:=h;have d:=agree x (by simp);have e:=agree y (by simp);have ne:f x≠f y:=by intro eq;rw[eq,e] at d;exact i d.symm
  have hp:=ba.mp g;rcases aN.mp hp.1 with h0| h1
  . have eq:(f x&&&f y)&&&M=z:=by rw[y4,d,e,h0]
    exact ⟨_,eq,f x,f y,ne,by simp,ba.mpr ⟨by simp,nonflat _ eq hp.2⟩⟩
  . have eq:(f x|||f y)&&&M=z:=by rw[C0,d,e,bb.mp h1]
    exact ⟨_,eq,f x,f y,ne,by simp,ba.mpr ⟨by simp,nonflat _ eq hp.2⟩⟩
|true =>
  obtain ⟨x,rfl,hx⟩:=h;have hz:=ba.mp hx;have eq:(E^^^f x)&&&M=z:=by rw[H4 sub,agree x (by simp),bb.mp hz.1]
  exact ⟨_,eq,f x,by simp,ba.mpr ⟨by simp,nonflat _ eq hz.2⟩⟩
lemma Gw {M E z:Nat}{S S':P Nat}{b:Y}
  (sub:M&&&E=M) (h:n1 (d9 M) (e8 M) b S z S')
  (f:Nat->Nat)(agree:∀ x ∈ S,f x&&&M=x) :
  ∃ (w:Nat)(g:Nat->Nat),(∀ x ∈ S',g x&&&M=x) /\
   n1 (d9 E) (e8 E) b (S.image f) w (S'.image g):=by
 obtain ⟨a,r,hg,fresh,eq,rfl⟩:=h;have ra:r ⊆ S:=by rw[eq];exact cj
 obtain ⟨w,split,hw⟩:=Ro sub b hg f (fun x hx=>agree x (eq ▸ bo _ hx))
 have hn:w ∉ S.image f:=by
  intro h;obtain ⟨x,hx,he⟩:=Finset.mem_image.mp h;have old:=agree x hx;rw[he,split] at old;exact fresh (old.symm ▸ hx)
 let g:=fun x=>if x=z then w else f x;have gz:g z=w:=by simp[g]
 have gr:∀ x ∈ r,g x=f x:=by
  intro x hx;have ne:x≠z:=fun h=>fresh (h ▸ ra hx);simp[g,ne]
 refine ⟨w,g,?_,a.image f,r.image f,hw,hn,?_,?_⟩
 . intro x hx;rcases aN.mp hx with rfl| old
   . rw[gz,split]
   . rw[gr _ old,agree _ (ra old)]
 . rw[eq,Finset.image_union]
 . rw[BQ,gz,Finset.image_congr gr]
lemma Ra {M E d:Nat}(sub:M&&&E=M) (zs:W Nat) :
  ∀ nu (S:P Nat)(f:Nat->Nat),
   g2 (d9 M) (e8 M) d nu zs S ->
   (∀ x ∈ S,f x&&&M=x) ->
   ∃ y vs,y&&&M=d/\vs.length=zs.length/\g2 (d9 E) (e8 E) y nu vs (S.image f):=by
 induction zs with
|nil =>
  intro nu S f tr ok;change S={d} at tr;subst S;exact ⟨f d,[],ok d (by simp),rfl,by simp[g2]⟩
|cons z zs ih =>
  intro nu S f tr ok;obtain ⟨S',hb| ⟨hn,hu,h⟩⟩:=tr
  . obtain ⟨w,g,agree,step⟩:=Gw sub hb.1 f ok;obtain ⟨y,vs,hy,e,out⟩:=ih nu S' g hb.2 agree;exact ⟨y,w::vs,hy,by simp[e],S'.image g,inl ⟨step,out⟩⟩
  . obtain ⟨w,g,agree,step⟩:=Gw sub hu f ok;obtain ⟨y,vs,hy,e,out⟩:=ih (nu-1) S' g h agree;exact ⟨y,w::vs,hy,by simp[e],S'.image g,inr ⟨hn,step,out⟩⟩
def w9 (d:Nat):Nat:=2^(36+d)-1
def B1 (j:Nat):Nat:=f8+68719476736*j
lemma Rn (d y:Nat)(hy:y&&&Q=f8) :
  ∃ j<2^d,y&&&w9 d=B1 j:=by
 change y&&&(2^36-1)=f8 at hy;rw[AO] at hy;change y % 68719476736=f8 at hy;unfold w9 B1;rw[AO,Nat.pow_add];change ∃ j<2^d,y%(68719476736*2^d)=f8+68719476736*j;have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right 68719476736 (2^d))
 have hb:y%(68719476736*2^d)<68719476736*2^d :=
  Nat.mod_lt y (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
 let z:=y % (68719476736*2^d);refine ⟨z/68719476736,?_,?_⟩
 . exact (Nat.div_lt_iff_lt_mul (by decide:0<68719476736)).2 (cg 68719476736 (2^d) ▸ hb)
 . have h:z%68719476736=f8:=hm.trans hy;rw[<- h];exact (Nat.mod_add_div z 68719476736).symm
def T7 (d j K:Nat)(U':W Nat):Prop :=
 ∀ y zs,y&&&w9 d=B1 j->zs.length<=K ->
  ¬g2 (d9 (w9 d)) (e8 (w9 d)) y 1 zs U'.toFinset
def Ah (d j K m k:Nat)(U':W Nat):Y :=
 (m&&&w9 d==m)&&(B1 j&&&m != 0)&&(B1 j&&&m != m) &&
 decide (K<=k+(U'.toFinset.filter (fun w=>f9 m w=true)).card)
lemma Pz {d j K m k:Nat}{U':W Nat}
  (ok:Ah d j K m k U'=true) (h:c8 (B1 j) m U' k) :
  T7 d j K U':=by
 simp only[Ah,af,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at ok;obtain ⟨⟨⟨sub,hn⟩,hf⟩,cost⟩:=ok;intro y zs hy hl tr;have hp:y&&&m=B1 j&&&m:=by rw[<-hy,be,bf (w9 d),sub]
 have inv:∀ x ∈ U'.toFinset,g9 m (h9 m U') (x&&&m):=by
  intro x hx
  by_cases h0:x&&&m=0
  . exact inl h0
  by_cases h1:x&&&m=m
  . exact inr (inl h1)
  exact inr (inr (ba.mpr
   ⟨au.mpr (ar.mpr ⟨x,au.mp hx,rfl⟩),h0,h1⟩))
 obtain ⟨n,len,proof⟩:=Eh sub (by rw[hp];exact hn) (by rw[hp];exact hf) zs 1 _ _ tr inv;rw[hp] at proof;exact h (R1 proof (by omega) (le_refl 1))
abbrev Ai:=Nat×Nat×Nat
def Rb (d K:Nat)(U':W Nat)(b:Ai):Y :=
 (b.1&&&w9 d==b.1)&&(b.2.1 != 0)&&(b.2.1 != b.1) &&
 decide (K <= b.2.2+(U'.toFinset.filter (fun w=>f9 b.1 w=true)).card)
def Gv (d K:Nat)(U':W Nat)(L:W Ai):Y :=
 L.all (Rb d K U') &&
  (AF (2^d)).all (fun j=>L.any (fun b=>B1 j&&&b.1==b.2.1))
lemma r {d K:Nat}{U':W Nat}{L:W Ai}
  (ok:Gv d K U' L=true)
  (proofs:∀ b ∈ L,c8 b.2.1 b.1 U' b.2.2) :
  ∀ j ∈ AF (2^d),T7 d j K U':=by
 simp only[Gv,af,bk,bp,beq_iff_eq] at ok;intro j hj;obtain ⟨b,hb,eq⟩:=ok.2 j hj;apply Pz (m:=b.1) (k:=b.2.2)
 . unfold Ah;rw[eq];exact ok.1 b hb
 . have masked:b.2.1&&&b.1=B1 j&&&b.1:=by rw[<- eq,be,ce]
   simpa only[c8,masked] using proofs b hb
lemma Qp (a d K:Nat)(U':W Nat)(f:Nat->Nat)
  (sub:Q&&&w9 d=Q)
  (ok:(u a).all (fun w=>f (w&&&Q)&&&Q==w&&&Q)=true)
  (eq:(h9 Q (u a)).image f=U'.toFinset)
  (all:∀ j ∈ AF (2^d),T7 d j K U'):c4 Q (u a) K (u a):=by
 intro zs S hl hs e tr
 have es:S=h9 Q (u a):=by
  apply Finset.Subset.antisymm hs;intro x hx;simp only[h9,ba,au,ar] at hx;obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=hx;exact e w hw
 have agree:∀ x ∈ S,f x&&&Q=x:=by
  intro x hx;have vv:=hs hx;simp only[h9,ba,au,ar] at vv;obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=vv;exact beq_iff_eq.mp (bk.mp ok w hw)
 have h:=l5 tr;rw[Fw.2.2] at h;obtain ⟨y,vs,hy,hv,tr'⟩:=Ra sub zs 1 S f h agree;obtain ⟨j,hj,out⟩:=Rn d y hy;rw[es,eq] at tr';exact all j (rg.mpr hj) y vs out (by omega) tr'
def Bz:Nat->Nat->W (Nat×Nat)
| 0,_=>[]
| n+1,p =>
 let d:=p % 4096
 if d==0 then [] else ((d-1)/64,(d-1)%64)::Bz n (p/4096)
def P5 (code M M' T T':Nat)(A A':W Nat):Y :=
 let f:=j7 (Bz 64 code)
 f M==M'&&f (T&&&M)==(T'&&&M') &&
  (V6 M A).all (fun w=>(V6 M' A').contains (f w))
lemma q1l (code:Nat){M M' T T' k:Nat}{A A':W Nat}
  (ok:P5 code M M' T T' A A'=true)
  (h:c8 T' M' A' k):c8 T M A k:=by
 unfold P5 at ok;dsimp only at ok;simp only[af,beq_iff_eq,bk,bl] at ok;obtain ⟨⟨hm,ht⟩,coverage⟩:=ok;intro b;have on:=Er (Bz 64 code) M (T&&&M) k 1 (h9 M A) b;rw[hm,ht] at on;apply h;apply L9 on;intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Eg.mp (coverage x (Eg.mpr hx))
lemma B (code:Nat){M M' T T' k:Nat}{A A':W Nat}
 (p:c8 T' M' A' k)(ok:P5 code M M' T T' A A'=true:=by decide +kernel):c8 T M A k:=q1l code ok p
lemma E {M T k:Nat}{A:W Nat}(d:Nat)
 (h:F9 T M T (M^^^T) d 0 0 k [] (I1 M T [] A) A=true:=by decide +kernel)
 (hd:(n6 d 0 0 k [] M (I1 M T [] A)).all
 (fun s=>!d6 M T (M^^^T) d 0 k true s.ls s.pz s.ws)=true:=by decide +kernel):c8 T M A k :=
 Na h e6 hd
lemma X {M T k:Nat}{A:W Nat}{ds:W (Nat×Nat)}(d gd bi:Nat)
 (hs:∀ p ∈ ds,c8 T p.1 A (p.2-1))
 (h:F9 T M T (M^^^T) d gd bi k ds (I1 M T ds A) A=true:=by decide +kernel)
 (hd:(n6 d gd bi k [] M (I1 M T ds A)).all
 (fun s=>!d6 M T (M^^^T) d gd k true s.ls s.pz s.ws)=true:=by decide +kernel):c8 T M A k :=
 Na h hs hd
lemma m (a d K:Nat)(U':W Nat)(f:Nat->Nat)
 (all:∀ j ∈ AF (2^d),T7 d j K U')
 (sub:Q&&&w9 d=Q:=by decide +kernel)
 (ok:(u a).all (fun w=>f (w&&&Q)&&&Q==w&&&Q)=true:=by decide +kernel)
 (eq:(h9 Q (u a)).image f=U'.toFinset:=by decide +kernel):c4 Q (u a) K (u a) :=
 Qp a d K U' f sub ok eq all
abbrev J (M a k:Nat):=c8 f8 M (u a) k
abbrev P6 (a:Nat)(ds:W (Nat×Nat)):=∀ p ∈ ds,J p.1 a (p.2-1)
lemma v {a:Nat}:P6 a []:=e6
lemma N {M a k:Nat}{ds:W (Nat×Nat)}(p:J M a k)(q:P6 a ds):P6 a ((M,k+1)::ds) :=
 I (P:=fun x:Nat×Nat=>J x.1 a (x.2-1)) p q
lemma S {M a b k:Nat}(p:J M b k)
 (ok:P5 0 M M f8 f8 (u a) (u b)=true:=by decide +kernel):J M a k :=
 B 0 p ok
lemma k {T a:Nat}{ds:W (Nat×Nat)}(p:P6 a ds)
 (ok:ds.all (fun x=>(T&&&x.1)==(f8&&&x.1))=true:=by decide +kernel) :
 ∀ x ∈ ds,c8 T x.1 (u a) (x.2-1):=by
 intro x hx;have e:=beq_iff_eq.mp (bk.mp ok x hx);simpa only[c8,e] using p x hx
lemma n {M a k:Nat}(p:c8 (f8&&&M) M (u a) k):J M a k:=by
 simpa only[J,c8,be,ce] using p
lemma m4 {M a k:Nat}{e:W Nat}{ds:W (Nat×Nat)}
 (d gd bi:Nat)(p:P6 a ds)
 (ok:E0 M (f8&&&M) (M^^^(f8&&&M)) d gd bi k ds=true:=by decide +kernel)
 (hd:(n6 d gd bi k e M (p7 M (f8&&&M) ds (u a))).all
 (fun s=>!d6 M (f8&&&M) (M^^^(f8&&&M)) d gd k true s.ls s.pz s.ws)=true:=by decide +kernel) :
 c4 M (u a) k e:=Fm ok p hd
lemma k8 (w:ℕ){M K:ℕ}{A d c:W ℕ}
 (g:c4 M d K c)(f:c4 M A K (w::c))
 (e:A.all (fun a=>a==w||d.contains a)=true:=by decide +kernel):c4 M A K c:=q1p w e g f
lemma k9 {M K:ℕ}{A d c:W ℕ}(h:c4 M A K c)
 (e:c.all (fun r=>d.contains r)=true:=by decide +kernel):c4 M A K d:=q1o e h
abbrev G (Q M a k:Nat):=c8 Q M (u a) k
abbrev V9 (Q a:Nat)(ds:W (Nat×Nat)):=∀ p ∈ ds,G Q p.1 a (p.2-1)
lemma L {Q a:Nat}:V9 Q a []:=e6
lemma H {Q M a k:Nat}{ds:W (Nat×Nat)}(p:G Q M a k)(q:V9 Q a ds):V9 Q a ((M,k+1)::ds) :=
 I (P:=fun x:Nat×Nat=>G Q x.1 a (x.2-1)) p q
lemma U {Q M a b k:Nat}(p:G Q M b k)
 (ok:P5 0 M M Q Q (u a) (u b)=true:=by decide +kernel):G Q M a k :=
 B 0 p ok
lemma M {Q T a:Nat}{ds:W (Nat×Nat)}(p:V9 Q a ds)
 (ok:ds.all (fun x=>(T&&&x.1)==(Q&&&x.1))=true:=by decide +kernel) :
 ∀ x ∈ ds,c8 T x.1 (u a) (x.2-1):=by
 intro x hx;have e:=beq_iff_eq.mp (bk.mp ok x hx);simpa only[c8,e] using p x hx
lemma Z {Q M a k:Nat}(p:c8 (Q&&&M) M (u a) k):G Q M a k:=by
 simpa only[G,c8,be,ce] using p
abbrev cx:=u 4094
abbrev cy:=u 4087
abbrev cz:=u 4031
abbrev da:=u 4030
abbrev db:=u 4023
abbrev dc:=u 3966
abbrev dd:=u 3838
abbrev de:=u 3070
abbrev R:=38276358720
abbrev q:=17452565520
abbrev s:=34905131040
abbrev x:=7682456003
abbrev t:=1090785345
abbrev z:=4363141380
abbrev o:=7526124772
abbrev l:=67645734912
abbrev p:=2181570690
abbrev i:=8726282760
abbrev dq:=0x7ffffffffffffffffffffffff
abbrev dr:=0x7fffffffffffffff
abbrev y:=1048575
abbrev h:=3867936373
abbrev g:=1056964608
abbrev dw:=0x3ffffffffffffffffffffffffffff
abbrev j:=16515072
abbrev d:=34359738367
abbrev dz:=0x28188640470358221f0868243a26a45202470c184c3c76df5481cd0417d234764c4c719900679e31e62448c8d845e
abbrev e:=3172806556
abbrev eb:=22251644631
abbrev ec:=0x28188240470358621f0828203a26a05242470c18483c76df54c1cd0417ce34764d4d219978d49e2de8d245e
abbrev ed:=0xffffffffffffffff
abbrev ee:=0x2a312389141d2210a180f39b25f0c784d3d96c15531cd05f7d93416474d319900d78d3192e41648d245e
abbrev ef:=0x89180f2470c184d3df6d95537ce8d2
abbrev eg:=0xfffffffffffffff
abbrev eh:=0x28488640170358221008181238d68d50e84c3c76c75481cc0467e435f6524e479e3194928d8
abbrev ei:=0xfffffffffffffffffffffffff
abbrev ej:=2233928386592
abbrev ek:=0x7fffffffffffff
abbrev el:=59070447095
abbrev em:=0x28488240170358621008180e38d68d5128483c76c754c35f65f4e431949e45e
abbrev en:=2398662340505216616480
abbrev eo:=0x89141d80f39b2470c184d3d96df5531cc0467d235e6644d87993198de45e
abbrev ep:=68719476735
abbrev er:=4730115335
abbrev et:=2356296615
abbrev f:=258048
abbrev ev:=66908686339
abbrev ew:=49610197455
abbrev ex:=0x2a389122180f25f0c184d3c76d95531cd0417c735f6594d32e48d2
abbrev ey:=0x29189120f80f2520c684c3e46de5581ce7ce1a400679230c61e498
abbrev ez:=0xfffffffffffffffffffff
abbrev fa:=0x41d39b3dc1cc0467e435e6524d818c0067a431261e49845e
abbrev fb:=0x2a32212640c684c3d26de5581cc0467e435265e4d819f2e4
abbrev fc:=0x2a31238912210a180f25f0c784d3c16d95531e00607ce1a400c79230661e4982c61528d2
abbrev fd:=4294967295
abbrev fe:=13864508392
abbrev ff:=0x820820820820820820820820820
abbrev fg:=26228113251
abbrev fh:=0x89180f2470c184d3df6d95531cc0467d236465e4d8
abbrev fi:=8521760
abbrev fj:=137438953535
abbrev fk:=21994889619
abbrev fl:=0x8448857838027c18c630f38e6c4705602681643746495514189208
abbrev fm:=0x1cc0467e435265e4d818c0067a431261e498
abbrev fo:=0xca10b14804908c00775a65b84a88b8c97cc8087875d44d544e34f
abbrev fp:=0xc31041451862072482892ca34b38c3cd40e48f4d05115525d3614
abbrev fq:=0x820820820820820
abbrev fs:=55629843648
abbrev ft:=23598349392
abbrev fu:=2266668990464
abbrev fv:=0x4809a14e0d412000834939b45b3d542131a1cc21e2db2582a419e65869c7556d67226144e45225e15575a34a07e282489f
abbrev fw:=0x550941580d611701334f1c96546957586d67176134d57e1
abbrev fx:=0x61c31c79e01a49d19b64a35b7cc0484cb1c969039c81209051121c6e23de8640cc56325274c8c65c572342388510b
abbrev fy:=0x2851038864017045822020958183936965142540c284c3c76d45481c60587e435f64c4e41810137926134922d88de
abbrev fz:=0x7ffffffffffffffffffffff
abbrev ga:=385971671
abbrev gb:=41886314535
abbrev gc:=274877910976
abbrev gf:=138529738817
abbrev gg:=0x7ffffffff
abbrev gh:=0x2a312389d41d2210a181b39b2600c885a3c26ce5541df0477d934164d4d31a400c79e3066124982c61528d245e
abbrev gi:=0x28810888a40c7095872020888043866885012600e03e46e055f1da35e4d919e00c7a43126064922c615e458
abbrev gj:=0x28810888740c70958a20208880138668850424e0cc84d3d26c65521da7d935e4c61990193244a42c615e458
abbrev gk:=0x28710788a40c70958820108780438668750225f0df3e46df5601cd04c7e43526464d219931e4862c615e458
abbrev gl:=0x505708b0d111d1631971d421424e29a2e031d3533973dd41945f49a4d555759b5e165b6dd7627a37e1863
abbrev gm:=392000983
abbrev gn:=0x29111189d41d20f08f81b39b24e0c885a3e06c25541cd0477d935f6414d319901f7993192d21528de45e
abbrev gp:=58372658756
abbrev gq:=10067554080
abbrev gu:=65535
abbrev gv:=0x5925d155050f4ce48d40c44b3ca3893483072a42e32622211e019f10689e8dd85c81b7da79971e
abbrev gw:=1116964193296
abbrev gx:=1100568592384
abbrev gy:=0xe21231600640a101f6e27237646606a161f8568978d47d88157932562972d81d42151935d444e
abbrev ia:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev ib:=0x28810888a40770958c2020888043816885062600e03df6e05641da3594de1990194922de15e
abbrev ic:=0x28810888740a70958c20208880138468850624e0ce84d6ce5521da7d94de1990194a42de15e
abbrev ie:=0x28710788a40870958c20108780438268750625f0df3e06df5641cd04d64d4d219949e2de15e
abbrev ig:=0x28188440670358220708180a38c68750825f3e46df5601cd0467e435264c4d219931e48c458
abbrev ii:=39362913341
abbrev ij:=0x820820820820
abbrev ik:=0x2a389141d22180f39b25f0c184d3d96c75531cd0417d934765f4d31997993192e48d245e
abbrev il:=549756071936
abbrev im:=277059477634
abbrev io:=17476
abbrev ip:=262143
abbrev iq:=133152
abbrev ir:=0x29111189d20f08f81b24e0c885a3c26e05541c204e19200c79e3066244982c6152
abbrev it:=6125015
abbrev iu:=8825748839
abbrev iv:=0x28188440270358620708180a38868750c25f3e06df5641cd64d4d219949e2de
abbrev iw:=0xffffffffffff
abbrev ix:=0x3cb40c44d48e4cf5105515925d3614
abbrev iy:=0x2a312389d2210a181b2600c885a3ce6c25541da06019f01f7992e41648de
abbrev iz:=0x1411821c32042452862c730834938a3cb40c44d48e4cf5105515925d3614
abbrev ja:=0x461440c53524503d11de21b2dc25d29a19965c75d4d85d65577e48e2863
abbrev jb:=0x410820c31041851c62072482c930a34b38c40d44e48f4d05515925d3614
abbrev jc:=0x550941580d611701334f1c965b7e1
abbrev jd:=0x1365b34f7e10554c31c90d6158117
abbrev je:=0x820c31041451c620724828930a34b38c3cd44e48f4d05115925d3614
abbrev jf:=1099528142848
abbrev jg:=66609447529
abbrev jh:=0x61b3037a101548f18965b3557e104f4c31c93c40d6446158405117
abbrev ji:=279620
abbrev jj:=139810
abbrev jk:=558482096648
abbrev jl:=554118955268
abbrev jm:=549772328960
abbrev jn:=0x20820820820820820820820820820820820820820820820820
abbrev jo:=545392672
abbrev jp:=134217727
abbrev jq:=0x1811c22032442c530634738840944a48b4cc54d58e5cf610
abbrev jr:=0xc610618d1ce20f2522902d13d14125585986de71e8648a4
abbrev js:=0x4808b1490ca10c00739145120c2cb69d75d5175d78238e3
abbrev jt:=0x410820c31041851c620724840944a48b4cc54d58e5cf610
abbrev ju:=0x2862c730834938a3cb40c44d48e4cf5105515925d3614
abbrev jv:=0x4f1490d512101b4483d442031a2582a419e6d371f5a2
abbrev jw:=61440
abbrev jx:=9539086568
abbrev jy:=7530310131
abbrev jz:=3994575
abbrev ka:=2698495133068368697701
abbrev kb:=69905
abbrev kc:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev kd:=53700201600
abbrev ke:=40812150784
abbrev kf:=35987130432
abbrev kg:=0x2052462872c830934a38b3cc40d44e48f4d0
abbrev kh:=0x1cc0467e435265e4d8
abbrev ki:=0x1011421c33043453c6
abbrev kj:=119275527
abbrev kk:=0xfffff
abbrev kl:=0x810c22832c43853c6
abbrev km:=2200080220160
abbrev kn:=1108237910536
abbrev ko:=3222024192
abbrev kp:=0x20820820820820820820820820820820
abbrev kq:=31744
abbrev kr:=279241048324
abbrev ks:=274878164992
abbrev kt:=0x61b3037a100f4951893423c4446405
abbrev ku:=0x10134838944c3ca40730b71959389f
abbrev kv:=0xe21231600640a101f75a2c85d444e
abbrev kw:=270600
abbrev kx:=135300
abbrev ky:=117469191
abbrev kz:=0xc21031c43053c6
abbrev la:=0x704808a0c910b14c39051669c822
abbrev lc:=51540136964
abbrev ld:=39611268391
abbrev lf:=36516134946
abbrev lg:=20724842496
abbrev lh:=0xfffffffff
abbrev li:=0x8a28a59e79e79e79e79e58a19e6
abbrev lj:=0x2012422c33043453c64074484c9
abbrev lk:=0x1811c22434044454c6547588609
abbrev ll:=0x1011821c32042852c64074884c9
abbrev lm:=0x1011421c32042452c64074484c9
abbrev ln:=0x3ffffffffffff
abbrev lp:=62328565428231
abbrev lq:=0xffffffffffffffffffffffff
abbrev lr:=0x8618e38e38e3
abbrev lu:=0x30934a38b3cc40d44e48f4d0
abbrev lv:=0x820c32042852c64074884c9
abbrev lw:=869219520
abbrev lx:=67650
abbrev ly:=391906775
abbrev lz:=341049811
abbrev ma:=33825
abbrev mb:=5595603
abbrev mc:=5059776
abbrev md:=1835015
abbrev me:=0x3ffff
lemma kB:G et 2622090 4094 4:=Z <| E 255
lemma kC:G et 715 4094 4:=Z <| E 255
lemma kD:G et 2359881 4094 4:=Z <| E 511
lemma Ce:G et 2884299 4094 6:=Z (X y iq 137313 (M (H kB (H kD (H kC L)))))
lemma kE:G et 54093 4095 5:=Z <| E y
lemma z7:G et 2929344 4091 6:=B 0xd04e08f0d0111152 Ce
lemma kF:G et 184550091 4094 6:=B 0x4994da51b55c59d5de Ce
lemma Jw:G et 452986587 4094 7:=Z (X d 32 32 (M (H kF L)))
lemma Jx:G et 116508 4095 3:=Z <| E ip
lemma kG:G et 715 4095 3:=Z <| E 255
lemma kH:G et 20805 4095 3:=B 0xd04d0930c711915f18f1d321525529b2e130e3943d341a46051659c5e261a69c7637a0822 kG
lemma kI:G et 87381 4095 4:=Z (X y 32 32 (M (H kH L)))
lemma Cf:G et 120669 4095 6:=Z (X d iq 137376 (M (H kE (H Jx (H kI L)))))
lemma kJ:G et 13962104845 4031 7:=B 0xd04d0870d311f15918f1cf2552a12db30e3d442045a4a04df5215575a35dd61f6606a16e37227637a08a4 Jw
lemma Jy:G et 11814044363 4094 7:=Z (X ep 32 32 (M (H Ce L)))
lemma kK:G et 39738149184 4095 3:=B 0x140560950d81131571881ca24c28c3203623a13e441f4634964d85575986226646a16e372075f7a47e38648a4 Jx
lemma kL:G et 13958697805 4031 7:=B 0xd04d0930c711f15918f1d32152552a12db30e3943d342045a4a04df5175615a35dd62065f6a16e37227638228a4 Jw
lemma kM:G et 39738300736 4095 6:=B 0x1204608c0d812415e18f1cc2552a12db3523d341f4594994de51b55e5a05da6de7227e4864 Cf
lemma kN:G et 44034165353 4095 6:=B 0x605208c0d812415e1981d020a2562a22dc31e35e3983d341f4594994de51955e5a05da61c69e7217a47e4822864 Cf
lemma kO:G et 44034333248 4095 6:=B 0x1204608c0d812415e1901d820a2562a22dc3523903d341f4594994de51855e5a05da65c69e7217e4822864 Cf
set_option maxHeartbeats 0 in
lemma kP:G et 48330365805 3999 10:=Z (X ei s 41398712482 (M (H (U kJ) (H (U kL) (H (U kM) (H (U kN) (H (U kO) (H (U kK) L))))))))
lemma kQ:G et 357912597 4087 7:=B 0x170550940d31161581961d42152572932d83133553943d64174584975576236616a06df7227647a2863 Jy
lemma kR:G o 37580963875 4095 3:=Z <| E 511
lemma Cg:G o 45097156650 4094 3:=Z <| E 255
lemma Ch:G o 83220 4094 4:=Z <| E 511
lemma Jz:G o 36507224226 4094 4:=Z <| E 255
lemma kS:G o 45108166656 4063 3:=B gy Cg
lemma kT:G o 44023414825 4063 3:=B 0xe212315f0640a00217596596998e17df2c71c72075d34d351344d34d38d Cg
lemma kU:G o 45097156650 4063 3:=B kv Cg
lemma kV:G o 35442130977 4063 4:=B 0xe212315f0640a00217596596998e17df2562972d31d82141955d54d344d34d38d Jz
lemma kW:G o lf 4063 4:=B 0xe21241630610a001f71e65b84a88c8cb7c980878728c1c95505925d14cf50e48d Ch
lemma z8:G o 40802189350 4094 4:=Z <| E 255
lemma kX:G o 37590138880 4063 4:=B 0xe212316006409f0216e27237646606a161f8568978d47d88137952562972d81d42151935d451344e38d z8
lemma C8:G o 37590138915 4063 6:=Z (X y fi 8788066 (M (H (U kR) (H kV (H kW (H kX L))))))
lemma U1:G o 46182170667 4063 7:=Z (X d fi 8534243 (M (H kS (H kT (H kU (H C8 L))))))
lemma Ci:G o 357913920 3071 7:=B 0xdb10315504f0a100971b7566506a260a8a18d77d178b2562952d81d22171985d34cd40f44d U1
lemma Ka:G o 40802189350 4063 4:=B kv z8
lemma kY:G o 40802344998 4063 6:=B 0xd011115204e08d00f69981f2075505915d24ce50f48d38d C8
lemma kZ:G o 36507361314 4063 4:=B 0xe21241630610a001f71e65b84a88c8cb7c980878728c1c95984d541234f Ch
lemma lA:G o 35433615393 4063 4:=B 0xe212416306009f02171e69984a88c8cb7c880778928c20759851341238d Ch
lemma lB:G o 37590282240 4063 6:=B 0xd011115204e08f00d6d071175264e68f60d2502912d21ce20f18d C8
lemma lC:G o 39728447525 4063 4:=B 0xe212315f0640a10207596598e07df2c71c75d34d344d34d z8
lemma Kb:G o ke 4063 4:=B gy z8
lemma lD:G o 37590141155 4063 7:=Z (X fd 32 32 (M (H C8 L)))
lemma Cj:G o 41886154791 4063 7:=Z (X fd fi 9054368 (M (H C8 (H Kb (H lC (H Ka L))))))
lemma lE:G o 39728599077 4063 6:=B 0xd011115204d08e00f6596997df81f1c72075505915d24cf50d48e C8
lemma lF:G o 40812306432 4063 6:=B 0xd011115204e08d00f6d071175264e68f60d81f2502912d21ce20d18f513 C8
lemma lG:G o 39738298405 4063 7:=B 0xd011115204d08e00f6596997df81f2562972d81d32141955505915d24cf50d48e34d38d lD
lemma lH:G o 3272343555 4063 3:=Z <| E 32767
lemma lI:G o 604129572 4094 3:=Z <| E gu
lemma lJ:G o 6544687110 4063 3:=B 0xe21231610640a001f75b65b84a88b8c97cc8087875505915cf4d250e48d44e34f lI
lemma lK:G o 7518027783 4063 3:=Z <| E ip
lemma lL:G o 7633633287 4063 3:=Z <| E y
lemma lM:G o 7635468295 4063 5:=Z (X ep fi 8788065 (M (H lH (H lJ (H lK (H lL L))))))
lemma lN:G o 7518056455 4063 5:=B 0x6d071175264e68f60d2502912d21ce20f18d lM
set_option maxHeartbeats 0 in
lemma Ck:G o gb 4063 9:=Z (X dr fq 0x8e18a28a2864922 (M (H lB (H kZ (H lA (H Cj (H C8 (H kY (H lE (H lF (H lG (H lN L))))))))))))
lemma lO:G o 61218463296 4091 9:=B 0xd41151530560980176d671875765469361584e88f8cd7d08127912542932d51d621719841238d Ck
lemma lP:G o 7604061 4093 7:=B 0x10614304371e75b65b84a88c8c97cb8087872892c85985d54d541244f34f U1
lemma Kc:G o 32212256670 4093 7:=B 0x10614304308171e75b65b69984a88c8c97cb8077882562982d51d72131945935d44d551341244f34f38d U1
lemma lQ:G o 2470 4093 4:=B fo z8
lemma lR:G o 40802191744 4093 4:=B 0xca10b14c0490880076ca70b74c6486896077e11c94d534f z8
lemma lS:G o 6442451334 4093 4:=B fo Jz
lemma lT:G o 36507224226 3967 4:=B 0xda11416008800e71676268a61089880c7922562972d81d421719159548f40f z8
lemma lU:G o 6444024192 3839 4:=B 0xc311b1550490a100f6e172175664a6a261084988a8d47c880878e2492882d71915555954d54923cf40f34f z8
lemma lV:G o 5368709445 3839 4:=B 0xdb1151430490a100f71675b64a6a26108508938cf7c781f78d2562972d51d72131915505985cd4d550f49240f34d z8
lemma lW:G o 7518028231 3839 7:=B 0xda10e1480a001471074a6a261688f8c97952502912d11ce20f19758d5cd412 Cj
lemma s8:G o 40802191782 3965 7:=Z (X ip fi 9054370 (M (H (U lR) (H (U lQ) (H (U lS) (H (U lT) L))))))
lemma O4:G o 39728449893 4029 7:=B 0x416597df1c74d334d s8
lemma F2:G o 39738149221 4029 8:=Z (X jp 32 32 (M (H O4 L)))
lemma Cl:G o 39738149221 3807 8:=B 0xca10b14704808c00975969984a88b8c97c880778c5d351344d38d F2
lemma Kd:G o 41886157248 3807 8:=B 0xc611e15805208c0246d871875665068a6228528908d47ce80878e24c28c2d51cf18f5545925d34cd50f48e3cd40e F2
lemma p8:G o 40812153216 3807 7:=B 0xca10b14804908c0076ca70b74964c6886078568978d47d58187932562972d51d82141935d54d544e34f s8
lemma J8:G o 40802191782 3807 7:=B fo s8
set_option maxHeartbeats 0 in
lemma Ke:G o 41886157287 3807 10:=Z (X ek fq 0x8a28618a5962965 (M (H (U Ka) (H (U Kb) (H (U Cj) (H (U lU) (H (U lV) (H (U lW) (H Cl (H Kd (H p8 (H J8 L))))))))))))
lemma lX:G h 40349204480 4095 3:=Z <| E 511
lemma Cm:G h 19327354002 4063 4:=Z <| E 511
lemma Kf:G h 5452595205 4063 4:=Z <| E 255
lemma lY:G h 35995779072 4079 4:=B 0x85c89d79e8197db8da31239235261a69e0d611701809305515449451818c20c1cc Kf
lemma lZ:G h 5453905920 4079 4:=B 0x85c89979d81a7db8de40d38e6c470160568264374610108254a58748b5084c95cc Cm
lemma z9:G h 7633633280 4063 4:=Z <| E 255
lemma mA:G h 630456320 4079 4:=B 0x85c89d79b8197de8da3dc41d31939b35a45e6d67176156936587540d61170130950541584954d81891cc z9
lemma F3:G h 40358903808 4079 6:=Z (X y fi 8788066 (M (H (U lX) (H lY (H lZ (H mA L))))))
lemma Kg:G h 7633633280 4079 4:=B 0x85c89d79b8197da8de30f003495189 z9
lemma mB:G h 7633633728 4079 6:=B 0x84a88b7878097cc8c835265e04654a58b4875094c85cc1cc F3
lemma mC:G h 5452595520 4079 4:=B 0x85c89979d81a7db8de40d38e6c4701605682643746101082593514287208 Cm
lemma mD:G h kf 4079 4:=B 0x85c89979d81b7de8da40d3526c47016056836467421010465934d82871cc Cm
lemma mE:G h 630458688 4079 6:=B 0x84a88b7878097c88cc3ca40b30738934844c0ca10b00708904814c F3
lemma mF:G h 38168166400 4079 4:=B 0x85c89d79e8197da8db31239261b69e00608649851818c20c z9
lemma Kh:G h 119275520 4079 4:=B 0x85c89d79b8197da8de3dc41d31939b35a45e6d67176156936547580d6117013095054158495189 z9
lemma Ki:G h 40358903845 4079 7:=Z (X fd 32 32 (M (H F3 L)))
lemma Cn:G h 42540466176 4079 7:=Z (X fd fi 9054368 (M (H F3 (H Kh (H mF (H Kg L))))))
lemma mG:G h 38168168640 4079 6:=B 0x84a88b78780c7c98c839235269e65e08604654a58b4875084cc5c9 F3
lemma mH:G h 119275968 4079 6:=B 0x84a88b7878097cc8c83ca40b30738934844c65e0ca10b00708904c1484d8 F3
lemma mI:G h 38177343680 4079 7:=B 0x84a88b78780c7c98c839235269e65e0d611701309805515454a58b4875084cc5c920c1cc Ki
lemma mJ:G h 39268270080 4079 3:=Z <| E 32767
lemma mK:G h 3221237955 4063 3:=Z <| E gu
lemma mL:G h 6544711680 4079 3:=B 0x85c89d79a8197db8de30e38e6c470560268164374654a58b4885074c95cc189208 mK
lemma mM:G h 41449684992 4079 3:=Z <| E ip
lemma mN:G h 41439879168 4079 3:=Z <| E y
lemma mO:G h 41449840640 4079 5:=Z (X ep fi 8788065 (M (H mJ (H mL (H mM (H mN L))))))
lemma mP:G h 41449687424 4079 5:=B 0x3ca40b30738934844c0ca10b00708904814c mO
set_option maxHeartbeats 0 in
lemma mQ:G h 42540468672 4079 9:=Z (X dr fq 0x8e18a28a2864922 (M (H mE (H mC (H mD (H Cn (H F3 (H mB (H mG (H mH (H mI (H mP L))))))))))))
lemma mR:G h 7516192775 4094 4:=B fl z9
lemma mS:G h 117440519 4094 4:=B 0x8448857818027c38c63c440530138334244669a082514208 z9
lemma mT:G h 6543114246 4094 4:=B fl Kf
lemma mU:G h 5452595205 3839 4:=B 0x84f89579b7c38c941631c34444a7136417470d611701309505714b5945c8288 z9
lemma mV:G h 102236166 3967 4:=B 0x86088e7948027da8c83da41a31638435c44a6c27046156836437490c210301714b5545945145c7248288208 z9
lemma mW:G h 37077647394 3967 4:=B 0x84e8947a08027da8c841630e38435c44a6ca71860868665e74c0d611701409705814b54a59348c5144c85c728820c z9
lemma mX:G h 41449685030 3967 7:=B 0x84f8897837db8d540a30435c4567086027540ca10b00b08904815758c48c287 Cn
lemma Co:G h 7633633287 3838 7:=Z (X ip fi 9054370 (M (H (U mS) (H (U mR) (H (U mT) (H (U mU) L))))))
lemma mY:G h 38168166435 2046 7:=B 0x82439269e08651820c Co
lemma Kj:G h 38177341475 2046 8:=Z (X jp 32 32 (M (H mY L)))
lemma mZ:G h 38177341475 3951 8:=B 0x8448857868037c18c23123526c47056026836467414984d818c1cc Kj
lemma nA:G h 664535079 3951 8:=B 0x85f88d7938077c18d93d341331638a34445c6c770a6156896437490c110101408814855558749850c4c85c924c289 Kj
lemma nB:G h kj 3951 7:=B 0x8448857838027c18c63c44053023813434466d67176156946537580d6117014093055158494514189208 Co
lemma nC:G h 7633633287 3951 7:=B fl Co
set_option maxHeartbeats 0 in
lemma Cp:G h 42540466215 3951 10:=Z (X ek fq 0x8a28618a5962965 (M (H (U Kg) (H (U Kh) (H (U Cn) (H (U mV) (H (U mW) (H (U mX) (H mZ (H nA (H nB (H nC L))))))))))))
lemma Kk:G h 971247225 2047 9:=B 0x86389178b81d7c58d73dd40f30939b3434556d771560c69e6467580c510300808615454b58948750c4c85c724728c mQ
lemma j3:G R 10737459840 4095 3:=Z <| E 255
lemma Kl:G R 5857280 4095 3:=B 0x28810a88840970758c20208480a38468150624e0d08426cd5521d40527cc3466534d818c0127983066184a42e4758 j3
lemma Km:G R 6922240 4095 3:=B 0x28810988840a70758c20280238468150624e84e6cd5521d40467cc3526534d818c0067983126184a42e4758 j3
lemma U2:G R 11811205824 4095 5:=Z <| E ip
lemma O5:G R 28991141568 4095 6:=Z (X ep 32 32 (M (H U2 L)))
lemma Kn:G R 61203521088 4095 6:=B kh O5
lemma m2:G R 27917395584 4095 4:=Z (X y 32 32 (M (H j3 L)))
lemma Ko:G R 822287424 4095 4:=B eo m2
lemma O6:G R 61069069824 4095 4:=B fa m2
lemma O7:G R 27263078400 4095 4:=B ee m2
lemma U3:G R 27263080000 3071 5:=Z (X ep 32 32 (M (H (U O7) L)))
lemma Kp:G R 61069299200 3071 5:=B ey U3
lemma Kq:G R 53435636800 3071 5:=B fb U3
set_option maxHeartbeats 0 in
lemma nE:G R 62159822400 3071 8:=Z (X dr ej 2373549177057 (M (H (U Kn) (H (U Ko) (H (U O6) (H (U O7) (H Kp (H U3 (H Kq L)))))))))
lemma m8:G R 116508 4095 3:=Z <| E ip
lemma nF:G R 44023582761 4095 4:=B ig m2
lemma nG:G R 11811205131 4095 4:=B iv m2
lemma nH:G R 44023585385 4095 6:=B 0x28488640170358221c81e39951a84c3c75481cc0467e435f65e4e47924928d8 O5
lemma nI:G R 11811205835 4095 6:=B 0x28488240170358621c81a39951e8483c754c35f4e4492 O5
lemma U4:G R 62159588928 3071 5:=Z (X d 32 32 (M (H (U O6) L)))
lemma nJ:G R 44023585344 4095 5:=B kh U2
lemma Kr:G R 11995754496 4095 5:=B ee U2
lemma Ks:G R 44023417449 4095 4:=B eh m2
lemma nL:G R 170601 4095 4:=B dz m2
lemma Kt:G R 822086769 4095 3:=B 0x41d20c08682439e6925182470c185f3d96cd5531cc0467e435265e4d845e m8
lemma J9:G R 26843547225 4095 3:=B 0x2a389122208481038a69c51625f0c184d3c76d95531c70417df34d6594d319f78d2e48d2 m8
lemma nM:G R 3221237952 4095 3:=B ef j3
lemma U5:G R 9663713856 4095 3:=B ex j3
lemma Cq:G R 11811205120 4095 3:=B ie j3
lemma nN:G R 45760 4095 3:=B ec j3
lemma nO:G R 11811160768 4095 3:=B em j3
lemma Ku:G R 10905231360 4095 3:=B iy j3
lemma m3:G R 10737459850 4095 3:=Z (X gu 32 31 (M (H j3 L)))
lemma nP:G R 20401173696 4095 4:=B ef m2
lemma Cr:G R 26843649600 4095 4:=B ex m2
lemma nQ:G R 112320 4095 3:=B ec m3
lemma Kv:G R 28991139840 4095 3:=B ie m3
lemma nR:G R 28991030976 4095 3:=B em m3
lemma Kw:G R 587345920 4095 3:=B gj j3
lemma Kx:G R 45801799680 4095 3:=B gi j3
lemma Cs:G R 44023582720 4095 3:=B gk j3
lemma Ky:G R 3271569408 4095 3:=B gn j3
lemma O8:G R 9814708224 4095 3:=B ee j3
lemma Kz:G R 184594432 4095 3:=B ic j3
lemma La:G R 11995709440 4095 3:=B ib j3
lemma F4:G R 7987200 4095 3:=Z (X 4095 2080 2015 (M (H Km (H Kl L))))
lemma Lb:G R 721596416 4095 3:=B 0x28710189f40d71359920a08482239069651c24c0c68643d26d855e654758 F4
lemma Lc:G R 46892318720 4095 3:=B 0x28a10489042271659c20708180d39f69351924c0c68523e46d855e7ce65418c00679232461849e8d2758 F4
lemma Ld:G R 46171074560 4095 3:=B 0x28a10489c42271659020808281a3a069450e24c0c685e3e46d85521c70417d935f6534cd18c00679231862449e8d845e F4
lemma U6:G R 43620764160 4095 3:=B fa j3
lemma U7:G R 44023417408 4095 3:=B eh j3
lemma F5:G R 44711283264 4095 3:=Z (X 16383 2080 2015 (M (H U6 (H U7 L))))
lemma Le:G R 38168309760 4095 3:=B ir F5
lemma Ct:G R 44711448576 4095 3:=B fc F5
lemma Lf:G R 45801971712 4095 3:=B gh F5
set_option maxHeartbeats 0 in
lemma Lg:G R 46892494848 4095 5:=Z (X jp 0x820820820820820820820820 0x86186186186186186186185f (M (H Kr (H Kw (H Kx (H Cs (H Ky (H O8 (H Kz (H La (H Cq (H Ku (H Lb (H Lc (H Ld (H Le (H Ct (H Lf L))))))))))))))))))
lemma Cu:G R 9814708800 4095 3:=B 0x2a31218a042272459f2200a080838a68c5072640cc85a3dc6de5591da0647ce35e6524cd19201e7a430c60649e2e4152758 F4
lemma Cv:G R 9814708233 4095 3:=B ik m3
lemma U8:G R 9663713865 4095 3:=B ex m3
set_option maxHeartbeats 0 in
lemma F6:G R 9814708809 4095 4:=Z (X 16777215 jo jo (M (H O8 (H U5 (H Cv (H Cu (H U8 L)))))))
lemma nS:G R 553785408 4095 3:=B eo j3
lemma nT:G R 35433617472 4095 3:=B fh j3
lemma nU:G R 52613553216 4095 4:=B fh m2
lemma nV:G R 35987265600 4095 3:=B 0x10988a40c70858720a0a18223a46a051f2480e085c3de6da5591cc0647de3526524cd18c01279e30662449215e458 F4
lemma nW:G R 6922266 4095 4:=B 0x28210388340470158620808880238a68750c24e0ce84e6cd5521d404c7c63526534d818600c7983126184a42e4758 m2
lemma nX:G R 5857302 4095 4:=B 0x28210488440370158620808a80238868750c24e0d084e3c86cd5521d40527c634c6534d818600c7983126184a42e4152758 m2
set_option maxHeartbeats 0 in
lemma nY:G R 7987230 4095 4:=Z (X ep jo 545126432 (M (H Km (H Kl (H nW (H nX (H F4 L)))))))
lemma nZ:G R 170560 4095 3:=B dz j3
lemma oA:G R 237120 4095 3:=B dz m3
lemma oB:G R 688036416 4095 3:=B ef F5
lemma Cw:G R 61203287616 4095 3:=B eh m3
set_option maxHeartbeats 0 in
lemma K0:G R 62159588928 4095 4:=Z (X d jo 545388576 (M (H U6 (H U7 (H O6 (H Cw (H F5 L)))))))
lemma oC:G R 42949839360 4095 3:=B fm j3
lemma oD:G R 60129775104 4095 4:=B fm m2
lemma oE:G R 44711451200 4095 5:=B fy Lg
lemma oF:G R 27263080000 4095 4:=B 0x2a11238a042272459f0a180838a68c50724c0e485a3dc6de5591cc05a7ce35e6524cd18c01e79232460649e152758 nY
lemma oG:G R 43620928000 4095 3:=B 0x10988840c70758a20c08f80e39268d5102470cd85a3de6d955904e36465f4df18c0127a430661248615e458 F4
lemma Lh:G R 61203517440 4095 3:=B gk m3
lemma oH:G R 62159818752 4095 4:=B fc K0
lemma oI:G R 45771 4095 4:=B ec m2
lemma oJ:G R 23622411648 4095 3:=B 0x2a31232210a12600c88423ce6da5541c206019f01f2e4164 m8
lemma Cx:G R 104025 4095 3:=B 0x29120d08181f3876995132501c70417df34d6594d318d2d2 m8
lemma Li:G R 108186 4095 3:=B 0x20808282038e69a514 m8
lemma Lj:G R 27917393946 4095 3:=B 0x2a322208480a39069c5162600c28483ce6da5541e019f2e4 m8
set_option maxHeartbeats 0 in
lemma p9:G R 27917395610 4095 4:=Z (X fd jo 545392608 (M (H j3 (H m2 (H m3 (H Lj (H Li L)))))))
lemma oK:G R 112347 4095 4:=B ec p9
lemma oL:G R 11811160779 4095 4:=B em m2
lemma oM:G R 28353601536 4095 4:=B iy m2
lemma oN:G R 63250104320 4095 3:=B gi m3
lemma oO:G R 63250341888 4095 4:=B gh K0
lemma oP:G R 3221237955 4095 3:=B ef m3
lemma oQ:G R 20401172499 4095 3:=B 0x29189120d08180739f69951324e0c28483e06da5541df0417cd3476594d318d78d2d28d2 m8
lemma oR:G R 20401095891 4095 3:=B 0x89120808280e3a069a5142470c184d3df6d95538d2 m8
lemma oS:G R 20401173715 4095 4:=B ef p9
lemma Lk:G R 419532825 4095 3:=B 0x29189141d20d08180739969f5132508503dc1d90417cd35f6474d319f7993192d28d245e m8
lemma O9:G R 27262976025 4095 3:=B 0x2a341d22208480a39c69051625f0c18473d96cd5531df0417c735964d4d32e445e m8
lemma Ll:G R 27262977625 4095 3:=Z (X d 2080 2015 (M (H O9 (H J9 L))))
lemma oT:G R 419534425 4095 3:=B ef Ll
lemma oU:G R 553785441 4095 3:=B eo m3
lemma oV:G R 822284337 4095 3:=B 0x29189141d20d08180739969f5132520c684c3de6e45581d90417cd35f6474d319e00679232460c4982d28d245e m8
lemma Lm:G R 939527736 4095 3:=B 0x41d20c08682439e6925183dc1cc0467e435265e4d818c0067a431e612498 m8
lemma oW:G R 233016 4095 3:=B 0x20c08682439269e5181cc0467e435265e4d818c0067a431261e498 m8
lemma oX:G R 688036457 4095 4:=B 0x28188640370458221f0868243a46a25202470c184c3df6c75481d37d835865319979e30c8d2 K0
lemma oY:G R 822287473 4095 4:=B eo p9
lemma oZ:G R 237177 4095 4:=B dz p9
lemma Ln:G R 43620764200 4095 3:=B fa m3
lemma Lo:G R 61069066296 4095 3:=B 0x2a341d22208480a39c6905162640c684c3de6d25581e40467cc35e6524d818c0067a431261e4982e445e m8
lemma Lp:G R 52613352561 4095 3:=B 0x89120c0868123a469e5182470c184d3df6d95531cc0467e435265e4d88d2 m8
lemma Lq:G R 44711283305 4095 4:=B 0x28488640370158221081268d50e84c6c75487d865379e K0
lemma Lr:G R 61069069880 4095 4:=B fa p9
lemma Ls:G R 61203287673 4095 4:=B eh p9
lemma pA:G R 28991031003 4095 4:=B em p9
lemma Cy:G R 26843649625 4095 4:=B ex p9
lemma pB:G R 28991139867 4095 4:=B iv p9
set_option maxHeartbeats 0 in
lemma pC:G R 28991141595 4095 6:=Z (X eg jn 0x218618618628a28a28a28a28a28a18618618628a28a289f7e0 (M (H U2 (H nI (H O5 (H nM (H U5 (H Cq (H nN (H nO (H j3 (H nG (H nP (H Cr (H oI (H oL (H m2 (H oP (H U8 (H Kv (H nQ (H nR (H m3 (H oQ (H Cx (H oR (H J9 (H Lj (H Li (H oS (H Cy (H pB (H oK (H pA (H p9 L)))))))))))))))))))))))))))))))))))
lemma pD:G R 29444014080 4095 3:=B ib m3
lemma pE:G R 64340623360 4095 4:=B 0x28710788a40870c58920108780438268650725f0df3e06e455f1cd04d6524cd19900c7a431261e4862c6758 F6
lemma pF:G R 55834791168 4095 3:=B 0x2a31232210a12640cc8463d26de5581c60647cc35265e4d818c0067a431261e4982e4164 m8
lemma pG:G R 44711448617 4095 4:=B 0x28188440370658220708180a38768c50825f3df6e45601d33536581990067a430c61e49845e K0
lemma Lt:G R 27263078425 4095 4:=B ik p9
set_option maxHeartbeats 0 in
lemma Cz:G R 27263080025 4095 5:=Z (X 0x3fffffffffffff 0x20820820820820820820820820 0x21860820821861861861820861 (M (H O8 (H U5 (H O7 (H Cr (H Cv (H Cu (H U8 (H Lk (H O9 (H Cx (H J9 (H F6 (H Lt (H oF (H Cy (H oT (H Ll L)))))))))))))))))))
lemma pH:G R 60129771576 4095 3:=B 0x2a322208480a39069c5162640c684c3d26de5581e40467cc35265e4d818c0067a431261e4982e4 m8
lemma pI:G R 29444124672 4095 6:=B ee O5
lemma pJ:G R 20719939584 4095 4:=B gn m2
lemma pK:G R 855846912 4095 3:=B gj m3
lemma pL:G R 55616679936 4095 4:=B ir K0
lemma pM:G R 453095424 4095 3:=B ic m3
lemma pN:G R 990097408 4095 4:=B 0x28a10a88740870c58920408a80138268650a2500c884d3ce6d25421cd0477df35f6644c119200c79932461e4862d2164758 F6
lemma pO:G R 63351009280 4095 4:=B 0x28810888a40770c5892020888043816865082600e03df6e45601da04c7e435965e4c61990196124922c6758 F6
set_option maxHeartbeats 0 in
lemma pP:G R 64340865024 4095 6:=Z (X 0x3fffffffffffff jn 0x218618618628a28a28a28a28a28a08618628a28a28a28a27e0 (M (H Kr (H pI (H Kw (H Kx (H Cs (H Ky (H O8 (H Kz (H La (H Cq (H Ku (H pJ (H O7 (H oM (H Lg (H Lb (H pK (H Lc (H oN (H Ld (H Lh (H pM (H pD (H Kv (H Le (H Ct (H Lf (H pN (H pE (H pO (H pL (H oH (H oO L)))))))))))))))))))))))))))))))))))
lemma pQ:G R 52613550129 4095 3:=B 0x29189120d08180739f6995132520c684c3e46de5581df0417cd3476594d31a400679230c61e4982e48d2 m8
lemma Da:G R 57982283136 3071 4:=Z (X d 2080 2080 (M (H (U pF) (H (U oJ) L))))
lemma F7:G R 27262977625 3071 4:=Z (X d 2080 2080 (M (H (U O9) (H (U J9) L))))
lemma Lu:G R 53435436145 3071 4:=B fb F7
lemma Lv:G R 62159585337 3071 4:=B 0x28541d20408a82239c6905161c10477df35964d4d32c645e Da
lemma Lw:G R 956305017 3071 4:=B 0x28512341d2060a480c39e6925182640cc8463d26de5581cc0467e435e6524d818602478c31261e4982e416445e Da
set_option maxHeartbeats 0 in
lemma Db:G R 62159588985 3071 6:=Z (X dr kp 0x218a28618618618a28a28a28628a2821 (M (H (U O6) (H U4 (H (U U6) (H (U U7) (H (U Cw) (H (U Ks) (H (U Lo) (H (U Kt) (H (U Lm) (H (U Lp) (H (U O9) (H (U J9) (H Lu (H (U Lr) (H Lv (H Lw (H (U Ls) (H F7 (H (U Ln) (H (U F5) (H (U Lq) L)))))))))))))))))))))))
lemma pR:G R 62159818752 3071 5:=B fc U4
lemma pS:G R 35433617505 4095 3:=B fh m3
lemma pT:G R 42949839400 4095 3:=B fm m3
lemma pU:G R 43620928040 4095 4:=B ey F6
lemma pV:G R 35987265633 4095 4:=B fb F6
lemma pW:G R 52613553265 4095 4:=B fh p9
lemma pX:G R 53435636849 4095 5:=B fb Cz
lemma pY:G R 60129775160 4095 4:=B fm p9
lemma pZ:G R 61203521145 4095 6:=B kh pC
lemma qA:G R 44711451241 4095 6:=B fy pP
lemma qB:G R 61203517497 4095 4:=B ig p9
lemma qC:G R 61069299256 4095 5:=B ey Cz
lemma qD:G R 956538432 3071 5:=B ef U4
lemma qE:G R 62159818809 3071 6:=B 0x2a389122180f25f0c184d3c76d95531e07ce1a400679230c61e498 Db
lemma qF:G R 956538489 3071 6:=B ef Db
lemma qG:G R 53435633713 3071 4:=B 0x2a389122180f25f0c184d3c76d95531cd0417c735f6594d31a400679230c61e4982e48d2 F7
lemma qH:G R 61069295672 3071 4:=B 0x29120f2501ce1920067a430c61e498 F7
lemma qI:G R 939757112 3071 4:=B ey F7
lemma qJ:G R 956534841 3071 4:=B 0x28589141d20108780d39969f5132470c18593df6cd5531c10477df34d6594d378d3192c68d245e Da
lemma qK:G R 419534425 3071 4:=B ef F7
set_option maxHeartbeats 0 in
lemma qL:G R 62159822457 3071 9:=Z (X dq 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 0x9249249249659659659659659658e38e29249249249249249249249249248e59659659659659659649249659659659659659658a28a28e38e38e38a49249249238a0 (M (H nE (H (U Kn) (H (U nJ) (H (U Ko) (H (U O6) (H (U nU) (H (U oD) (H (U O7) (H (U Cr) (H (U nH) (H Kq (H Kp (H pR (H qD (H U4 (H U3 (H qE (H qF (H Db (H (U pZ) (H (U nS) (H (U U6) (H (U nT) (H (U oC) (H (U Cs) (H (U nZ) (H (U U7) (H (U O8) (H (U U5) (H (U Lh) (H (U oA) (H (U Cw) (H (U nF) (H (U nL) (H (U Ks) (H (U oV) (H (U Lo) (H (U Kt) (H (U Lm) (H (U pQ) (H (U pH) (H (U oW) (H (U Lp) (H (U Lk) (H (U O9) (H (U Cx) (H (U J9) (H (U oE) (H qG (H qH (H (U oY) (H qI (H qJ (H Lu (H (U Lr) (H Lv (H Lw (H (U pW) (H (U pY) (H (U qB) (H (U oZ) (H (U Ls) (H (U Lt) (H qK (H F7 (H (U Cy) (H (U qA) (H (U pX) (H (U qC) (H (U Cz) (H (U nV) (H (U oG) (H (U oU) (H (U Ln) (H (U pS) (H (U pT) (H (U Cv) (H (U Cu) (H (U U8) (H (U Ct) (H (U oB) (H (U F5) (H (U pV) (H (U pU) (H (U F6) (H (U pG) (H (U oX) (H (U Lq) L))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
lemma qM:G R 64340865083 4094 9:=B 0x28288440170658320808280a38768c5082603df6e45601d43536581936122d8 qL
lemma F8:G x 6656025 4095 5:=Z <| E y
lemma qN:G x 834931776 4095 5:=B 0x1905a09b0de11d15c1991da21b25c29d2de31935a39b3de41d45c558864 F8
lemma Lx:G x 3408717 4095 5:=Z <| E y
lemma qO:G x 7456512 4095 5:=B 0x90470880ca10b14c1881c930f34f4954d561b65b7a17e1 F8
lemma Ly:G x 10750569 4095 5:=B jr F8
lemma qP:G x 10915881 4095 5:=B 0x10628c41259871e8a4 F8
lemma qQ:G x 5591061 4095 5:=B 0xc518d1ce20f2512902d25576dd863 Lx
lemma U9:G x 116508 4095 3:=Z <| E ip
lemma V0:G x 7456540 4095 6:=Z (X d 2080 2208 (M (H qO (H U9 L))))
lemma qR:G x 973319808 4095 6:=B 0x505708b0d111d1631a31d820c25229e2e43173543983d441a46049a4d652059c5e261d6a375f824 V0
lemma P0:G x 2396169 4094 4:=Z <| E 255
lemma qS:G x 153354249 4094 4:=B 0x31935a39b3dc41d45e P0
lemma qT:G x 8652897 4094 4:=B jr P0
lemma Dc:G x 10918505 4094 7:=Z (X d fi 9050210 (M (H P0 (H (U Ly) (H (U qP) (H qT L))))))
lemma Dd:G x 2883595 4094 4:=Z <| E 255
lemma qU:G x 323825664 4095 5:=B 0x1905b09c0da11d15e1991dc21a25b29d2de34f3904d55167e1822 F8
lemma qV:G x 323747859 4095 5:=B 0x1905b09c0da11d15e1c920a31935c39a3db41d45e4d55167e1822 F8
lemma qW:G x 170560 4095 3:=Z <| E 255
lemma qX:G x 477102108 4095 3:=B 0x840c51991da21c25d29b2de3133543963d74154584994da51d55b59c5de69c6dd822863 U9
lemma Lz:G x 469876764 4095 3:=B 0x841991da21c25b29d2de3904994da51b55c59d5de69c822 U9
lemma qY:G x 477216796 4094 6:=Z (X d 2080 2210 (M (H (U qX) (H (U Lz) L))))
lemma qZ:G x 183040 4095 3:=B 0x30431891c930f34f4954d561b65b7a17e1 qW
lemma rA:G x 183084 4095 4:=Z (X y 32 32 (M (H qZ L)))
lemma rB:G x 7454748 4095 4:=B 0x841061931d42162552982d739041269c71e8228a4 rA
lemma P1:G x 477103872 4093 6:=Z <| E y
lemma rC:G x 47256177452 4095 6:=B 0xc610619f1e02212642a22e331f3603a13e342446255859861f6606a16e27237648648a4 V0
lemma V1:G x 166440 4093 4:=Z <| E 255
lemma rD:G x 425984000 3071 4:=B 0x1704508b0dd1111631941d121125a28e2e031635d39a3dc41c4624d75175595995df65d69c7617e3823863 P0
lemma rE:G x 698616425 4094 7:=B 0x31935a39b3dc41d45e Dc
lemma rF:G x 766771245 4095 6:=B 0x904f0950db11516118c1d221825e2a12e431e3503963dc41b4624a44de5245595985df62265c69e7227607a18a4 V0
lemma rG:G x 766774125 4094 8:=Z (X ed iq 137250 (M (H (U Lx) (H rE (H (U rF) L)))))
lemma rH:G x 766774125 3839 8:=B 0x904f0d512115b1cd25329f2d93d442045a5a25dc724 rG
lemma rI:G x 494141469 4095 6:=B 0x904f0950db11516118b1d121725d2952e331d3503963dc41b4624954dd5595df61b65c69d7607a37e2823 V0
lemma rJ:G x 9817030656 4063 4:=B 0x1f0600a10e212316419f1e02212622a32e431935a39b3dc41d45e61f6606a16e2723764 P0
lemma rK:G x 30534533120 3583 4:=B 0x504b0910e311715d1a31ca2102622962dc3113503e141545b4974e355f5d961f6626a16e07237627a3864 V1
lemma rL:G x 13086277632 3583 4:=B 0x1c0500840e210a1561991cd21c25f2992d331a3903e041a45449b4e052256159c5e261d69f6e37637a3864 Dd
lemma rM:G x 12888096768 3583 4:=B 0x160500840e210a15c1931cd21625f2932d93143903e041445a4954e05225615a15db62166069f6e3722762823864 Dd
lemma Ma:G x 204473088 4093 4:=Z <| E 511
lemma Mb:G x 13089374208 4063 4:=B 0x19f1e02212622a32e431f3603a13e2423464 Ma
lemma Mc:G x 30541987840 3551 8:=Z (X ep fi 9320675 (M (H (U rK) (H (U rL) (H (U rM) (H (U Mb) L))))))
lemma rN:G x 14180155392 3551 7:=Z (X y 2080 2210 (M (H (U Mb) (H (U rJ) L))))
lemma rO:G x 47244643116 4095 3:=B 0xc610619f1e02212642a22e331f3603a13e342446249f4e05215625a35e461f6606a16e47227638638a4 U9
lemma rP:G x 477218560 4093 7:=Z (X ep 32 32 (M (H P1 L)))
lemma rQ:G x 11799405 3583 7:=B 0xe05a0940c811a1601901dc21629c2e231235e3983e24204644a44d952456259e5df61f65b6a46e271f7617a08a4 rP
lemma rR:G x 13962051597 3583 6:=B 0x804e0940e010e15a18a1d02162622a02dc3203513973e345d4a24e052255f5a35d961f6636a26e17207627a1864 P1
lemma rS:G x 3407885 3583 4:=B 0x904f09b0db12115518a1d021c25b2a22d631b35b3993dc41f45349c4db51a5595a05db62265f69d6e17237607a27e18a4 V1
set_option maxHeartbeats 0 in
lemma Md:G x 48330181485 3582 9:=Z (X ed s 39233935523 (M (H (U Ly) (H (U rC) (H (U rO) (H (U rQ) (H (U rR) (H (U rS) L))))))))
lemma Me:G x 7722845 3070 9:=B 0xc510618d1ce20f2512922d031935a39b3dd41e45c55759861f6606a16e37247628638a4 Md
set_option maxHeartbeats 0 in
lemma rT:G x 494260253 4094 8:=Z (X ed ej 2374622386404 (M (H (U Lz) (H (U rB) (H (U rI) (H qY (H (U qQ) (H qS (H (U F8) L)))))))))
lemma rU:G x 5244180 4087 4:=B 0x841061931d42162552982d73133543953d641745851659869c71e8228a4 V1
lemma rV:G x 3408717 4087 6:=B 0xe0510900cd10f1521941d72162532952d831a35d39c3d941b45e4974d551755761b65c69c6dd7a07e3822863 P1
lemma rW:G x 3146508 4087 4:=B 0x850c51061931d42172552982d63133543983d741645551655859869d6dd71e8238638a4 V1
lemma rX:G x 664694784 2043 8:=B 0x404a0960d011c16219c1cb21725129d2e331135d3943dd41a46049d4dc51d55a5995df61a69d7617a27e3822863 Mc
lemma rY:G x 14114165 3070 9:=B 0xc524b31935a39b3dd41c45e55761f6606a16e3722764863 Md
lemma rZ:G x 771943342 2047 8:=B 0xc0580860d211e1641d320c24d2992df3133543983d441a4604d652059c5e261f6606a46e27247617e28a4 rT
lemma sA:G x 7454720 4087 4:=B 0x170560930d51141581941d52172532962d83163533943d74154584954d751655761d65c69d6dd7a37e2823863 Dd
lemma sB:G x 460064448 3071 7:=B 0x170450910dd12314b1941e320e25a2a02e331635d3903dc42245a4d751655959f5df66269c7217618228a4 Dc
lemma sC:G x 971247168 3071 7:=B 0x170450910cb12315d1961cb2102a22dc31835d3923dc42445e4d751859f5d961f66369d6e27207637e4823 Dc
lemma Mf:G x 869010675 3055 8:=Z (X dr 2080 2210 (M (H (U qN) (H (U qV) L))))
lemma Mg:G x lw 3055 8:=B 0xd04e08f0d0111152 Mf
lemma sD:G x 7720989 3067 8:=B 0x805a0940ce11a16018c1de2182522a02e431235c39641c4624a44d952456259e5df61f65b6a46e271f7617a08a4 Mc
lemma sE:G x 5506389 4087 6:=B 0xe0500910cd10f1521941d62172532952d831a35c39d3d941b45e4964d669d7a07e2823 P1
lemma sF:G x 7456512 3831 7:=B 0x40440850c519c1d921d25b29a2de32235f3a33e142046449b4dc51a55d5995de6216626a06e371f764 rN
lemma sG:G x 7341824 3839 4:=B 0x4d0870d311915f1cf25529b2e13d441a46059c5e2763 Ma
lemma sH:G x 5591061 4087 6:=B 0x804a08b0c710914c1941d62172532952d831a35c39d3d941b45e49c4d951b55a59d5de61c65c69d7a07e2823 P1
set_option maxHeartbeats 0 in
lemma sI:G x 7722845 3831 10:=Z (X ed ij 0x8e58a38e5965 (M (H (U rW) (H (U rU) (H (U sA) (H (U rV) (H (U sE) (H sF (H (U sG) (H (U sH) L))))))))))
lemma sJ:G x 14114165 3831 10:=B 0xc618d1ce20f2522912d05586de864 sI
lemma sK:G eb 221511693 4095 5:=Z <| E y
lemma sL:G eb 620759397 4095 5:=B 0xc610618d1ce20f2522902d13133543953d84164576de71e8648a4 sK
lemma sM:G eb 49932 4094 4:=Z <| E 255
lemma P2:G eb 150995529 4094 4:=Z <| E 255
lemma sN:G eb 6543114624 4093 4:=B 0x804708a0c910b14c19a1d921c25b29d2de31a35939c3db41d45e4994da51b55c59d5de62065f6a26e1723764 P2
lemma V2:G eb 845 4094 4:=Z <| E 255
lemma sO:G eb 117440960 4093 4:=B 0x804a0870c910b14c19a1dc21925b29d2de31b35939c3da41d45e4994da51b55c59d5de61a65c69c7a07e2822 V2
lemma Mh:G eb 7633633728 4093 6:=Z (X y 2080 2145 (M (H sN (H sO L))))
lemma Mi:G eb kf 4093 4:=B 0x80490870cc10a14b19a1db21925e29c2dd32036139f3e44224634994da51b55c59d5de62165f6a06e3724762 sM
lemma De:G eb 40349206848 4093 6:=Z (X y 32 33 (M (H Mi L)))
lemma sP:G eb 13086229248 4093 4:=B 0xa0470880c910b14c19c1d921a25b29d2de31a35b39c3d941d45e4994da51b55c59d5de62265f6a06e17237647a17e2 P2
lemma sQ:G eb 845 4093 4:=B la V2
lemma sR:G eb 5368709445 4093 4:=B 0x704808a0c910b14c39051661f6606a26e1723764 P2
lemma sS:G eb 218104640 4093 4:=B 0xa0480870c910b14c19c1da21925b29d2de31935a39b3dc41d45e49c4da51955b59d5de61b69c7a2822 V2
lemma sT:G eb 201327372 4093 4:=B 0xa0470880c910b14c19c1d921a25b29d2de3103503904964d651661a65b69c7a27e2822 P2
lemma sU:G eb 83886405 4093 4:=B la P2
lemma Mj:G eb 13958644557 4093 6:=B 0x1004d08f0ce11115218a1ca3163533953d441745849c4d951b55a59d5de61c65c7a27e2 Mh
lemma sV:G eb 14176748352 4093 6:=B 0x441ca3504d665c7e2 Mh
set_option maxHeartbeats 0 in
lemma Mk:G eb 14176748365 4093 8:=Z (X d ij lr (M (H sP (H sQ (H sR (H sS (H sT (H sU (H Mj (H sV L))))))))))
lemma sW:G eb 687868480 4093 4:=B 0xa0480870cc10914b19c1da21925e29b2dd31d35a39e3db41c45949b4da51d55959e5dc7a28228648a4 V2
lemma sX:G eb 48318385005 4093 7:=Z (X d 32 32 (M (H Mj L)))
set_option maxHeartbeats 0 in
lemma Ml:G eb 49073359725 4093 9:=Z (X ed s 36046522403 (M (H (U sL) (H Mk (H Mi (H De (H sW (H sX L))))))))
lemma Mm:G eb 31625172800 3839 9:=B 0x1c04408a0e211615019b1ca2612952cf31a3623a13e041446249e4e05215645985e261d6646a16e37227607a27e3 Ml
lemma Df:G eb 40349206885 4093 7:=Z (X ep 32 32 (M (H De L)))
lemma Mn:G eb 486659904 3839 7:=B 0x1c04408a0d612215019b1ca2552a12cf31a3563953d442045649e5585a461d6626a16e47237607a37e4864 Df
lemma sY:G eb 7518056448 4063 6:=B 0x30440840c51061a11e22202632a42df3203633a23e441f46149b4dc51a55d59e5d961a65d69c6de7a27e4823 De
lemma V3:G eb 16110120975 4063 8:=Z (X dr 32 33 (M (H sY L)))
lemma Dg:G eb gb 4063 8:=B 0xc610624c28c3d24125585986de71e8648a4 V3
lemma Mo:G eb 41876093415 4063 8:=B 0xc61061931d42152582962d73d24125575986de71e8648a4 V3
lemma Mp:G eb 25081939392 3839 8:=B 0x1a0880e010e15419b26128f2d531c3603a13e242245649e5645a461d6606a16e37227647a2 Mk
lemma sZ:G e 57358 4095 3:=Z <| E 511
lemma u6:G e 90134 4094 4:=Z <| E 255
lemma Dh:G e 24966 4094 4:=Z <| E 255
lemma Mq:G e 1597446 4094 4:=B 0x1931d42152562972d8 Dh
lemma tA:G e 5767190 4094 4:=B 0x8520b3133543973d641545869d823 u6
lemma Mr:G e 3670030 4094 4:=B 0x840c520a24b3133543963d741545851755769c6dd822863 u6
lemma tB:G e 3727374 4094 6:=Z (X y iq 141409 (M (H Mr (H Mq (H (U sZ) L)))))
lemma Ms:G e 5857302 3838 7:=Z (X ip iq 141474 (M (H (U tA) (H (U Mq) (H (U u6) L)))))
lemma tC:G e 318844928 4091 4:=B 0xf04d08e0d011115218e1cf20d2502912d231b35939a3dc41d45e49b4d951a55c59d5de61a65b7a17e1 u6
lemma tD:G e 7516193216 3935 3:=Z <| E 511
lemma tE:G e 2662410 4094 4:=Z <| E 511
lemma tF:G e 3407885 4094 4:=B 0x20840c518820a24b3143533963d741545851755761a69c6dd7a0822863 u6
lemma tG:G e 117440960 4079 4:=B 0x1c05a0990dd11b15e19d1da21c25b2992de31b35a39d3d941c45e4994da51b55c59d5de61c69c6dd7a2822863 u6
lemma tH:G e 238551040 4079 4:=B 0x1905a09c0dd11b15e1991da21d25b29c2de3133543963d74154584994da51b55c59d5de69d6dd822863 u6
lemma tI:G e 340869120 4091 4:=B 0xd04f0910ce1101521991db21d25a29c2de3133553973d44164584d651655765d69c7e1823863 Dh
lemma tJ:G e 5857280 4091 4:=B 0xd04f0910d010e15218d1d120e25028f2d23133553973d64144584d551765b69d7e1823 u6
lemma tK:G e 5058560 4091 4:=B 0xf04d0910d010e1521911cf20e25028d2d23153533973d641445861b65b69d7a17e1823 u6
lemma tL:G e 5326080 3839 4:=B 0x304f0950db1091611951cd2132592952df3133513973dd4154634974d555a5e061b65d69d7627a17e3823 u6
lemma tM:G e 6442451334 3839 4:=B 0xf0610d510915b18d1df20f25328d2d930e3603a13d441f45a4944e25a25dc61f6636a16e27207607a37e4 u6
lemma tN:G e 255591360 3823 7:=Z (X jp 2080 2210 (M (H (U tH) (H (U tG) L))))
lemma Mt:G e 5858710 3837 7:=B 0x4d0870d311915f18d1ce20e25429a2e03133503943d641c4624994dc51a55759d5e365c69d7617e2822863 tN
lemma tO:G e 455 3838 3:=B 0xd04f08e0d01111521c93133553943d64174584994db51a55c59d5de61f6616a06e27237647e1 tD
lemma Mu:G e 3933135 3838 7:=Z (X fd iq 145570 (M (H (U Mr) (H (U tF) (H tO L)))))
lemma tP:G e 23622411670 3837 7:=B 0x2104f0890c911515b1a31d120b2552972dd31f35f3a33e14134594a04df52056359f5da6226616a06df72375f7a47e2823 Mu
set_option maxHeartbeats 0 in
lemma Mv:G e 23628178838 3837 9:=Z (X ln fi 8788260 (M (H (U tL) (H (U tM) (H Mt (H tP L))))))
lemma Mw:G e 23997277568 3837 9:=B 0x1905a09b0dc11d15e Mv
lemma tQ:G e 289738752 4091 4:=B 0xe04d0910cf11015219a1d921d25b29c2de3143533973d541645849469c6dd7a0823863 Dh
lemma tR:G e 385971648 3067 7:=B 0xd04f0910ce1101521c920b24b3513904994db51d55a59c5de65d69c7e1823863 Mu
lemma tS:G e 323825664 3067 7:=B 0xf04d0910d010e1521911cf20e25028d2d23153533973d641445849b4d951d55c59a5de61b65b69d7a17e1823 Ms
lemma tT:G e 374956032 3067 7:=B 0xd04f0910d010e15218d1d120e25028f2d23133553973d64144584994db51d55c59a5de65d69d7e1823 Ms
lemma tU:G e 5591040 3071 4:=B gl tE
lemma tV:G e 5592384 3071 6:=B gl tB
set_option maxHeartbeats 0 in
lemma Mx:G e 392000960 3067 10:=Z (X ek fq 0x8e58a28a5965965 (M (H (U tK) (H (U tJ) (H (U tQ) (H (U tC) (H (U tI) (H tR (H tS (H tT (H (U tU) (H (U tV) L))))))))))))
lemma tW:G e 392000960 4023 10:=B 0x1005c08a11616218f1db2952e135941345f4dd5e3760 Mx
lemma My:G iu 1235 4094 4:=Z <| E 255
lemma tX:G iu 187432960 4087 4:=B 0x140530950d711615819a1d921b25d29c2de3133543953d64174584994da51b55c59d5de61a6dd7a0863 My
lemma tY:G iu 10907811840 3583 4:=B 0x1c0620840ca11615019a1e02222602942ce31935f39c3da41345949b4e15205625a05dc61d6636a26e17207627a27e4823 My
lemma V4:G iu 11998593024 3575 7:=Z (X y 2080 2210 (M (H (U tX) (H (U tY) L))))
lemma tZ:G iu 596379840 3965 7:=B 0x60460c61061921cd20f24e2902d132435f3a13e04224634a24e352156459f5e06206626a16e372475f V4
lemma uA:G iu 839068800 3965 7:=B 0x50460850c61971d82132542952d632336439f3e04214624954d65175586216626a36e471f760 V4
lemma uB:G iu 323749056 3965 7:=B 0x50450c51911cd20f24e2902d232335f3a13e04224644a04e252156359f5e461f6606a16e27237647a37e3863 V4
lemma uC:G iu 13315200 3965 7:=B 0x50460850c619d1de21925a29b2dc32336439f3e042146249b4dc51d55e5995da6216626a36e471f7607a17e2823864 V4
lemma uD:G iu lw 3965 10:=Z (X dr fi 9054370 (M (H tZ (H uA (H uB (H uC L))))))
lemma uE:G jg 798723 4094 4:=Z <| E 255
lemma uF:G jg 51118083 4094 4:=Z <| E 511
lemma uG:G jg 85196805 4094 4:=B 0x431c931935b39a3dc41d45e4d57e1 uE
lemma uH:G jg kj 4094 6:=Z (X y 2080 2145 (M (H uF (H uG L))))
lemma uI:G jg 374956032 4091 6:=B 0x1104e08f0cd1101521901ce20f25128d2d249755761d6dd7a3863 uH
lemma uJ:G jg 25088061440 4091 8:=Z (X dr 32 33 (M (H uI L)))
lemma uK:G jg 1022607420 3839 8:=B 0x1904d0990c711315f19a1ce20d24e2942e031b34f3993db41546149e4e151f5605985e461d65f69e6e17247637a17e3864 uJ
lemma Sm:G ev 2275 4095 3:=Z <| E 511
lemma Sn:G ev 340869120 4095 3:=Z <| E 255
lemma So:G ev 7454720 4095 3:=B 0x1005108d0ce11214f1961d72132542982d530e3523903d14944d851655761c65d69c6dd71e7a27e38228638a4 Sm
lemma Sp:G ev 477216768 4095 5:=Z (X y 32 33 (M (H So L)))
lemma Ar:G ev 352408896 4095 3:=Z <| E ip
lemma Sq:G ev 477102108 4095 3:=B 0xa04708b0c810914c1881ca3163533973d44154584944d661c65c69d7a27e2823 Ar
lemma Sr:G ev 477216796 4095 6:=Z (X d 2080 2208 (M (H Sp (H Sq L))))
lemma S4:G ev 357912576 4095 4:=Z (X y 32 32 (M (H Sn L)))
lemma Ss:G ev 13962104832 4095 4:=B 0xc524b3d155761f6606a16e3722764 S4
lemma Su:G ev 22554169344 4095 4:=B 0x61f6606a16e2723764 S4
lemma Sv:G ev 494260224 4095 6:=B 0x4708d0d311915f20e25429a2e03d541b46159c5e2763 Sr
lemma Sw:G ev 7518056448 4095 3:=B 0x440840c518d1d020e25128f2d23133563943d74154584d551755761f6626a06e37217647e3822 Ar
lemma Hf:G ev 16110120960 4031 6:=Z (X d 2080 2209 (M (H (U Ss) (H (U Sw) L))))
lemma Sx:G ev 27269529600 4095 3:=B 0x841931d42162552972d831935a39c3db41d45e61f6606a26e1723764822 Ar
lemma Sy:G ev 24702185472 4031 6:=B 0xc524b3d15576dd863 Hf
lemma Sz:G ev 22906490880 4031 5:=Z (X ep 2080 2080 (M (H (U Su) (H (U S4) L))))
lemma Ta:G ev 25088061440 4031 7:=Z (X dr iq 137250 (M (H (U S4) (H Sy (H Sz L)))))
lemma Tb:G ev 33814343680 4023 9:=Z (X dq fi 8804514 (M (H (U Hf) (H (U Sv) (H (U Sx) (H (U Ta) L))))))
lemma Tc:G ev 66537902080 4023 9:=B 0x461cc3524d865e7e4 Tb
lemma Hg:G ft 4526097 4094 4:=Z <| E 255
lemma Hh:G ft 39738149184 3831 7:=Z <| E ip
lemma Td:G ft 55848209664 3831 7:=B 0x50450c518b1cb24b3113513d14974d755761d65d6dd7a37e3863 Hh
lemma Te:G ft 1835456 3839 4:=B 0x904308f0db11516118a1db21025c2962e231c35039c3d941345f49b4dc51955a59c5e061a6dd7637a27e1822863 Hg
lemma Tf:G ft 1597824 4087 4:=B 0x140530960d71151581931d42172552962d830e3903d149461a69c6dd7a0822863 Hg
lemma Hi:G ft 1864128 3831 7:=Z (X y 2080 2210 (M (H (U Te) (H (U Tf) L))))
lemma Tg:G ft 5506389 3831 7:=B 0x1104d08f0ce1101521901d120f24d28e2d230e3503d14974d755761d65d6dd7a37e3863 Hi
lemma Th:G ft 13897077 3831 8:=Z (X ep 32 32 (M (H Tg L)))
lemma Ti:G ft 10385856 3831 8:=Z (X d 32 32 (M (H Hi L)))
lemma Tj:G ft 22554084693 3831 8:=B 0x80940ce11a16021324d2992df31935a3973d141d46355759b5e16dd762863 Ti
lemma Hj:G ft 56922213749 3831 10:=Z (X dr fi 8788130 (M (H Hh (H Td (H Th (H Tj L))))))
lemma Tk:G ft 42540468672 4029 10:=B 0x140880ce11a16019524f29b2e131641c4625995df763 Hj
lemma Tl:G fg 910 4095 3:=Z <| E 511
lemma As:G fg 3670926 4094 6:=Z (X y 32 34 (M (H (U Tl) L)))
lemma Tm:G fg 10119552 4091 6:=B 0xd04e08f0d211015124c28c3d14125585986de71e8648a4 As
lemma At:G fg 40812308864 4091 7:=Z (X fd 32 32 (M (H Tm L)))
lemma Tn:G fg 74898 4094 4:=Z <| E 255
lemma To:G fg 5591040 3839 4:=B 0x30550890db10f1611891d325928d2df30f3573dd46349555a5e061b7627a1 Tn
lemma Tp:G fg 9850917 3839 6:=B 0x90550cf11b1611d324d2992df3133543953d441a46049f4d852156059e5e461f6606a16e47247627e28a4 As
lemma E9:G fg 14110773 3835 8:=Z (X ep 2080 2147 (M (H (U To) (H (U Tp) L))))
lemma Tq:G fg 39738298405 4087 7:=B 0x80490870ca10b14c1891c93143553933d64174584954d561a65b7a07e1 At
lemma Tr:G fg 6817434 4094 6:=B 0x8520b39151769d823 As
lemma Au:G fg 6923930 4094 7:=Z (X ep 32 32 (M (H Tr L)))
lemma Av:G fg 988282938 2047 7:=B 0xc0460920d811e16418b1de21125729d2e331e3643a43d441a4604974d851859c5e261d66369e75f7a3824 Au
lemma Ts:G fg 61203517497 2043 8:=B 0x230600a40e111f16218b20c24c3113923d249f4e05225645a35e16236606a16e271f764824864 E9
lemma Tt:G fg 45097331370 2015 8:=B 0x20540a00da10814e1941d321f2592942cd30e3583a43de41849a4d652255c5995de6206626a16e171f7647a2823 E9
lemma Tu:G fg 14377014 2043 8:=B 0x170530980d611415518b1cb20c3113513924944d761d65d69e7a37e3824 E9
lemma S5:G ew 2665 4094 4:=Z <| E 255
lemma Tv:G ew 2665 4095 3:=Z <| E 255
lemma Tw:G ew 604129536 4095 3:=B 0x90430950db12114f18c1cf21825e2a42d23123583933d941f4d555a5a061e65b7227a47e1 Tv
lemma Tx:G ew 620910912 4093 5:=Z (X y 32 33 (M (H (U Tw) L)))
lemma Aw:G ew 3185 4030 3:=Z <| E 511
lemma Ty:G ew 83906565 4030 3:=B 0x470930df10d1591931c921526128f2db3133553943e041545a49f4e15165625a05dc61f6616a06e3722762823864 Aw
lemma Tz:G ew 153354816 4031 4:=B 0x1305308d0c711f1591961d62102a22dc3143533933d642045a4955a15db62165f6a06e27237637a07e18a4 S5
lemma Ua:G ew 2396736 4031 4:=B 0x130530990c711f14d1961d621c2a22d031435339a3d64204534954d951b55c5a15da62165f69d6e27237607e18a4 S5
lemma Ub:G ew 150995529 4031 4:=B 0x4d0930c711f1591d02162a22dc39442045a5a15db61f6606a16e27237638a4 S5
lemma Uc:G ew 37449 4031 4:=B 0x530990c711f14d1d621c2a22d031335439a3d64204544994d551b55c5a15da61f66169d6e27237607e18a4 S5
lemma v9:G ew 218157901 4030 7:=Z (X fd iq 145570 (M (H (U Ub) (H (U Uc) (H Ty L)))))
lemma Ud:G ew 15267324800 3935 7:=B 0x2005f0a10e212316418830e49f4e05215625a35e461a7a0 v9
lemma Ue:G ew 562434048 4023 3:=B 0x130530870df11914d1981cd20c26429e2d23143533943e041a4534954d856159b62165f6a46e27227607a47e1863 Aw
lemma Uf:G ew 85217280 4023 3:=B 0x130530870df10d1591951d526128f2db3143533953e041345a4964df5215625a05dc62065f6a16e37227627a3864 Aw
lemma Ug:G ew 630607872 4087 5:=B 0x1931d42152562972d8 Tx
lemma Ax:G ew 698784320 4023 7:=B 0x130540980d611515720c28c31935a39e3dc41b45d51759869d71e8248a4 v9
lemma Uh:G ew 221565760 4023 7:=B 0x130540950d6117158 v9
set_option maxHeartbeats 0 in
lemma Hk:G ew 766958400 4023 9:=Z (X ek ej 2303806814500 (M (H (U Tz) (H (U Ua) (H (U Ug) (H Ue (H Uf (H Ax (H Uh L)))))))))
lemma Ui:G ew 11811205835 4030 7:=B 0x431c934f4d561f6616a06e2723764 v9
lemma Hl:G ii 12483 4094 4:=Z <| E 255
lemma Hm:G ii 47994372096 3807 7:=Z <| E ip
lemma Uj:G ii 238608384 3963 7:=B 0x450851061cb20b28c31f3633a03e24244614994dd51a55c59e5db65e69d7e4823 Hm
lemma Uk:G ii 45108166656 3583 4:=B 0x160620840ca11015c1941e022226028e2da31836439c3da41245e4df51655f5985d961f6616a06e27227607e3864 Hl
lemma Ul:G ii 10740080640 4087 4:=B 0x160540930d51171581a21e021f2612a32e43103904955166216606a26df723764 Hl
lemma Um:G ii 45108338688 3575 7:=Z (X y 2080 2210 (M (H (U Uk) (H (U Ul) L))))
lemma Un:G ii 234938382 3963 7:=B 0x704b0880ca10c1491931d72142562982d531f3633a03e24244614994dd51a55c59e5db7e4823 Hm
lemma Uo:G ii 6922266 3963 7:=B 0x704b0890c810c14a1991dd21b25a29e2dc31935c39b3de41a45d4994da51b55c59d5de61f6636a16e07247627e4863 Um
lemma Up:G ii 511303710 3963 10:=Z (X dr iq 141474 (M (H Uj (H Un (H Uo L)))))
lemma Uq:G jx 2359881 4094 4:=Z <| E 255
lemma Ur:G jx 37449 4093 4:=Z <| E 511
lemma Us:G jx 20805 4093 4:=B 0x904808a0c710b14c18f1ce21024d2912d23153543963d341745849551661b69c7a1822 Uq
lemma Ut:G jx 54093 4093 6:=Z (X y 2080 2145 (M (H Ur (H Us L))))
lemma Uu:G jx 45108169344 4063 6:=B 0x160530940d81151571a21df2202642a12e332436239f3e34204614984d65185576236646a26e171f7607a17e3824863 Ut
lemma Uv:G jx 62292471424 4063 8:=Z (X dr 32 33 (M (H Uu L)))
lemma I7:G fe 14680120 4094 4:=Z <| E 255
lemma Uw:G fe 108160 4093 4:=B 0x704908c0ca10b1481cc20c3133553983d64174544d851865b69e7e1824 I7
lemma Ux:G fe 419432000 4093 4:=B 0x804908c0ca10b1471891cc30e34f39249a4db51e55c59d5d961b65e7a07e1824 I7
lemma Uy:G fe 30064885760 4091 4:=B 0xd04e0920d010f15118d1ce2112502922cf49f4e05245625a15e361f6606a36e2724761 I7
lemma Ay:G fe 108160 4091 4:=B 0xd04f0920d010e15118d1d221125028f2ce3133553983d641445765b69e71e7e18248a4 I7
lemma Uz:G fe 184594432 4091 4:=B 0xf0510920d010e14d1921ce20d2502912cf35149b4dd51e55c59a5d961e69e7a17e3824 I7
lemma Hn:G fe 1625 3582 3:=Z <| E 511
lemma Az:G fe 116480 4091 4:=B 0xd04e0920d010f15118d1ce2112502922cf3133543983d641545751859869e71e8248a4 I7
lemma Va:G fe 15032442880 3579 3:=B 0xf04d0910d010e1521a11df2232622a02e431134f4a34e152056259f5e462066369f6e2721764 Hn
lemma Vb:G fe 32212379520 3579 8:=Z (X d fi 9582819 (M (H (U Uy) (H (U Az) (H (U Ay) (H Va L))))))
lemma Vc:G fe 31146116928 3575 8:=B 0x21883143533953d641745861a7a0 Vb
lemma Vd:G fe 453097152 3581 7:=Z (X jp 2080 2210 (M (H (U Ux) (H (U Uw) L))))
lemma Ho:G fe 234938368 3579 3:=B 0xe04d0910d010f15219a1d921d25c29b2de4994da51b55c59d5de61a69d7a0823 Hn
lemma Ve:G fe 453097152 3579 7:=B 0x4518d1d120f25028e2d24d765d7e3 Vd
lemma Ba:G fe 503441280 3579 7:=Z (X fd iq 145570 (M (H (U Az) (H (U Ay) (H Ho L)))))
set_option maxHeartbeats 0 in
lemma Vf:G fe 520222656 3579 9:=Z (X ln s 35996977444 (M (H (U Uz) (H (U Az) (H (U Ay) (H Ho (H Ve (H Ba L))))))))
lemma Hp:G ld 201327360 1425 3:=Z <| E 15
lemma Vg:G ld 436209306 1425 5:=Z <| E y
lemma p6:G ld 234881934 1425 6:=Z (X y 32 34 (M (H Hp L)))
lemma S6:G ld 503318430 1425 8:=Z (X ep iq 141601 (M (H p6 (H Hp (H Vg L)))))
lemma Vh:G er 83886400 2247 3:=Z <| E 15
lemma Hq:G er 167772170 1955 3:=Z <| E 15
lemma Vi:G er 201326604 647 3:=Z <| E 15
lemma Vj:G er 201326604 1955 3:=Z <| E 15
lemma Vk:G er 201327360 1739 3:=Z <| E 15
lemma Vl:G er 13086228480 2477 3:=Z <| E 15
lemma Hr:G er 199728 1235 3:=Z <| E 511
lemma Vm:G er 553785408 1235 3:=Z <| E 511
lemma Vn:G er 805503024 1235 3:=Z <| E 511
lemma Vo:G er 155686 2262 4:=Z <| E 255
lemma Bb:G er 83906880 3155 4:=Z <| E 255
lemma Bc:G er 335626260 3155 4:=Z <| E 255
lemma Vp:G er 10905190410 2477 4:=Z (X 255 32 32 (M (H (U Hq) L)))
lemma Vq:G er 203889 1363 5:=Z (X y 32 33 (M (H (U Hr) L)))
lemma n7:G er 218104653 1739 7:=Z (X y iq 145635 (M (H (U Vh) (H (U Vi) (H Vk L)))))
lemma t9:G er 15267266574 2477 7:=Z (X y fi 9058531 (M (H (U Hq) (H (U Vj) (H Vl (H Vp L))))))
lemma Vr:G er 162279 2262 7:=Z (X d 32 34 (M (H Vo L)))
lemma Vs:G er 352408917 3155 7:=Z (X jp 2080 2210 (M (H Bb (H Bc L))))
lemma Vt:G er 620910949 3155 7:=Z (X d 32 34 (M (H Bb L)))
lemma Vu:G er 822287473 1363 7:=Z (X d fi 9320673 (M (H Vq (H (U Hr) (H (U Vm) (H (U Vn) L))))))
lemma Vv:G er 872631604 3155 7:=Z (X d 32 34 (M (H Bc L)))
set_option maxHeartbeats 0 in
lemma Vw:G er 889412981 3155 9:=Z (X eg jo 613554273 (M (H Vs (H Vt (H Vv (H Bb (H Bc L)))))))
lemma Bd:J ky 4095 5:=n <| E y
lemma Vx:J lg 4095 5:=B 0x61a31478e0204821883427d469d3978110a350520b6dd3c58570d156324b75d4638c51575d12cb Bd
lemma Vy:J 7633661959 4095 6:=n (X fd 32 32 (k (N Bd v)))
lemma Vz:J 54774205632 4095 6:=B 0x6233240204a11a264b34c7e20484c91ca6973980892166dd3de8630cb55725d75114c2d1705 Vy
lemma Wa:J 117440519 4095 3:=n <| E 511
lemma Wb:J 18538824768 4095 3:=B 0x6233207a10214a21a464b3487c90644ca1cc69d38b81d0a351c21e6d13cc84b0de54c2527454648e315d5c52dd71742310b Wa
lemma Wc:J ko 4095 3:=n <| E 255
lemma Wd:J 11811205120 4095 3:=B 0x60f78e0124901916610644e21e309e51c21d6de3d28640c65462451582d7117 Wc
lemma z3:J 13958696973 4031 6:=n <| E y
lemma We:J 16106188815 4031 7:=n (X fd 32 32 (k (N z3 v)))
lemma S7:J 53435436096 4031 6:=B 0x60d78700748764e7c80484c869239e80c0a45062186d13dd84b0e35452578d814c89710b z3
lemma i4:J ko 4031 4:=n <| E 255
lemma Wf:J 35987128353 4031 4:=B 0x60d78101365235e7c60584e41cc69e3928180a450620c6d23de8640c655824c8c6158711885117 i4
lemma C5:J 53435436145 4031 7:=n (X fd 2080 2208 (k (N S7 (N Wf v))))
lemma Hs:J 40349204517 3823 7:=n <| E ip
lemma Wg:J 798723 4031 4:=B 0x7817c28038448c6885 i4
lemma Wh:J 1331205 4031 4:=B 0x79301365b34f7d50614c31c98030958560d68d8158897117 i4
lemma Wi:J 5368729605 4031 4:=B jd i4
lemma F0:J 28679 4031 4:=n <| E 255
lemma Wj:J 1863680 4031 4:=B jd F0
lemma Wk:J 54774205632 4087 7:=B 0x61431579701349619835b7dd0544dc1de8110955102128450d62468cb158117 C5
lemma Wl:J 1597446 3839 4:=B 0x61b30378f0214951893427c23a18033c48444468c6405885 i4
lemma Wm:J 1331205 3839 4:=B 0x61b30379502148f18965b3617cf0554c31c93958030953c48560d64468d8158405897117 i4
lemma Wn:J 85196805 3839 4:=B 0x60f30379502149b1896433617db0554cf1c96a13958150956d03c48560d67524468d8158711405897117 i4
lemma Wo:J md 3839 4:=B 0x61b30378f0154a118965b3557c30614cf1c93a18150953c48440d64468c6158405885117 F0
lemma Wp:J 100687878 3839 4:=B 0x62130378f01549b1896603427c205468f3958030956e23c48440d67644468c6158723405885117 i4
lemma Wq:J 28679 3839 4:=B kt F0
lemma Wr:J ky 3839 6:=B 0x62130378f01b4951896623447d005c4d61ca69039c8040a251620a7644468c6723405885 z3
lemma Ws:J kj 3839 6:=B 0x60f30379501b4a11896503447d605c4e21ca6833836c43c47524468d8711405897 z3
set_option maxHeartbeats 0 in
lemma I8:J 119304199 3839 8:=n (X d ij lr (k (N Wl (N Wm (N Wn (N Wo (N Wp (N Wq (N Wr (N Ws v))))))))))
lemma Wt:J 664694823 3839 9:=n (X ek 32 32 (k (N I8 v)))
lemma Wu:J 42540625920 2047 9:=B 0x7817c269e3928060a451820c844885 Wt
lemma Ht:J 218103821 4031 4:=n <| E 255
lemma Wv:J 53261 4031 4:=n <| E 511
lemma Be:J 11995754496 3951 5:=n (X y 32 33 (k (N (S Wd) v)))
lemma Bf:J 47982837804 3567 5:=B 0x6223247a10214a01a365c35e7db0624dc1dd6903928120a451e2116c43c68640d25642457644582d7705417897117 Be
lemma Hu:J 49073356845 3567 8:=n (X ep 32 34 (k (N Bf v)))
lemma Ww:J 218157069 4031 6:=n (X y 2080 2145 (k (N Wv (N Ht v))))
lemma Wx:J 48318566445 4091 8:=B 0x6223247a00204a11a36443467c24c31c56903928060a45122113de84455e25d4582d7417885 I8
lemma Wy:J 11814088704 4031 6:=B jd z3
lemma Hv:J 11998638080 4031 7:=n (X d 32 32 (k (N Wy v)))
lemma Hw:J 62159588928 4079 7:=B fx Hv
lemma Bg:J 62159588985 4079 8:=n (X ed 32 32 (k (N Hw v)))
lemma Wz:J 822086720 4079 4:=B 0x61a31a79e01b49d19c64835c7cc0494cb1ca69c38a81208a5112106cc3de8640d256326444c8c65c570b40b88510b i4
lemma Xa:J kf 4079 4:=B 0x61a31a79b01e49c19d64835d7c904c4ca1cb6893890a45222236dd3cb8630d254b25174c44c5cc2c571158b F0
lemma Xb:J 53435436096 4015 7:=n (X y 2080 2210 (k (N (S Wz) (N (S Xa) v))))
lemma Hx:J kf 4031 4:=B 0x60d78748765235e7cc0464e41d869e39281808650c2246d23de8640c655824c8cc5cc71188b58b i4
lemma Xc:J 35995779072 4031 4:=B 0x60d79365235e7d80464e41cc69e39282408651820c6d23de8580c656424c711897 i4
lemma Xd:J 85196805 4031 4:=B 0x60d79301364f35b7d50614c31c98030956d08560d67528d8158711897117 i4
lemma Xe:J 187478027 4031 7:=B 0x7817c28038448c6885 Hv
lemma Xf:J 3461120 4031 4:=B 0x1365b34f7e10554c31c969c39082209650420a0d6158117 F0
lemma Xg:J 45067 4031 4:=B 0x69c39082208451620a F0
lemma Xh:J 2928651 4031 6:=B 0x78101365b34f7c30554e11c98150958440d68c6158885117 z3
lemma Xi:J 3461133 4031 6:=B 0x7937d48158568d8897 z3
set_option maxHeartbeats 0 in
lemma Hy:J 3993615 4031 8:=n (X d ij lr (k (N Wh (N Wj (N F0 (N Wg (N Xf (N Xg (N Xh (N Xi v))))))))))
set_option maxHeartbeats 0 in
lemma Hz:J 255651855 4031 9:=n (X ed s 34922703140 (k (N Xd (N Ht (N Ww (N (S Bd) (N Xe (N Hy v))))))))
lemma Xj:J 323749056 4093 6:=B 0x60930b78700848a18c64f3517cb0514d01d269539780a0905162186d63dd8580d725e4638cc14b405 z3
lemma I9:J 7516221447 4031 5:=n (X 16383 32 32 (k (N Wi v)))
lemma Xk:J 834931776 4093 5:=B 0x60830b78c00748918a6543577d80494d51d669539d81e09621c6d73d18520cb55d25175846314c2e3717405 I9
lemma Xl:J 4981952 4093 4:=B 0x60930b78700a48818c6553577c80561d839d80909c21e6dd3d184b0d15572524638cc14b405 i4
set_option maxHeartbeats 0 in
lemma Xm:c4 fs (u 4029) 9 []:=K6 [] (show J fs 4029 9 from n (X eg ej 2512062130530 (k (N (S S7) (N (S Wb) (N (S Vz) (N (S Hx) (N (S Xj) (N (S Xk) (N (S Xl) v))))))))))
lemma J0:J 44023585344 2045 6:=n <| E y
lemma Ia:J 46171077312 2045 7:=n (X fd 32 32 (k (N J0 v)))
lemma Xn:J 38177343680 4023 7:=B 0x6213247a00224a31a064934c7c804a4cb68f39280c0905112246d23de8640d255d24c7514588cb15d5d72e3711117 Ia
lemma Xo:J 869010624 4023 7:=B 0x61130b79d02348519765234c7de0644c61d868f3898090895096cc3d88520de56424674b4578d115d5e32c572342388511758b Ia
lemma Xp:J lg 4023 6:=B 0x61132379d00548b19764f3617db0434c91d56903a281c08450a21654a76345d8d11455d72cb58b J0
lemma Xq:c4 fs db 9 [4032]:=m4 eg fi 9050209 (N (S Wk) (N Xn (N Xo (N Xp v))))
lemma Xr:J 38177343680 4063 7:=B 0x6213240204a21a364934c7e30484ca1cb69539882208a5162176d63de0d725d75814c2d110b We
lemma Xs:J lg 4063 6:=B 0x6213230204a21a464f3517e30514d01d26953978220905162186d63dd0d725e75d4458e31515d72d171740b z3
lemma Xt:J 41439879168 4079 5:=B 0x31a79b01e49c19d7cf0524d01d10a45222236de3d28640c65462451582d7117 I9
lemma Xu:J 40349204480 4079 4:=B 0x61a31a79b01c49e19d66035b7e10624e41e33a10905122116e23e25462457644642d7723423 i4
lemma Xv:J 42530402304 3823 7:=n (X fd 2080 2209 (k (N (S Xt) (N (S Xu) v))))
lemma Xw:J 54774205632 3999 7:=B 0x62330b79701d49118566434c7d805e4d21c66973858110a350b21d6d13dd84b0d75452637584468c65cc70b42388558b Xv
lemma Xx:c4 fs (u 3999) 9 [4032,j]:=m4 eg fi 8792162 (N (S S7) (N (S Xr) (N (S Xs) (N Xw v))))
lemma Xy:c4 fs (u 4015) 9 [4032,j,l]:=m4 eg 32 33 (N Xb v)
lemma Xz:J 289670208 4031 4:=B 0x60d79301348765135d7d70634cb1c569d39180b0975052236d13dd8450cb56325775d4518e31455d72cb71189711758b i4
lemma Ya:J 53448281152 4031 7:=B 0x130540950d6158117 C5
set_option maxHeartbeats 0 in
lemma Yb:c4 fs cz 9 [4032,j,g,l]:=m4 eg s 36046784802 (N S7 (N Hx (N Xc (N (S Vx) (N Xz (N Ya v))))))
lemma Yc:c4 fs cz 9 [4032,j,l]:=k8 g Xy (k9 Yb)
lemma Yd:c4 fs cz 9 [4032,j]:=k8 l Xx (k9 Yc)
lemma Ye:c4 fs cz 9 [4032]:=k8 j Xq (k9 Yd)
lemma Yf:c4 fs cz 9 []:=k8 4032 Xm (k9 Ye)
lemma Ib:J fs 4031 9:=D4 Yf
lemma Ic:J 55616683200 3967 9:=B 0x61a3027a001448e1883540543830953c40d6446158405117 Ib
lemma Yg:J 59978776000 3967 10:=n (X ez 32 32 (k (N Ic v)))
lemma Yh:J 55616683251 4093 10:=B 0x6233240214a21a064b34c0494ca6853865046d73d8751 Yg
lemma Yi:J 822086720 4093 4:=B 0x60830b78c00948718a35d7de05b4c81dc69d39181209150b2106de3e38640d254c26475d4458c61515e32c541710b i4
lemma Yj:J 40349204480 4063 4:=B 0x6203247a10224a11a335e7db05c4db1dd69e3928120905242113c68465462454582d7417897 i4
lemma Yk:J 5452595205 3839 4:=B 0x60f3037a101549b1896433557e105b4cf1c96953950956d03c40d6752446158711405117 i4
lemma Yl:J 5368729605 3839 4:=B jh i4
lemma Ym:J fs 4093 9:=B 0x60b30978800a48c6633610624e46910905126c5546757 Ib
lemma Yn:J 38177484800 4063 8:=B 0x6213247a20204a21a364f3527d00524e41d16953988160a45222176e23de0d825d7644468d82c5717405897 Hy
lemma Yo:J 29451202560 4063 9:=B 0x6223237a10214a01a46563577d50551d86903918110a35172123dd85d0dd25e75d4458e31515d72d140b885 Hz
lemma Id:J 20724920320 3071 8:=B 0x7817c269d3918050a351720b6dd3d18630c555724b75d4518c51635d72cb I8
lemma Yp:J 6543114246 3839 4:=B 0x60f3037a101549b18964e3420546833956d03c40d6752446158711405117 i4
lemma Yq:J 6444023814 3839 4:=B kt i4
lemma Yr:J 7633661959 3839 7:=B 0x60331579b02148918f6443567dc0624ca1d068639881e0a450c2126c53d785d0e354b25175d4518e31455d72cb C5
lemma Ys:J 7635468295 3839 7:=B 0x60330f79b0214891956443507dc0624ca1d668639281e0a450c2186c53d185d0e354b2575cc58b C5
set_option maxHeartbeats 0 in
lemma N4:J 7635496967 3839 9:=n (X ln ej 2303789779232 (k (N I8 (N Yk (N Yl (N Yp (N Yq (N Yr (N Ys v)))))))))
lemma Yt:J 38177484835 2047 9:=B 0x7817c269e3928060a451820c6de3d28640c655824c8c6885 N4
lemma Yu:J 37590282240 2039 7:=B 0x61431a78e02048218865535b7cf0614c31c969839e8120a450620c6d63d68560d67524648c6158717417897117 Hs
lemma Yv:J 40812150822 2039 7:=B 0x61431a78202048e18864e35469839e8060a451220c6d63d6844752458717417885 Hs
lemma Yw:J 40812306432 4087 5:=B 0x6133147950184961976547cf0524d01d16950a45222236d60de25d7582c5717 I9
lemma Yx:J 37590138915 4087 5:=B 0x6153147930184961976433427d80464c41c56a13988160a45222236d63e40de25d7584468d82d1723405897 I9
lemma Yy:J 9318400 4087 4:=B 0x61531479801619764f7d20501d181e09c21d6de3d28640e45582638c62c5885 i4
lemma Yz:J 38664142884 2047 4:=B 0x61e32479801248618c65b3617d504f4c31c969e3988060a451220c6de3d28640c655824c4648d8158423897117 i4
lemma Ie:J kf 2047 4:=B 0x61232478c00649e19866434c7d80464d21de68c39881e0865242126d83de8520c654c26471142388b58b i4
lemma S8:J 40349206885 2045 7:=n (X jp 32 34 (k (N (S Ie) v)))
lemma Za:J 39738298405 2039 7:=B 0x60d48764e4c868f5096d054a7525cc71158b S8
lemma Zb:J 10383399 2039 7:=B 0x60d31078e00f49119265035c7d005b4dd1de68f3848045052063e25632647514638dd1455d72d772342358b S8
lemma Zc:J 9961510 4087 4:=B 0x6133147980164951976563427c60444c31c569539681e09c21d3c48522517584462e3717405 i4
lemma Zd:J 35442266112 2047 4:=B 0x61e32479800649218c65e3587d20464e41cc69e39282408651820c6de3e48580c655224c4588d8423897 i4
set_option maxHeartbeats 0 in
lemma J1:J gb 2039 10:=n (X iw fq 0x9658a29659248a2 (k (N Yu (N Yv (N (S Yw) (N (S Yx) (N (S Yy) (N (S Yz) (N Za (N Zb (N (S Zc) (N (S Zd) v))))))))))))
lemma If:J it 3837 10:=B 0x78101348765d3517c50574cb1e369d39181708b5232058440d654a75d4518cb1635c52d7 J1
lemma Ze:J it 3963 10:=B 0x61b30379500948f1a165b3497cf0614c31d569d38581708b5112233c48560ca54a75d4578cb1515e32c5 J1
lemma Zf:J 41439879168 4063 5:=B 0x61f3247a10204a21a36643527cf0524d01d16a139e0a451c21d6de3c68640d25522457644582d7723417117 I9
lemma Zg:J gb 2043 10:=B jh J1
lemma Zh:c4 50478379055 (u 2043) 11 []:=K6 [] (show J 50478379055 2043 11 from n (X fz 32 32 (k (N Zg v))))
lemma Zi:J 3993615 4091 8:=B 0x6043037864821856563557d81d769081221185e25d2e3 I8
lemma Bh:J gb 3835 10:=B 0x61e32478601849218c65e3467d80524e41cc69e3988120a450620c3e28440d6423885117 J1
lemma Zj:J 30534533148 3567 5:=B 0x6223237a10214a01a465c35d7db0624dc1de6903918110a351d2126c43c58630d15632467634578dd1455d12d170540b897 Be
lemma Zk:J 486541149 3567 8:=B 0x7810074877c20484c869d39180508b5232178440ca54a75d4518cb1575c52e389711758b Hu
lemma Zl:J 469763868 3567 5:=B 0x60430378548218665c35b7dd0444dc1de6908115102126ca3d284b0c655e24c74b4518e31455dd2e370b897 Be
lemma Zm:J 11998593024 4015 4:=n <| E ip
lemma Zn:J 61069069824 3567 4:=B fx Zm
lemma Ig:J 65431146300 3567 8:=n (X ed iq 145570 (k (N Bf (N Zl (N Zn v)))))
set_option maxHeartbeats 0 in
lemma Ih:J 66521665405 3567 11:=n (X dq s 37087492261 (k (N Bf (N Hu (N (S Hw) (N Zj (N Zk (N Ig v))))))))
lemma Zo:J 51266715695 3551 11:=B 0x62431279e00648c1986633517dd0454cb1d76a15096e254a Ih
lemma Zp:J 66588250046 3575 11:=B 0x61431a7a000248e18864e3546953956d63d6758458717417 Ih
lemma Bi:J 53435436096 2045 6:=B 0x60d64e68f6d13dd8630c555724b752 J0
lemma Zq:J 54525955200 2045 6:=B 0x60e31a7a000249418868f6d13dd8630c555724b752 J0
lemma Zr:J 52613553216 2045 6:=B 0x6dd3d18630c555724b J0
lemma Zs:J kd 2045 6:=B 0x61a3147a000e4821883420543950956dd3d78630d154524b458158405117 J0
lemma Zt:J 37590284480 2045 7:=B 0x60d01364f35b7e10554c31c96d00d6752158711117 S8
lemma Zu:J 13581504 2045 7:=B 0x60d30f79100e49019264f35b7dd04f4dc1de69039581709c5162186d13d78630dd5632647524588cb1585cb717885 S8
lemma Zv:J 839068800 4093 5:=B 0x60730b78c00848918a64b3517d20514cf1d068a39d81e08b50a21c6cc3e38640d255e2647634458c61515cb2c570541788b I9
lemma Zw:J ke 4063 4:=B 0x61f3247a10224a01a36603587d50561d76a139e09c21d6e43d285e0d25582514462c5723405 i4
lemma Zx:J 39728599040 4063 4:=B 0x6203247a10224a11a364e3527cf0504e41d169239e81209c51e21d6d03c68465462457644582d7711417897 i4
lemma Zy:J 42530402304 4063 7:=B 0x6243220214a31a06463447e10434c51c36983968230955172056cc3ca8630c554b2577524578e314b5d12c5717405 C5
lemma Zz:J 42540466176 4063 7:=B 0x6243227a00214a31a06523507d004f4d11e26863848045052046cc3ca54b75844b8d11455d72e371742388b C5
set_option maxHeartbeats 0 in
lemma aA:J 42540625920 4063 9:=n (X ek ej 2303789779168 (k (N Yn (N Zf (N Yj (N Zw (N Zx (N Zy (N Zz v)))))))))
lemma aB:J lw 4093 9:=B 0x7870077c804869e39280c0a45182066de3d28460cc55826475d4518cb1635d72c588b10b aA
lemma aC:J 38177487040 2047 9:=B 0x7870077c804869e39280c0a45182066de3d28460cc55826488b10b N4
lemma aD:J 37077649536 2047 4:=B 0x61232478c00649e19864e3607c84c86a438c81808651221e6cc3d885e0c65642527584588d85cc71142388b58b i4
lemma aE:J 855850176 4093 7:=B 0x60b30978700c48a1886633617c80644e268538380c0865042246d73c484a0d875144640588b C5
lemma aG:J 38168312000 2047 7:=B 0x62430679e00c4981926613437db0494d51cf6a238481c08a5162106e33c585d0cb55725175d4458e314b5d72d1 C5
set_option maxHeartbeats 0 in
lemma aH:J 55630052544 2045 11:=n (X fz 0x20820820820820820820820 0x238e68619638e49249219a6 (k (N (S Yi) (N (S Ie) (N (S Ym) (N Bi (N Zq (N Zr (N Zs (N Zt (N Zu (N (S Zv) (N (S aB) (N (S aC) (N (S aD) (N (S aE) (N (S aG) v)))))))))))))))))
lemma aI:G gp 4527168 4095 3:=Z <| E 255
lemma aJ:G gp 6657600 4093 5:=Z (X y 32 33 (M (H (U aI) L)))
lemma aK:G gp 426088000 4093 7:=Z (X d 32 33 (M (H aJ L)))
lemma S9:G gp 4981952 4093 4:=Z <| E 255
lemma aL:G gp 51118272 4031 4:=B 0x90550cf11b1611d324d2992df35641c46259a5e0763 S9
lemma aM:G gp 184550080 4079 4:=B 0x20440c519a1dc21b25d2992de30e3503d149c4dd51b55959a5de61d65d6dd7a07e2863 S9
lemma aO:G gp 6817408 4093 4:=B 0x408418a20a31039049651661c69c7a2822 S9
lemma aP:G gp 187433664 4015 6:=Z (X y 2080 2145 (M (H (U aM) (H (U aL) L))))
lemma aQ:G gp mc 3069 6:=B 0x50450c51971d32152542962d831d35939b3da41c45e49c4dd51b55959a5de7a37e3863 aP
lemma aR:G gp 436209280 4093 4:=B 0x408418a20a31039049c4da51955b59d5de61b69c7a2822 S9
lemma aS:J 2928640 4095 3:=n <| E 511
lemma aT:J 53700198400 4095 3:=B 0x5a25e156351f4e44a042345f3e23a03613242a22e02632241df1a11231640e20a106001f8a28e181f7df71c75b699659 aS
lemma aU:J 6656000 4095 3:=n <| E 255
lemma aV:J 4793472 4087 4:=n <| E 255
lemma aW:J 36516137088 4087 4:=B 0x59840c44b3ca3893483072a42e32622211e019f1241630e20a106001f71e aV
lemma aX:J kd 4087 6:=n (X y 2080 2146 (k (N (S aT) (N aW v))))
lemma aY:J 62292233856 4087 7:=n (X d 32 32 (k (N aX v)))
lemma aZ:J 335545620 4095 3:=B 0x59d5dd54b5114e348541b45b3c936130329e2dd25d21b1e418611c15e0dd09b06201d89a8da85a79a71975c aU
lemma N5:J 469763868 3567 5:=n (X y 32 33 (k (N (S aZ) v)))
lemma Ii:J 503318430 3567 8:=n (X ep 32 34 (k (N N5 v)))
lemma bA:J 47256174636 3575 5:=B gv N5
lemma bB:J 30072111132 3575 5:=B 0x5915d255050f4ce48d40b44c3ca3893483072a32e42622211e019f89d8de85c81b7da799 N5
lemma bC:J 49404182574 3575 8:=B gv Ii
lemma bE:J 7866270 3575 8:=B 0x5915d255050f4ce48d4234643e23a136031f89d8de85c81b7da799 Ii
lemma bF:J 47982837804 3567 5:=B 0x5984122a42e32622211e019f10671e N5
lemma bG:J 61069069824 3567 4:=n <| E ip
lemma Ij:J 65431146300 3567 8:=n (X ed iq 145570 (k (N N5 (N bF (N bG v)))))
lemma Ik:J 64440241980 3575 8:=B 0x5915d255050f4ce48d41d45e3dc39b35a319 Ij
set_option maxHeartbeats 0 in
lemma bH:J 66588250046 3575 11:=n (X dq s 37086714211 (k (N (S aY) (N bA (N bB (N bC (N bE (N Ik v))))))))
lemma Bj:J 33814216735 3551 11:=B 0x5a05df5625214e34a440e44d2a32e42622211e019f10214189a8d985c81b7dd79e bH
lemma o2:J 54093 4095 5:=n <| E y
lemma bI:J 323749056 4095 5:=B 0x5b09915e0da11c01d34938744c3c840a30b1d52132d825429619765969d6dd7194d75165535937e181f85f89f o2
lemma Il:J 3461133 4095 5:=B 0x1d42152d82562971936546957586d6717613 o2
lemma Bk:J 2929344 4095 5:=B fw o2
lemma Bl:J 2928651 4095 5:=B 0x550941580d611701334f1d42152d82562971936556947586d67176137e1 o2
lemma bJ:J kj 4095 5:=B 0x5e09915c0da11d01b35c39b45a3de41d3191d82132d62542971956994d65d67e481f8e2 o2
lemma Im:J ky 4095 5:=B 0x5e09a15c0d911d01b35c39e4593db41d31a1d921c2db25a29d19e65b6997596d94d85185d65537e48248e285f o2
lemma bK:J 104025 4095 5:=B js o2
lemma bL:J lg 4095 5:=B 0x5b09915e0da11c01d36139f4643e04223231d52132d825429619765969d6dd7194df5235e45615a04a27e282286389f o2
lemma bM:J 38177341440 4095 5:=B 0x5b09915c0da11d01e36139f4623e04233241d52132d625429719865969e7596d94df5245e05615a34a27e28228df85f o2
lemma Bm:J 26843648025 4095 5:=B 0x600a31610e212401f3914511e02242e32622a119f6606a17646e272361f4e05235e15625a449f8248e3 o2
lemma In:J 87381 4095 5:=n <| E ip
lemma bN:J mc 4095 5:=B fw In
lemma N6:J 62415 4095 6:=n (X fd 32 32 (k (N o2 v)))
lemma bO:J 52613553265 4095 6:=B 0x4508b15d0e31170113513874593df4131dd20c2de26429819965769d7576e07146134d85175617e38248e3 N6
lemma bP:J 52626398272 4095 6:=B 0x5708b1450e311d0113533874513df4191d820c2dd26429e1996546987576e07146134d55d75617e18248e3 N6
lemma bQ:J 187432971 4095 3:=n <| E ip
lemma bR:J 187478027 4095 6:=n (X d 2080 2208 (k (N Bl (N bQ v))))
lemma Bn:J 119304199 4079 7:=n (X d 2080 2145 (k (N (S bJ) (N (S Im) v))))
lemma bS:J 3993615 3583 7:=B 0x4108d1470d911f0133533934483da4203141c720725e2a41986596997226165135a17df81f Bn
lemma Io:c4 jz (u 3583) 8 []:=K6 [] (show J jz 3583 8 from n (X eg iq 133282 (k (N (S Bk) (N (S o2) (N bS v))))))
lemma i7:J 83220 4094 4:=n <| E 255
lemma bT:J 28679 3839 4:=B 0x4915b0d510f02134838945a3d44083201c72212d92532a019f6596d87196244d35934a289f i7
lemma Ip:J 688033833 4094 5:=n <| E y
lemma bU:J 3727374 3839 5:=B 0x4909b14f0db12101534839a4483c94203141cc21e25a2a419869c7226164e45225e05615a34a389f Ip
lemma Iq:J 184594443 4094 5:=n <| E y
lemma bV:J 3670926 3839 5:=B 0x4908f15b0cf12101534838845a3c94203141cc21a2de25b2a419865b75c7226164e45205e25615a34a37e282489f Iq
lemma J2:J 91542 4094 5:=n (X 16383 32 32 (k (N i7 v)))
lemma bW:J 1835463 3839 5:=B 0x4914f0db1150213473a144d3d941331f2c725a2941a06606a175f6df7186244e05215e455f59f4a28e289f J2
set_option maxHeartbeats 0 in
lemma bX:c4 jz (u 3839) 8 [i]:=m4 eg s 37086705826 (N (S o2) (N (S Il) (N bT (N bU (N bV (N bW v))))))
lemma bY:J md 3967 4:=B 0x4e0941480da10e02034d3934473d942031f1d32152d525b2941a16616987556d57136244e45165a14a289f i7
lemma bZ:J 1864128 3967 5:=B 0x480941480da10e0203493954543db4153211c72132e02592a119f66069875f6df7146244e45165e055f5a04a27e18e289f J2
lemma cA:J 3670926 3967 5:=B 0x4808e15a0d412000834945b3d54213091cc21b2de2582a419a65869575c6d67226144e45215e25575a34a07e289f Iq
lemma cB:J 3727374 3967 5:=B fv Ip
set_option maxHeartbeats 0 in
lemma cC:c4 jz (u 3967) 8 [z,i]:=m4 eg ej 2373549172897 (N (S N6) (N (S Bl) (N (S Bk) (N bY (N bZ (N cA (N cB v)))))))
lemma cD:J 1863687 4095 5:=B 0x580941560d71150133523924503d11d62182d72552941936576967556d47186134d55175d75577e48248e2863 In
lemma cE:J 3994560 4095 6:=B fw N6
set_option maxHeartbeats 0 in
lemma cG:c4 jz k7 8 [p,z,i]:=m4 (a:=4095) eg ej 2304829433954 (N Bk (N N6 (N o2 (N Bl (N Il (N cD (N cE v)))))))
lemma cH:c4 jz k7 8 [z,i]:=k8 p cC (k9 cG)
lemma cI:c4 jz k7 8 [i]:=k8 z bX (k9 cH)
lemma Ir:c4 jz k7 8 []:=k8 i Io (k9 cI)
lemma T0:J jz 4095 8:=q1a (D4 Ir)
lemma cJ:J 7722845 4095 8:=B 0x4908b1480ca10c00734f3914511d52172d425629819365b69d75d4d85185d77e18238e3 T0
lemma cK:J 255590415 4095 6:=B 0x5308d1470d911f3554493db4211d825e2a46567225a0 bR
lemma cL:J 48318569325 4095 8:=B 0x610a41600e212301f34f3921c920c65b69e4e45205e15625a349f T0
lemma Is:J 7190235 4095 8:=B js T0
lemma T1:J 100687878 4094 4:=B ja i7
lemma F1:J ky 4094 6:=n (X y 32 33 (k (N T1 v)))
lemma cM:J 637689894 4094 5:=B ja J2
lemma w:J 28679 4094 4:=n <| E 255
lemma cN:J 151589 4094 4:=B 0x463521cc65e4d87e4 w
lemma cO:J 654471207 4094 7:=n (X fd iq 141408 (k (N F1 (N cM (N cN v)))))
lemma cP:J 1331205 4031 4:=B 0x5308d1470d911f3554493db4211d42152d425a2a01936586957546d47246134d65a27e28e2 w
lemma T2:J 1331205 4094 4:=B 0x1013543954583d64133171d42152d82562971936546957586d671361789f i7
lemma T3:J 1597446 4094 4:=B 0x461440c53524503d11d82152d62572941936566957576d47186134d75d75577e48e2863 i7
lemma Bo:J 85196805 4094 4:=B 0x1013543954583d64133171da21b2de25c29919d6546957586d671761389f i7
lemma Bp:J md 4094 4:=B 0x413533954583d64173141d42152d82562971936536957586d67176147df w
lemma Bq:J kj 4094 6:=B 0x413533954583d64173141d42152d82562971936594d37df F1
set_option maxHeartbeats 0 in
lemma cQ:J 119304199 4094 8:=n (X d ij 0x8638e38e38e1 (k (N F1 (N w (N T1 (N T2 (N T3 (N Bo (N Bp (N Bq v))))))))))
lemma cR:J 255590415 4094 7:=n (X d 32 32 (k (N Bq v)))
lemma cS:J 28679 4095 3:=n <| E 255
lemma cT:J 45067 4095 3:=B 0x8414439045020a2ca69c75c5165d68228e2 cS
lemma N7:J 184594443 3951 5:=n (X y 32 33 (k (N (S cT) v)))
lemma cU:J 469763868 3567 5:=B 0x5b08f1550cf12100935d3914573e142330b1da21d2d425b2a019a65c6a17566e37226214d65175575a44a47e189f N7
lemma s7:J 503318430 3567 8:=n (X ep 32 34 (k (N cU v)))
lemma o3:J 486541149 3567 8:=B 0x4114134d44d1c72c76597594d35d37df8df s7
lemma J3:J 151031817 4094 4:=n <| E 255
lemma w3:J 369100182 3823 7:=n <| E ip
lemma N8:J 486541149 3582 8:=B 0x4908b1480ca10700c34f39145140d1db21d2da25c29919e65969e75d7194d55175d75937e18238e389f s7
lemma cV:J 27262976000 3071 4:=B 0x4509114b0e311701d35d38d4473df4133191d721d2d726029419a66369f7606e27166224d35225d65615a249f7df8238e2 J3
lemma cW:J 18538823697 3071 4:=B 0x450a31510cb11701d35d39f44d3c74133191d72202dd25729419a6636a175f6e07156214d35245e15645a149f7df8228e3 w
lemma cX:J 18253680657 3071 4:=B 0x450a314b0dd11701135139f4473d94131d72202d725a2941936636a17606e171561f5245d75607e48228e3 w
lemma N9:J 83906565 4094 4:=n <| E 511
lemma cY:J 18538893312 4063 4:=B 0x600a31610e412201f3914513d11e02222e32612a419f69d75d6dd4e05245e25635a149f N9
lemma cZ:J 27263078425 3039 8:=n (X ep fi 9320675 (k (N (S cV) (N (S cW) (N (S cX) (N (S cY) v))))))
lemma It:J 83886405 4094 4:=B 0x10134838944c3ca40730b1da21b2de25c29919d71959389f i7
lemma Iu:J 86037 4094 4:=B 0x451450c53514513d11cb2cb24b65d75d6dd4d75d75577e38e3863 w
lemma u4:J 7866270 3575 8:=B 0x6546957586d6717613 s7
lemma dB:J 87381 3070 7:=B 0x4908b1480cc10700a35b39d45a3de41931c1dd2192db25a29c19e65c69e7596dd4d55175d75575937e18238e386389f w3
lemma dC:c4 ga de 9 []:=K6 [] (show J ga 3070 9 from n (X ek 32 33 (k (N dB v))))
lemma dD:J 87381 4030 7:=B 0x4f08d14e0d211101035b39945a3de41d31c1c92072c724765c69e7596d94d55135d35537e181f8df85f w3
lemma dE:c4 ga da 9 [q]:=m4 ek 32 33 (N dD v)
lemma Iv:J 37077649536 3967 4:=B 0x4809a1480ce11402034c39e4483c84183241c921b2da25e2951a165e69c7166224d55165d64a37e18228e2 w
lemma dF:J 838864000 3967 4:=B 0x9a14e0d410802039e3d840c32421d2571a36d56214a2 i7
lemma J4:J 54525955200 3951 7:=n (X y 2080 2210 (k (N (S Iv) (N (S dF) v))))
lemma dG:J 54525955250 3951 8:=n (X fd 32 32 (k (N J4 v)))
lemma Iw:J 117469639 3838 8:=B 0x4908c1480ca10700b3553984543d64133171d82142d52562971936556987546d67176134e15245e056259f4a3 dG
lemma dH:c4 ga dd 9 [t,q]:=m4 ek 32 32 (N Iw v)
lemma dI:J 369100182 3966 7:=B 0x5b09a15e0dc11d01934f1c94d57e1 w3
lemma dJ:c4 ga dc 9 [t,z,q]:=m4 ek 32 33 (N dI v)
lemma dK:J 369098774 4094 4:=B 0x4510135d39b45e3dc41931a1d921b2de25c29a19d4d75937e389f w
lemma Ix:J 100663686 4094 4:=B 0x461440c534c38944a3cb4083071de21b2dc25d29a19965d75d6dd4d85d65577e48e2863 i7
set_option maxHeartbeats 0 in
lemma dL:c4 ga cx 9 [t,p,z,q]:=m4 ek s 39268272418 (N F1 (N w (N Iu (N It (N dK (N Ix v))))))
lemma dM:c4 ga cx 9 [t,z,q]:=k8 p dJ (k9 dL)
lemma dN:c4 ga cx 9 [t,q]:=k8 z dH (k9 dM)
lemma dP:c4 ga cx 9 [q]:=k8 t dE (k9 dN)
lemma dQ:c4 ga cx 9 []:=k8 q dC (k9 dP)
lemma J5:J ga 4094 9:=D4 dQ
lemma dR:J ly 4094 9:=B 0x413533954583d64173141c76597df J5
lemma Iy:J 100663686 3967 4:=B fv w
lemma Iz:J 1365 4094 4:=B 0x411410c11013473894483cc40a30b1cb2c724b2876597596d97194d35d35535937df8df85f89f w
lemma Ja:J 5244180 4094 4:=B 0x3543954583d64173136546957586d6717613 i7
lemma Br:J 1573254 4094 4:=B 0x461440c534c38944a3cb4083071d82152d62572941936576957546d87166137e48e2863 i7
lemma dS:J 5767190 4094 4:=B 0x451013573954583d64133141d32152d82562941976546957586d67176134d75937e389f w
lemma Bs:J 20805 4094 4:=B ku i7
lemma Jb:J 1430 4094 4:=B ku w
set_option maxHeartbeats 0 in
lemma z4:J it 4094 9:=n (X iw 0x820820820820820820 0x924924924924924924 (k (N T2 (N Bp (N w (N Iu (N i7 (N T3 (N Iz (N Ja (N Br (N dS (N Bs (N Jb v))))))))))))))
lemma Jc:J it 3967 9:=B 0x4e09415a0e010800e34f39545b3e14093141c92172dd26319765b6986e461851355f7e181f z4
lemma Jd:J it 4087 9:=B jc z4
lemma dT:J 1863687 4023 7:=B 0x4e08d1520d010f01134838744c3ca40930b6546937586d671561751759381f89f w3
lemma dU:J mc 4023 7:=B 0x4e08d14f0d211101039044d2072c72476546937556d87176165165d381f8df85f w3
lemma dV:J 1864128 4031 5:=B 0x4708d1410d911301f34944d3db4153212c725a2941a06606a175f6df7186244e05215e455f59f4a28e289f J2
lemma dW:J 5058579 4031 5:=B 0x4108d1470d911301f35339144b3dd4173231df2132df25a2941a06636977536d77156214e05205df55359f4a47e18e385f J2
lemma Je:J 4981952 4087 4:=B 0x530941550d81160173473884493cc40a30b1d72132d42552981966586967576d37146154d55185d65575937df81f8df85f89f w
lemma dX:J 3380 4093 4:=B 0x4c08b1480ca10700934838744c3ca40930b1cc65e69d7194d85175937e482389f w
lemma Jf:J 220533 2045 7:=n (X jp 32 34 (k (N (S dX) v)))
lemma dY:J 6030807 4023 7:=B 0x4614110134c3894473ca40830b1d82152d32562941976576957546d67136187e48df89f Jf
lemma dZ:J 5592405 4023 7:=B 0x5b1550e110f00935d4573e330b1d92d325f7546e0564 Jf
lemma eA:J 4527168 4031 4:=B 0x5308d1410d911f00735739145f3dd42330b1d42172d325a2a01946556a37606e37216174d851f5605a4863 w
lemma Jg:J md 4087 4:=B 0x530941580d61170153553934583d64173141d42152d82562971936536947586d67176154d55137df81f w
set_option maxHeartbeats 0 in
lemma T4:J it 4023 10:=n (X iw fq 0x9658a29649228a5 (k (N (S cP) (N dT (N dU (N (S dV) (N (S dW) (N (S Je) (N dY (N dZ (N (S eA) (N (S Jg) v))))))))))))
lemma eB:J it 4030 10:=B jc T4
lemma Jh:J it 3839 9:=B 0x4f15b0e110901545a3e04083142dd2631976e461855f z4
lemma eC:J 234881920 3823 3:=n <| E 511
lemma eD:J 117469184 3823 3:=B 0xc110134838944c3c740a30b24b2876d971955359385f89f eC
lemma Bt:J 369100160 4079 4:=B 0x5b09a15e0dc11901d34938844c3ca40730b1da21b2de25c29d1994d55937e189f w
lemma eE:J 385971648 3823 7:=n (X fd 2080 2211 (k (N eD (N (S Bt) v))))
lemma eF:J 37077786624 2047 4:=B 0x520a40cc11801e3a03c841431a1e02212e426129519b6606a27646e17166215235634a381f w
lemma eG:J 352322901 3823 7:=B 0x411410c134d44d3cd1c72c72476597596d94d35d35537df8df85f w3
lemma eH:J 352321557 3839 4:=B 0x4f1490d511b02135139b44b3d741d3231e32212c725329919f65d7636d46204e05215df55f5a34a47e385f i7
lemma Ji:J 335545620 3839 4:=B 0x5b14f0d512100935d3a14513d742330b1da21b2dd2542a019a65e6a17636d87246244d85d75a24a27e489f w
lemma eI:J 83886405 3839 4:=B 0x4914f0d512101b34739b44d3d341f3192c72542a019a7596d87245d35a28df w
lemma eJ:J 37581107200 2047 4:=B 0x460a414c0de11201834c3a04483da40c3141d821f2c72592941936646a175f6e17206154df5225e25615a44a17e28238df i7
lemma Bu:J 167977 4094 4:=B 0x460843523901cc20a65e69c4d85167e4822 w
lemma eK:J 61203517497 4094 6:=n (X d 2080 2081 (k (N Bu (N (S Bm) v))))
set_option maxHeartbeats 0 in
lemma eL:J 61203521145 4094 8:=n (X dr jo 562960546 (k (N (S Bm) (N (S bK) (N (S bO) (N Bu (N eK v)))))))
lemma eM:J 46182349504 4095 8:=B 0x600a41610e212301f39220c6606a17646e272361f518824 T0
lemma eN:J 45108166656 2047 4:=B 0x4609214c0e411e01834c38c4483e041a31420c26129b1956646a07616e27226164e15245e05635a24a285f J3
lemma eO:J 36516137088 2047 4:=B 0x4c0a40d211e0183483a044c3c841a3141c92212e426029b1956606a27646e17216164e25235e45605a14a17e381f w
lemma eP:J 57797512565 3839 9:=B 0x4914f0d511b02134c3d841e3241c72212e425329919f6596d76234df5215e455f5a34a085f J5
lemma eQ:J 64424513340 4094 7:=B 0x4514510135145140d1dd21b2da25c29919e6636a17606e271f6244e45215df5625a04a3 cR
lemma eR:J 56908537205 4094 9:=B 0x4610134c3894483ca40730b6646a17606e271f6234e05215e45625a349f7e489f J5
set_option maxHeartbeats 0 in
lemma eS:J 65498505085 4094 10:=n (X lq ej 2236092926245 (k (N Bu (N (S Bm) (N (S o2) (N eL (N (S cL) (N eQ (N eR v)))))))))
lemma Bv:J 187478027 3951 7:=n (X d 32 33 (k (N N7 v)))
lemma Jj:J 187478720 3951 7:=B 0x4808914c0ca10b007 Bv
lemma eT:J 64424513340 3581 7:=B 0x4c09215e0e411801e34945b3e141531b2da26029419a6606a175c6e27166245d65634a385f Bv
lemma eU:J 66571997118 3581 8:=n (X 0xffffffffffffff 32 32 (k (N eT v)))
lemma eV:J 63366237888 3581 8:=B 0x530941580d61170153553934583d64173141c72076546957586d67176134d35137df81f eU
lemma eW:J 19629343872 4079 4:=B 0x5b09a15e0dc11901d34938844c3ca40730b1da21b2de25c29d1996616a07646e271f6234e15205e456259f4a3 N9
lemma eX:J 41439723520 4079 4:=B 0x5b09a15c0dd11901e3613a04623e341f3241da21b2dd25929e19c6606a17636df7246224e15205e256359f4a48e385f w
lemma eY:J 58888031616 4079 7:=B 0x5e09a15b0dc11901d34c3884493ca40730b1db21e2da25c29d1996646a07616e271f6234e15245e056259f4a3 cO
lemma eZ:J 20724920320 4079 7:=B 0x600a31610e412201f3914513d11e02222e32612a419f69d75d6dd5175d75578248e2863 Bn
lemma fB:J 49073356845 3567 8:=B 0x4114110134d44d40d1df2212e02622a41a36597597194e35215df5625a04a47e48e389f s7
lemma fC:c4 gm da 11 []:=K6 [] (show J gm 4030 11 from n (X ez 32 32 (k (N eB v))))
lemma fD:J 41439723558 3823 7:=B 0x1440c54503d11e02212e22632a419f75c6dd4e05215e35645a249f w3
lemma fE:J 23991418902 3823 7:=B 0x1e02212e42622a319f4e05215e45625a349f w3
lemma fF:J 39258685476 3839 4:=B 0x5b14f0c911502135e3cc4183241da21b2de25a2941a065c7166224d64a37e2 w
set_option maxHeartbeats 0 in
lemma Jk:J 58888031670 3823 10:=n (X ek ij 0x9628a28a5965 (k (N (S Ji) (N (S Bt) (N (S eX) (N (S eY) (N w3 (N fD (N fE (N (S fF) v))))))))))
lemma fG:J ga 3070 10:=B 0x4908b1480cc10700a3553974543d84133161d72132d52542961986566987536d77146154e15235e056459f4a2 Jk
lemma fH:c4 gm de 11 [t]:=m4 ez 32 32 (N fG v)
lemma fI:J kj 3838 7:=B 0x4f09214d0d010e01134938c4473ca40830b1d52182d32562941976576947556d67136184e15245df5625a04a37e18248df89f J4
set_option maxHeartbeats 0 in
lemma fJ:c4 gm dd 11 [t,q]:=m4 ez 0x20820820820820820 0x239a69a69a18a69a6 (N (S Ji) (N (S T1) (N (S Bs) (N Iw (N (S z4) (N (S Bo) (N (S T2) (N (S Ja) (N (S Br) (N (S T3) (N fI v)))))))))))
lemma fK:J 369188886 3839 5:=B 0x4f1490d511b02135139b44b3d741d3231dd21b2dd25429a1a075d6d86244d75d74a27e38e3 J2
lemma fL:J 117440519 3839 4:=B jv N9
lemma fM:J ky 3839 6:=B jv F1
lemma fN:J 100663686 3839 4:=B 0x4914f0d512101b3483894483d442031a1cc2582a419e6586957546d67226164e45215e05575a34a27e489f w
set_option maxHeartbeats 0 in
lemma Jl:J ga 3823 10:=n (X ek fq 0x9639648a59658a2 (k (N w3 (N eG (N (S Bt) (N (S eI) (N (S eH) (N eE (N (S fK) (N (S fL) (N (S fM) (N (S fN) v))))))))))))
lemma fP:J ly 3966 10:=B 0x5514f0e110901b35339b44d3df4073191d72c726319d6546957536e07176144d85647e48df Jl
lemma fQ:c4 gm dc 11 [t,z,q]:=m4 ez 32 32 (N fP v)
lemma fR:J 102236166 4094 4:=B 0x461440c510135e39b45c3dd41931a1dc21b2dd25929a19e6586957566d77136144d35d35535937e48e286389f N9
lemma fS:J 335545620 4094 4:=B 0x35a39b45e3dc41d319 i7
set_option maxHeartbeats 0 in
lemma fT:c4 gm cx 11 [t,p,z,q]:=m4 ez kp 0x269a69a69a69269a69268619a29a19a6 (N T1 (N It (N dR (N T3 (N cQ (N Br (N z4 (N J5 (N T2 (N Bq (N Bo (N Bp (N N9 (N F1 (N Bs (N w (N Jb (N Iz (N Ix (N fR (N fS v)))))))))))))))))))))
lemma fU:c4 gm cx 11 [t,z,q]:=k8 p fQ (k9 fT)
lemma fV:c4 gm cx 11 [t,q]:=k8 z fJ (k9 fU)
lemma fW:c4 gm cx 11 [t]:=k8 q fH (k9 fV)
lemma fX:c4 gm cx 11 []:=k8 t fC (k9 fW)
lemma fY:J gm 4094 11:=D4 fX
lemma Bw:J gm 4093 11:=B 0x4808b14c0ca10900739169d517823 fY
lemma fZ:c4 el db 12 []:=K6 [] (show J el 4023 12 from n (X dw 32 33 (k (N T4 v))))
lemma Jm:J 54774414528 3063 10:=B 0x480941480da10e02034c3984483de4083241c72132e02592a419f6646977606dd71f6234d35d35575934a17e385f Jl
lemma gA:c4 el (u 3063) 12 [t]:=m4 dw 32 33 (N Jm v)
lemma gB:J gb 2039 10:=B 0x1440c51013603a14623e341f3241e02212e325f2a41a26606a175f6e47226235d6557593 T4
lemma gC:c4 el (u 2039) 12 [t,q]:=m4 dw 32 33 (N gB v)
lemma gD:J gb 3831 10:=B 0x600a41620e311f0213603a24633df4213241e02232df2612a41a266069f7616e47226235185d6557593 T4
lemma gE:c4 el (u 3831) 12 [t,q,s]:=m4 dw 32 33 (N gD v)
lemma gF:J kd 3959 7:=B 0x6546957586d6717613 J4
lemma gG:J 5768576 3967 4:=B 0x9414e0da1080203543954553db4093212172d725d1a36546987556d57176245164a28228e2 i7
lemma gH:J 36516274176 3967 4:=B 0x4e09414e0c811a0203523983cc41e3241d82152d425529b1a16546967586d57156224d85174a37e4823863 w
lemma gI:J lf 3967 4:=B 0x9414e0c811a0203983cc41e3241d42152d825529b1a16546967586d57156225174a3823863 w
lemma gJ:J 6444023814 3967 4:=B 0x6009414e0c811a0203613954553c941b3141e42182d525529e1a16626967586d57156244e35175d64a27df8228e3 w
lemma gK:J ko 3967 4:=B 0x600941600c811a00e35f39345f3c74191e12152d425529b1936646987606d472061f4e25165e15a27e3822 w
lemma gL:J 37590138880 3967 4:=B 0x9414e0c812001a35a39344d3c741f3191da2182d92592a419e6546957536d87216155165d35a28228df85f i7
lemma gM:J 5058560 3967 4:=B 0x941480da10e02039744b3dd3231e02132c72592a319f6546957536d57176214e05185df5535a34a482485f i7
lemma gN:J 9318400 3967 4:=B 0x941480da10e02034839844c3de40c3241e02132c72592a419f6546957536d57186215165e15934a282289f i7
lemma gO:J ke 3967 4:=B 0x9414e0c812001a3543954553c942131b1d42182d52552a419e6546967586d57226154e05175e15645a34a282289f i7
lemma gP:J 798912 3967 4:=B 0x480941480da12000e3473934473d941f1c92152d425b2a11936546987556d57246134d85165a27e18228e2 w
lemma gQ:J 5767190 3967 4:=B 0x4e0941480da10e02035139744b3dd3231d72152d525b2941a16546987556d57176244d75164a27e38228e2 i7
lemma gR:J 4793472 3967 4:=B 0x4e09414e0da1200083513974603dd42330b1d72152d425b2a11956606987636e37246144e45165e05635a24a07e18e289f w
lemma gS:J 4719762 3967 4:=B 0x9414e0da1200083603974513dd42330b1d42152d725b2a11956606987636e37246174e05165e45635a24a482489f w
lemma gT:J 9961510 3967 4:=B 0x4e0941480da10e02035239844c3de4083241d82152d525b2941a165e6967567166224d85174a37e48238e3 i7
lemma gU:J 1573254 3967 4:=B 0x4809414e0da1200083493954553db4213141cc2182d525e2a419865e6967567226164e45175e15625a34a07e189f w
lemma gV:J 20406075392 3967 4:=B 0x9414e0c812001a35a39344d3c741f3191e02172df24b2a319d6546957536d772161551855f5a481f8df863 i7
lemma gW:J 19332145152 3967 4:=B 0x4e09414e0c811a02035139745a3cb41d3231d72152d425529b1a169875d6d46244d85165d74a27e38228e3 w
lemma Jn:J gb 4094 9:=B 0x1440c54503d11e02212e22632a419f6606a17636e472261f5d6557 z4
lemma gX:J 41886317031 4094 10:=n (X ed 32 32 (k (N Jn v)))
lemma Bx:J 41886317031 4087 10:=B jc gX
lemma gY:J 24702186967 4094 10:=n (X 0x7ffffffffffffffffff 32 32 (k (N z4 v)))
lemma gZ:J 59070443575 3967 10:=B 0x4e0941480da12000e34f3954493db4213141c921825e2a419865b69672261651359f7e181f gY
lemma hC:J 23628087296 3967 4:=B 0x9414e0c812001a3543954553c942131b1e02172e124b2a319d6546987556e17246154e05165d75635a24a18e289f i7
lemma hE:J 19332071442 3967 4:=B 0x9414e0c811a02035a3974513cb41d3231d42152d725529b1a169875d6d76245164a28228e3 w
set_option maxHeartbeats 0 in
lemma hH:c4 el (u 3959) 12 [t,z,q,s]:=m4 dw 0x820820820820820820820820820820820820 0x9e78619e79e79e79e79e79e79e79e79e48a7 (N (S Je) (N (S Jc) (N gF (N (S gG) (N (S gH) (N (S gI) (N (S gJ) (N (S gK) (N (S gL) (N (S gM) (N (S gN) (N (S gO) (N (S gP) (N (S gQ) (N (S gR) (N (S gS) (N (S gT) (N (S gU) (N (S gV) (N (S gW) (N (S Bx) (N (S gZ) (N (S hC) (N (S hE) v))))))))))))))))))))))))
lemma hI:J ko 4087 4:=B 0x550941580d61130173613a04643e241f3231e02212e42622a319f6546957586d67176134e15205e456259f4a3 i7
lemma hJ:J 9961510 4087 4:=B 0x580941560d71130153563984573d34153141d72162d32552941986536977556d47186164d55135d35535937e48248e286389f w
lemma hM:J 5768576 4087 4:=B 0x550941580d611301734938844c3ca40730b1d42152d82562971936546957586d67176134d55937e189f w
lemma hO:J 13110400 4087 4:=B 0x580941550d611301734c3884493ca40730b1d52182d42562971936586947556d67176134d55185937e482489f w
lemma hQ:J 20406075392 4087 4:=B 0x530941550d811601735f3a04613e44223231d72132d425529819666369f7606e17246224d65175d37e28238df w
lemma hV:J ke 4087 4:=B 0x550941560d71130183613a04623e341f3241d42152d72532981966606a17636df7246224d55d35535937e18df85f89f w
lemma hW:J lf 4087 4:=B 0x550941560d71180133543954573d84163131e12202e22632a419f6556947586d67176134e05215e35645a249f i7
lemma hZ:J 9318400 4087 4:=B 0x580941550d61170133523921d52182d42562971936546957586d67176134d85187e4824 w
lemma iA:J 23628087296 4087 4:=B 0x550941580d61130173613a04643e241f3231d42152d82562971936606a17646e272361f4d55937e189f w
lemma iB:J kd 4087 6:=B 0x580941550d611301734c3884493ca40730b1d52182d42562971936646a07616e271f6234d85187e1824 F1
lemma Jo:J 24702185495 4087 9:=B 0x550941580d611701334f1e12202e42622a319f6606a17646e272361f7e1 z4
lemma iC:J 54774414528 4087 9:=B 0x580941550d611301734c3884493ca40730b1c920c6646a07616e271f6234d55187e1824 J5
lemma iD:J 57996217782 4087 9:=B 0x580941560d311501734c38844a3c740930b1d62182d32572941956646a07626df7216234d75135d35577e28248df863 J5
set_option maxHeartbeats 0 in
abbrev Hc:=[(mc,6),(md,5),(41886317031,11),(it,10),(52626398272,7),(ko,5),(9961510,5),(5768576,5),(13110400,5),(20406075392,5),(ke,5),(lf,5),(9318400,5),(23628087296,5),(kd,7),(24702185495,10),(54774414528,10),(57996217782,10)]
abbrev Ry:=p7 el jy Hc cy
abbrev Sd:=yK el jy lc dw ff
abbrev Ao:=n6 dw ff li 12 [t,p,z,q,s] el Ry
abbrev S2:=Ao.flatMap (fun s=>z6 el dw ff 11 (true,s))
abbrev R8:=jZ el jy lc dw ff 11
set_option maxHeartbeats 0 in
lemma Rf:(S2.take 4).all (R8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rg:((S2.drop 4).take 8).all (R8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Rh:(S2.drop 12).all (R8)=true:=by decide +kernel
lemma Rv:S2.all (R8)=true:=q1q Rf (q1r Rg Rh)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sk:Ao.all (Sd 12)=true:=Og el jy lc dw ff 9 Ao (by decide +kernel) Rv
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iE:c4 el cy 12 [t,p,z,q,s]:=Fm (show E0 el jy lc dw ff li 12 Hc=true from by decide +kernel) (N (a:=4087) (S bN) (N Jg (N Bx (N Jd (N (S bP) (N hI (N hJ (N hM (N hO (N hQ (N hV (N hW (N hZ (N iA (N iB (N Jo (N iC (N iD v)))))))))))))))))) Sk
lemma iF:c4 el cy 12 [t,z,q,s]:=k8 p hH (k9 iE)
lemma iG:c4 el cy 12 [t,q,s]:=k8 z gE (k9 iF)
lemma iH:c4 el cy 12 [t,q]:=k8 s gC (k9 iG)
lemma iI:c4 el cy 12 [t]:=k8 q gA (k9 iH)
lemma iJ:c4 el cy 12 []:=k8 t fZ (k9 iI)
lemma iK:J el 4087 12:=D4 iJ
lemma iL:J el 3967 12:=B 0x551490db12100f3534473d941f1d825e2a46567225a0 iK
lemma iM:J 35995779072 2047 4:=B 0x580a40d210c01e35339f45e3cd4073191d42202d825329419a6556a17646df7206214d65225e456159349f7df823 w
lemma iN:J 11995754496 3951 5:=B 0x600a11640e212301f1e02212e42622a319f4e05215e45625a349f N7
lemma iO:J 436209280 3967 4:=B 0x8e1540da1200083603914573dd42330b1e02232d525b2a11a369d7567226225175a44a489f J3
lemma iP:J 45801799680 3967 4:=B 0x8e1480da11402034839244c3de41832420c25b2951a169e7166225184a3824 J3
lemma iQ:J 3670030 3967 4:=B 0x4e08815a0d412000e34f38945b3d54213081db20c2de2582a419a65569875c6d67226144e15245e25575a34a07e282489f J3
lemma iR:J 184595136 3951 5:=B 0x4808914c0ca10b007 N7
lemma Jp:J 251720655 3951 8:=n (X dr iq 141538 (k (N N7 (N (S Iy) (N iR v)))))
set_option maxHeartbeats 0 in
lemma iS:J 255652815 3951 10:=n (X dq ij 0x8659258a28e2 (k (N Bv (N (S cK) (N (S Bn) (N Jj (N (S Iy) (N (S Im) (N (S iQ) (N Jp v))))))))))
lemma iT:J 46903769792 3951 10:=B 0x600a41610e212301f39220c69e518 iS
lemma iU:J 28353495040 3967 4:=B 0x8e1480da11402035439144b3dd4173231d42172d725b2951a169d75d7166225d74a48238e3 J3
set_option maxHeartbeats 0 in
lemma iV:J 64356335296 3951 12:=n (X kc 0x20820820820820820820 0x278679e69249a69a49e7 (k (N (S eW) (N (S Iv) (N J4 (N (S bI) (N (S bL) (N (S bM) (N (S eZ) (N Jj (N iN (N (S iO) (N (S iP) (N iT (N (S iU) v)))))))))))))))
lemma J6:J 50163875886 3567 8:=B 0x1454511e02212e32622a419f75d4e05215e45625a349f8e3 s7
lemma iW:J 38168309760 2015 7:=B 0x4610134c3894483ca40730b6646a17606e271f6234d8593 J4
lemma iX:J 38177341440 2015 7:=B 0x4614110135244d40d1d82152d32562941976646a175f6e27206234d35d77df8e3 J4
lemma iY:J 44722196480 2015 8:=B 0x540951570d61180134511d42152d825629719375d5d78e3 cZ
set_option maxHeartbeats 0 in
lemma Jq:J 46903769792 2015 11:=n (X dq 9150170671482912 9726523172612518 (k (N (S eJ) (N (S iM) (N (S eN) (N (S eO) (N (S eF) (N (S eM) (N iW (N iX (N iY v)))))))))))
lemma iZ:G fk 455 4095 3:=Z <| E 255
lemma jA:G fk 19327354002 4095 3:=B 0x80a00ce11415a18b1d42232512972dd31735439f3d74134594a34e052155f5a15db6236606a26e171f761824863 iZ
lemma jB:G fk 20401095891 4094 5:=Z (X y 32 33 (M (H (U jA) L)))
lemma O0:G fk 4527168 4023 3:=Z <| E 511
lemma jC:G fk 6391296 3575 3:=B 0x404408418a1ca20a3103503904964d651661c65c69c7a27e2822 O0
lemma jD:G fk 6293016 3575 3:=B 0x1004d08e0cf11115218a1ca20a30f3504964d651661c65c69c7a27e2822 O0
lemma jE:G fk 153391104 4023 3:=B 0xc518d1ce20f2512902d231935a39b3dd41c45e5576dd863 O0
lemma jF:G fk 153354816 4023 3:=B 0xc524b31935a39b3dd41c45e557863 O0
lemma Jr:G fk 426088000 4023 6:=Z (X ep iq 141474 (M (H O0 (H jE (H jF L)))))
lemma jG:G fk 14913080 3575 6:=B 0x1c05909a0de11d15b18a1ca20a24c31e35c3993db41d45a4964d651655861b65e69c6de7a27e2822864 Jr
lemma jH:G fk 6657625 3575 6:=B 0x1c05a09b0d911d15e18a3104967a2 Jr
lemma jI:G fk 10915881 4087 5:=B 0x160530940d51181571951d62132542972d83143553963d341845749c4d951a55b59e5dd62265f6a06e17247637a17e2 jB
set_option maxHeartbeats 0 in
lemma jJ:G fk 15179385 3575 8:=Z (X ed jo 613554274 (M (H (U jI) (H jG (H jH (H jC (H jD L)))))))
lemma jK:G gq 613416996 4094 4:=Z <| E 255
lemma Js:G gq 9439524 4094 4:=Z <| E 255
lemma jL:G gq 44023582720 4031 4:=B 0x4708d0d311915f1931ca21025629c2e23133563963d441a46049f4e252055859e5e461f6626a46e07247618228a4 Js
lemma jM:G gq 11811205120 4031 4:=B 0x4708d0d311915f1931ca21025629c2e23503d541b4614d659a5e065c7637e2 Js
lemma jN:G gq 3221237763 4091 4:=B 0xf05008d0d111214e1891ca24b28c3153563933d74184544a14e251f5635a45e061f6606a16e27237647a17e28638a4 jK
lemma jO:G gq 43620761640 4094 4:=Z <| E 511
lemma jP:G gq 37581107200 4031 4:=B 0x470930cd11915f1931c921524f29b2e134f39641c4624994db51755c59d5e365d7607e1823 jO
lemma T5:G gq 46171074603 4027 8:=Z (X ep fi 9320675 (M (H (U jL) (H (U jM) (H (U jN) (H (U jP) L))))))
lemma jQ:G gq 14380416 3965 8:=B 0x140570930d81161551971d62142552982d33163583973d341545449a4dd51955e59c5db62066369f6e4722761 T5
lemma By:G gq 31146116928 4029 8:=B 0x130570940d61181551931d82172562952d43133553983d641445765d69d71e7e38238a4 T5
lemma x5:c8 6 15 [3,5] 3:=E 0xf
lemma A6:c8 30 63 [3,12,21] 4:=E 0xff
lemma A7:c8 27 63 [3,12,21] 4:=E 0xff
lemma G2:c8 30 63 [7,9,18] 4:=E 0xff
lemma W3:c8 29 63 [7,9,18] 4:=E 0xff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1c:c8 31710 gu [15,240,3840,4369,8738,io] 9:=X (ds:=[(36873,4),(41120,4),(52224,4),(37017,5),(39177,5),(41130,5),(43680,5),(45067,5),(45232,5),(52236,5),(52416,5),(53261,5)]) iw en ka (I (B 0xc23033c4 x5) (I (B 0x1411c23433c4 x5) (I (B 0x2812c23833c4 x5) (I (B kz A6) (I (B 0xc22032c43053c6 A6) (I (B 0x410c21431c43453c6 A7) (I (B 0x1411c22432c43453c6 A6) (I (B 0xc33043453c6 G2) (I (B ki W3) (I (B kl A7) (I (B 0x1811c22832c43853c6 A7) (I (B 0x820c33043853c6 G2) e6))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1d:c8 17021 gu [15,240,3840,4369,8738,io] 8:=E ed
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1e:c8 1022874 y [15,240,3840,jw,kb,jj,ji] 8:=E fz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1f:c8 153571 y [15,240,3840,jw,kb,jj,ji] 9:=E dq
lemma q1g:c8 683 4095 [7,56,448,585,1170] 6:=E lh
lemma Ni:c8 25 511 [7,56,73,146] 3:=E me
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1h:c8 2778 4095 [7,56,448,585,1170] 7:=E gg
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1i:c8 2678 gu [15,240,3840,4369,8738,io] 8:=E dr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1j:c8 64139 gu [15,240,3840,4369,8738,io] 7:=E eg
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1k:c8 26579 y [15,240,3840,jw,kb,jj,ji] 9:=E ei
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yR:c8 2934 4095 [15,240,273,546,1092] 7:=E 0xffffffff
lemma Nb:c8 603 4095 [15,240,273,546,1092] 6:=E lh
lemma yT:c8 1653 gu [15,240,3840,4369,8738,io] 6:=E dr
lemma qi:c8 885 gu [15,240,3840,4369,8738,io] 6:=E dr
lemma zU:c8 871 gu [15,240,3840,4369,8738,io] 6:=E dr
lemma qn:c8 869 gu [15,240,3840,4369,8738,io] 6:=E eg
lemma Dv:c8 19 511 [7,56,73,146] 3:=E me
lemma zG:c8 26 511 [7,56,73,146] 3:=E me
lemma Nc:c8 11 511 [7,56,73,146] 3:=E me
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yS:c8 13941 y [15,240,3840,jw,kb,jj,ji] 9:=X (ds:=[(987135,7),(1044735,7),(1048560,7),(1048335,7),(721083,4),(723888,4),(765963,4),(768768,4),(855309,4),(855504,4),(905229,4),(905424,4)]) dq en 2773453331209155913890 (I (B 0x40d44e48f4d0 yT) (I (B lu qi) (I (B 0x1011421831c42052462872c830934a38b3cc40d44e48f4d0 zU) (I (B kg qn) (I (B 0xc31041451c64074484c9 Ni) (I (B lm Dv) (I (B 0xc33043453c64074484c9 Ni) (I (B lj zG) (I (B lv Dv) (I (B ll Dv) (I (B 0x820c33043853c64074884c9 Nc) (I (B 0x1011821c33043853c64074884c9 Nc) e6))))))))))))
lemma yU:c8 158 4095 [7,56,448,585,1170] 6:=E gg
lemma yV:c8 24 63 [3,12,21] 4:=E 0xff
lemma yW:c8 240 511 [7,56,73,146] 5:=E kk
lemma yX:c8 206 511 [7,56,73,146] 5:=E kk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yY:c8 64184 gu [15,240,3840,4369,8738,io] 7:=E eg
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yZ:c8 31725 gu [15,240,3840,4369,8738,io] 9:=X (ds:=[(37008,4),(40970,4),(52224,4),(37017,5),(39312,5),(41130,5),(43530,5),(45067,5),(45232,5),(52236,5),(52416,5),(53456,5)]) iw en ka (I (B 0x1011c23033c4 x5) (I (B 0x410c23433c4 x5) (I (B 0x2812c23833c4 x5) (I (B kz A7) (I (B 0x1011c22032c43053c6 A6) (I (B 0x410c21431c43453c6 A6) (I (B 0x410c22432c43453c6 A6) (I (B 0xc33043453c6 W3) (I (B ki G2) (I (B kl A7) (I (B 0x1811c22832c43853c6 A7) (I (B 0x1011821c33043853c6 G2) e6))))))))))))
lemma Dt:c8 346 511 [7,56,73,146] 6:=E kk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zP:c8 9651 gu [15,240,3840,4369,8738,io] 8:=E ed
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zL:c8 9654 gu [15,240,3840,4369,8738,io] 8:=E ed
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zX:c8 154483 y [15,240,3840,jw,kb,jj,ji] 9:=E dq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zH:c8 143085 y [31,992,kq,ma,lx,kx,kw] 9:=E dq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zF:c8 143077 y [31,992,kq,ma,lx,kx,kw] 9:=E ei
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q12:c8 142757 y [31,992,kq,ma,lx,kx,kw] 9:=E dq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qc:c8 31569 y [15,240,3840,jw,kb,jj,ji] 9:=E dq
lemma zK:c8 85 511 [7,56,73,146] 5:=E kk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qj:c8 9655 gu [15,240,3840,4369,8738,io] 7:=E dr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zA:c8 4578725 33554431 [31,992,kq,1015808,1082401,2164802,4329604,8659208] 11:=X (ds:=[(31388701,9),(32472000,9),(31389629,10),(33554400,10),(33553439,10),(33522687,10),(29224827,10),(30306304,6),(30307200,7),(31388672,7),(31389600,8),(32471040,7)]) 0xfffffffffffffffffffffffffffffffffffffff en 2697342215752377571490 (I (B 0x820c31042853063473883c944a48b4cc50d58e5cf610 zP) (I (B jq zL) (I (B je zX) (I (B iz zH) (I (B ju zF) (I (B ix q12) (I (B fp qc) (I (B 0x3013423834444854c65875c8609 zK) (I (B 0x1c12022433043453864474884c958a5cb60c q1g) (I (B 0x2813023433843c54464874c850958a5cb60c Nb) (I (B 0x1411c22032442853063473883c944a48b4cc50d58e5cf610 qj) (I (B 0x2c13023433844054464874c854958a5cb60c Nb) e6))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Du:c8 64410 gu [15,240,3840,4369,8738,io] 7:=E ek
lemma zB:c8 500 511 [7,56,73,146] 4:=E me
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zC:c8 2771 4095 [7,56,448,585,1170] 7:=E gg
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zD:c8 32235 gu [15,240,3840,4369,8738,io] 9:=X (ds:=[(37008,4),(43520,4),(49164,4),(37017,5),(39312,5),(43530,5),(43680,5),(45232,5),(47872,5),(49356,5),(52236,5),(53261,5)]) iw en ka (I (B 0x1011c23033c4 x5) (I (B 0x2412c23433c4 x5) (I (B 0x810c23833c4 x5) (I (B kz A7) (I (B 0x1011c22032c43053c6 A6) (I (B 0x410c22432c43453c6 A7) (I (B 0x1411c22432c43453c6 A7) (I (B ki G2) (I (B 0x2012422c33043453c6 W3) (I (B 0x810c21831c43853c6 A6) (I (B kl A6) (I (B 0x820c33043853c6 W3) e6))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zE:c8 8535 gu [15,240,3840,4369,8738,io] 8:=E dr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zI:c8 14309 y [15,240,3840,jw,kb,jj,ji] 9:=E ei
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zJ:c8 13950 y [15,240,3840,jw,kb,jj,ji] 9:=E ei
lemma zM:c8 1139 4095 [7,56,448,585,1170] 6:=E lh
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Nd:c8 2917 4095 [15,240,273,546,1092] 8:=E gg
lemma zS:c8 339 511 [7,56,73,146] 6:=E kk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qz:c8 2933 4095 [15,240,273,546,1092] 7:=E 0xffffffff
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zO:c8 3793 4095 [7,56,448,585,1170] 7:=E gg
lemma Ng:c8 9 15 [3,5] 3:=E 0xf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zN:c8 46949 gu [15,240,3840,4369,8738,io] 10:=X (ds:=[(61695,9),(53469,7),(56784,7),(57582,7),(60942,7),(65295,8),(65520,8),(56797,8),(61166,8),(48059,8),(49164,4),(49344,4)]) eg en 2848338327984589912289 (I (B 0x30934a38b3cc Nd) (I (B 0x820c31041851c63073883c9 zS) (I (B 0x1011821c32042852c63073883c9 Dt) (I (B 0x410820c31441851c63473883c9 Dt) (I (B 0x410820c32442852c63473883c9 Dt) (I (B 0x2052462872c830934a38b3cc qz) (I (B 0x1011421831c42052462872c830934a38b3cc yR) (I (B 0x820c31041851c62072882c930a38b3cc zC) (I (B 0x410820c31441851c62472882c934a38b3cc q1h) (I (B 0xc31041451c62072482c930a34b3cc zO) (I (B 0x810c23833c4 Ng) (I (B 0x1811c23833c4 Ng) e6))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zQ:c8 63930 gu [15,240,3840,4369,8738,io] 7:=E ek
lemma zR:c8 142 511 [7,56,73,146] 5:=E kk
lemma Nf:c8 241 4095 [7,56,448,585,1170] 6:=E gg
lemma zT:c8 214 4095 [7,56,448,585,1170] 6:=E gg
lemma zV:c8 1648 4095 [7,56,448,585,1170] 6:=E gg
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zW:c8 9699 gu [15,240,3840,4369,8738,io] 8:=E ed
lemma zY:c8 115 4095 [7,56,448,585,1170] 6:=E gg
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zZ:c8 26597 y [15,240,3840,jw,kb,jj,ji] 9:=E ei
lemma qb:c8 94 4095 [7,56,448,585,1170] 6:=E gg
lemma qd:c8 179 4095 [7,56,448,585,1170] 6:=E gg
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qe:c8 32323 gu [15,240,3840,4369,8738,io] 8:=E dr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qq:c8 30179 gu [15,240,3840,4369,8738,io] 8:=E eg
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qv:c8 30019 gu [15,240,3840,4369,8738,io] 8:=E ed
lemma qx:c8 241 511 [7,56,73,146] 5:=E kk
lemma qt:c8 242 511 [7,56,73,146] 5:=E kk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qf:c8 482883 y [15,240,3840,jw,kb,jj,ji] 10:=X (ds:=[(1048335,9),(987135,9),(1044735,9),(592128,4),(592272,5),(723712,5),(723888,6),(768768,6),(768944,7),(855296,5),(855309,6),(855504,6)]) dq en 2698512865992992495713 (I (B kg qq) (I (B 0x40d44e48f4d0 qe) (I (B lu qv) (I (B 0x2012c24034c4 x5) (I (B 0x1011c22032c44054c6 yV) (I (B 0x2012422c34044454c6 G2) (I (B lm yW) (I (B lj yX) (I (B 0x1011421c32042452c63073483c940a44b4cc zV) (I (B 0x2012822c34044854c6 G2) (I (B lv qx) (I (B ll qt) e6))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qg:c8 1037878 y [31,992,kq,ma,lx,kx,kw] 8:=E fz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qp:c8 1026955 y [15,240,3840,jw,kb,jj,ji] 8:=E fz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q10:c8 1031066 y [15,240,3840,jw,kb,jj,ji] 8:=E ez
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ql:c8 1039926 y [31,992,kq,ma,lx,kx,kw] 8:=E ez
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qh:c8 33218102 33554431 [31,992,kq,1015808,1082401,2164802,4329604,8659208] 10:=X (ds:=[(32441310,8),(32472000,8),(28340091,8),(29223963,8),(30439357,8),(31359933,8),(33522687,9),(32472030,9),(29224827,9),(31389629,9),(32538623,9),(23790272,5)]) 0xffffffffffffffffffffffffffffffffff en 2768768443826448246946 (I (B jt q1j) (I (B jq yY) (I (B 0xc31041451862072482892ca34b38c50d54e5cf610 Du) (I (B 0xc31042852c63473883c940a48b4cc50d54e5cf610 zQ) (I (B 0x820c31041451c620724828930a34b38c50d58e5cf610 Du) (I (B 0x820c31041451c62072483c944a48b4cc50d58e5cf610 Du) (I (B ix qg) (I (B jb qp) (I (B fp q1e) (I (B je q10) (I (B 0x5105515925d3614 ql) (I (B lk zB) e6))))))))))))
lemma qk:c8 1118 4095 [7,56,448,585,1170] 6:=E lh
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qm:c8 14053 y [15,240,3840,jw,kb,jj,ji] 9:=E dq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qo:c8 141799 y [31,992,kq,ma,lx,kx,kw] 9:=E ei
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qr:c8 2359 gu [15,240,3840,4369,8738,io] 8:=E dr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qw:c8 17111 gu [15,240,3840,4369,8738,io] 8:=E ed
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qy:c8 141821 y [31,992,kq,ma,lx,kx,kw] 9:=E dq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q11:c8 272343 y [15,240,3840,jw,kb,jj,ji] 9:=E dq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qu:c8 142247 y [31,992,kq,ma,lx,kx,kw] 9:=E ei
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qs:c8 4538279 33554431 [31,992,kq,1015808,1082401,2164802,4329604,8659208] 11:=X (ds:=[(24871671,9),(24895200,9),(32441310,9),(33554400,10),(32472030,10),(24895223,10),(33522687,10),(29224827,10),(33553439,10),(23790272,6),(23790294,7),(23812800,7)]) kc en 2698512289638377728162 (I (B 0x1041451861c72483c940a44b4cc50d54e58f610 qw) (I (B 0x1411821c32442852c63073883c940a44b4cc50d54e58f610 q1d) (I (B jt zW) (I (B iz qy) (I (B jb q1f) (I (B 0x1041451861c72482892ca30b38c3cd40e44f4d0511552593614 q11) (I (B ix qu) (I (B fp q1k) (I (B ju qo) (I (B lk zR) (I (B 0x410821031841c52464074484c954a58b60c zM) (I (B 0x1811c22432c43053864074484c954a58b60c qk) e6))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q13:c8 223205 16777215 [15,240,3840,jw,983040,1118481,2236962,4473924] 11:=X (ds:=[(16715775,10),(15794175,10),(16777200,10),(16773375,10),(16776975,10),(11537339,7),(12255419,7),(14483677,7),(14486992,7),(11582384,7),(12300464,7),(13684957,7)]) 0xffffffffffffffffffffffffffffffffffff en 2698495133068317562977 (I (B 0x40d44e48f4d05115525935d4 zI) (I (B 0x5115525935d4 zZ) (I (B 0x1011421831c42052462872c830934a38b3cc40d44e48f4d05115525935d4 zJ) (I (B 0x30934a38b3cc40d44e48f4d05115525935d4 qm) (I (B 0x2052462872c830934a38b3cc40d44e48f4d05115525935d4 yS) (I (B 0xc31041451c62072482c950a54b5cc Nf) (I (B 0xc31041451c64074484c950a54b5cc Nf) (I (B 0x820c31041851c64074884c950a58b5cc zY) (I (B 0x1011821c32042852c64074884c950a58b5cc qb) (I (B 0x1011421c32042452c63073483c950a54b5cc yU) (I (B 0x1011421c33043453c64074484c950a54b5cc zT) (I (B 0x820c31041851c63073883c950a58b5cc qd) e6))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q14:c8 323491392 460175040 [110592,7077888,452984832,17043520,34087040,136348160] 9:=X (ds:=[(6817408,5),(426088000,8),(mc,7),(436209280,5)]) dr fi 9578596 (I (B 0x0 aO) (I (B 0x0 aK) (I (B 0x0 aQ) (I (B 0x0 aR) e6))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q15:c8 166246592 1005567680 [3776,241664,15466496,17043520,34087040,136348160,545392640] 10:=X (ds:=[(425984000,5),(973319808,7),(323825664,6),(460064448,8),(971247168,8),(lw,9)]) lq s 36012968165 (I (B 0x0 rD) (I (B 0x0 qR) (I (B 0x0 qU) (I (B 0x0 sB) (I (B 0x0 sC) (I (B 0x0 Mg) e6))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q16:c8 12884930639 50466061295 [47,3008,192512,50465865728,1073745985,2147491970,4294983940,8589967880] 9:=E ei
abbrev uL:List Nat:=[63,4032,f,j,g,t,p,z,i,q]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wL:c4 Q (u 2015) 14 (u 2015):=m 2015 0 14 uL (fun w:Nat=>w) (r (L:=[(46903767083,3766919203,11)]) (by decide +kernel) (I (B 0x70480ca14c Jq) e6))
abbrev uM:List Nat:=[63,4032,f,j,l,t,p,z,i,q]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wM:c4 Q (u 2031) 14 (u 2031):=m 2031 0 14 uM (fun w:Nat=>w) (r (L:=[(42530402343,8120328227,10)]) (by decide +kernel) (I (B 0x477c864b34c08d80e6913921538d475739801f0206230a4 Jm) e6))
abbrev uN:List Nat:=[63,4032,f,g,l,t,p,z,i,q]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wN:c4 Q (u 2039) 14 (u 2039):=m 2039 0 14 uN (fun w:Nat=>w) (r (L:=[(gb,7526047779,10)]) (by decide +kernel) (I (B 0x7c13424c33468cd44e5cf7938d47957d881f Bh) e6))
abbrev uO:List Nat:=[63,4032,j,g,l,t,p,z,i,q]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wO:c4 Q (u 2043) 14 (u 2043):=m 2043 0 14 uO (fun w:Nat=>w) (r (L:=[(gb,7526047779,10)]) (by decide +kernel) (I (B 0x8017c28c378538734844930b8cd7ce14f8115135d55d7 If) e6))
abbrev uQ:List Nat:=[63,f,j,g,l,t,p,z,i,q]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wP:c4 Q (u 2045) 14 (u 2045):=m 2045 0 14 uQ (fun w:Nat=>w) (r (L:=[(55630052544,4039583936,11)]) (by decide +kernel) (I (B 0x1c74cd48e5915d26597df aH) e6))
abbrev uR:List Nat:=[4032,f,j,g,l,t,p,z,i,q]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wQ:c4 Q (u 2046) 14 (u 2046):=m 2046 0 14 uR (fun w:Nat=>w) (r (L:=[(42530402343,8120328227,10)]) (by decide +kernel) (I (B 0x8026853867c880964b34c8da39b75d45e7a0021623324 Jk) e6))
abbrev uS:List Nat:=[63,4032,f,j,g,l,gf,im,jl,kn,2216475821072]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wR:c4 Q (u 2047) 14 (u 2047):=m 2047 6 14 uS (fun w:Nat=>if w=t then gf else if w=p then im else if w=z then jl else if w=i then kn else if w=q then 2216475821072 else w) (r (L:=[(1306357923881,1237487452193,7),(934165348352,350049271808,7),(518617444352,209379794944,7),(795642691621,623843999777,7),(2458617121856,2200902305856,8),(1306368839680,137984638976,8),(1073332617216,76849348608,9),(481632858112,275423567872,8),(518626619392,3230015488,8),(3289794179072,1039180980224,10),(1904499228717,1861398560801,9),(1627440459776,484794605568,9)]) (by decide +kernel) (I (B 0x1436077496ca95991ba1c n7) (I (B 0x8c18037c69079c998c5df5214e4 O4) (I (B 0x8c17c378690798994c45f361324 O4) (I (B 0x8c17838069079499cc81f8e1 O4) (I (B 0x702883285a4674e8cf2d1912614795197958 Tu) (I (B 0x9074495ca74ba133d56d795f321a22623 By) (I (B 0x8079ca68b50c8cd9107515d27939566177987df9a26634e4 lO) (I (B 0x5cd44e74f9124d391465599891999a91b95e rX) (I (B 0x7c24c398434578848994a30b8d45d5916457 u4) (I (B 0x6813828059c67474488cb90c64d7d199279d95ea64 Yh) (I (B 0x6817436056c67476c968b0cc9cd90f951a128198db79d85e Vw) (I (B 0x4478c874a90b3cd84e6d0a116d37946169578597da7dc99d q14) e6)))))))))))))
abbrev uT:List Nat:=[63,4032,f,j,g,t,p,z,i,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wS:c4 Q (u 3039) 14 (u 3039):=m 3039 0 14 uT (fun w:Nat=>w) (r (L:=[(25088061463,7857332243,11)]) (by decide +kernel) (I (B 0x7877c880988b Bw) e6))
abbrev uU:List Nat:=[63,4032,f,j,l,t,p,z,i,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wT:c4 Q (u 3055) 14 (u 3055):=m 3055 0 14 uU (fun w:Nat=>w) (r (L:=[(ly,lz,10)]) (by decide +kernel) (I (B 0x4c750848958b64d68e60f71151351405909a01b11d Mx) e6))
abbrev uV:List Nat:=[63,4032,f,g,l,t,p,z,i,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wU:c4 Q (u 3063) 14 (u 3063):=m 3063 0 14 uV (fun w:Nat=>w) (r (L:=[(it,mb,10)]) (by decide +kernel) (I (B 0x1c13424c334628d40e58f1121932941951d821f5a01a12a4 Bh) e6))
abbrev uW:List Nat:=[63,4032,j,g,l,t,p,z,i,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wV:c4 Q (u 3067) 14 (u 3067):=m 3067 0 14 uW (fun w:Nat=>w) (r (L:=[(it,mb,10)]) (by decide +kernel) (I (B 0x5014824c35864cd50e48f11241821f1a01e12a4 J1) e6))
abbrev uX:List Nat:=[63,f,j,g,l,t,p,z,i,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wW:c4 Q (u 3069) 14 (u 3069):=m 3069 0 14 uX (fun w:Nat=>w) (r (L:=[(gm,341139923,11)]) (by decide +kernel) (I (B 0x0 Bw) e6))
abbrev uY:List Nat:=[4032,f,j,g,l,t,p,z,i,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wX:c4 Q de 14 de:=m 3070 0 14 uY (fun w:Nat=>w) (r (L:=[(ly,lz,10)]) (by decide +kernel) (I (B 0x60164270368628928c59559861f660121724 Ke) e6))
abbrev uZ:List Nat:=[63,4032,f,j,g,l,gf,im,jl,kn,ej]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wY:c4 Q (u 3071) 14 (u 3071):=m 3071 6 14 uZ (fun w:Nat=>if w=t then gf else if w=p then im else if w=z then jl else if w=i then kn else if w=s then ej else w) (r (L:=[(1306089488409,1237219016721,7),(2596307733632,70866962560,7),(2542633749632,343609968768,7),(1306096144384,137711943680,8),(481360162816,275150872576,8),(481041396928,4530368,8),(893722387840,343933018496,8),(481036416192,206158504128,7),(755914245461,618475290961,7),(2680073174208,2267755784384,9),(481360164032,481309302976,9)]) (by decide +kernel) (I (B 0x1036077096ca95991ba1c n7) (I (B 0x2c21c3284a5a99b91c8e08e18a2 t9) (I (B 0x2895959a0921a64 p8) (I (B 0x90840970b58c94e30f611492a143d56d7558 jQ) (I (B 0x94160230448690d70e41059299f6607224e4 T5) (I (B 0x18230394448534998a4cb415916 u4) (I (B 0x3876889c99cc35365499569841f7209212a4 Kd) (I (B 0x18828918c3144153589609219a4 p8) (I (B 0x20828918c0941150189e0921964 p8) (I (B 0x4cd48e5cf59259541899995aa5b91e1df1a02e12a4 Wu) (I (B 0x1811c228340f59571b95f9a0921 N4) e6))))))))))))
abbrev vA:List Nat:=[63,4032,f,j,g,t,p,z,q,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wZ:c4 Q (u 3551) 14 (u 3551):=m 3551 0 14 vA (fun w:Nat=>w) (r (L:=[(51266715695,8129871907,11)]) (by decide +kernel) (I (B 0x0 Zo) e6))
abbrev vB:List Nat:=[63,4032,f,j,l,t,p,z,q,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xA:c4 Q (u 3567) 14 (u 3567):=m 3567 0 14 vB (fun w:Nat=>w) (r (L:=[(66521665405,6241126769,11)]) (by decide +kernel) (I (B 0x21886146956d67177587a0 Zp) e6))
abbrev vC:List Nat:=[63,4032,f,g,l,t,p,z,q,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xB:c4 Q (u 3575) 14 (u 3575):=m 3575 0 14 vC (fun w:Nat=>w) (r (L:=[(66588250046,6456084914,11)]) (by decide +kernel) (I (B 0x1411022d32942152561d78d989a81b85c7dd5df1e02212622a3 Bj) e6))
abbrev vD:List Nat:=[63,4032,j,g,l,t,p,z,q,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xC:c4 Q (u 3579) 14 (u 3579):=m 3579 0 14 vD (fun w:Nat=>w) (r (L:=[(48318569325,5368891745,10)]) (by decide +kernel) (I (B 0x1410821438c58067878482c92ca78b44d38e44f zN) e6))
abbrev vE:List Nat:=[63,f,j,g,l,t,p,z,q,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xD:c4 Q (u 3581) 14 (u 3581):=m 3581 0 14 vE (fun w:Nat=>w) (r (L:=[(528222175,lz,11)]) (by decide +kernel) (I (B 0x19f1e02212622a3 Bj) e6))
abbrev vF:List Nat:=[4032,f,j,g,l,t,p,z,q,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xE:c4 Q (u 3582) 14 (u 3582):=m 3582 0 14 vF (fun w:Nat=>w) (r (L:=[(528222175,lz,11)]) (by decide +kernel) (I (B 0x1811c228324420559571b19f1e02212622a3 Bj) e6))
abbrev vG:List Nat:=[63,4032,f,j,g,l,gf,im,jl,gw,ej]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xF:c4 Q (u 3583) 14 (u 3583):=m 3583 6 14 vG (fun w:Nat=>if w=t then gf else if w=p then im else if w=z then jl else if w=q then gw else if w=s then ej else w) (r (L:=[(2817498549036,68719479072,7),(1443109013146,68719476882,7),(3704409296570,3369401845938,9),(3917010177852,1649267444016,8),(3003255881773,2754147778593,8),(3004010856448,2342434897920,8),(1855912411165,687530311697,8),(2405869551657,69256347681,7),(2405181853737,206158594081,7),(1992872691584,1374394777984,8),(755914244941,68719477057,7),(755914298176,206158479680,7),(1887051042816,143143321600,9),(3280281272367,3099892645923,9),(1305670160409,206158528529,7),(2025077080094,1655709892626,8),(3142540328960,2480947593216,8),(3092388511790,824643158050,8),(1887050924032,1242654834688,8),(1580555155136,1580552528064,9),(4259500265344,3305849751936,10),(1581008139968,1512101486784,10),(3842937696315,2202257563699,11),(3230616449071,550369681443,11),(3004022837293,5982568481,11)]) (by decide +kernel) (I (B 0x2022c32449daa5b91c2e0161262 t9) (I (B 0x102103a1a99b91c2a01e1262 t9) (I (B 0x1418c42c5a460477ca1cb98c9938961d7a188d985c7dd91e Kk) (I (B 0x1412c7a599db91ca1d o3) (I (B 0x7818c384480578714984a8cb959a5b91c9dd o3) (I (B 0x8018c38447856877496ca60b9d9a5b91c95d o3) (I (B 0x941a039049c59479c990aa0b71b N8) (I (B 0x214395aa5b91c620761922 t9) (I (B 0x80c914c3143d5458960921a64 p8) (I (B 0x5024c35445852089d4995916a17 u4) (I (B 0x2021832449da95b91c1a0021262 t9) (I (B 0x18824924c3143d53989609219e4 p8) (I (B 0x3c16c39058463876899cb80c40d70fa11892a13615957798 rY) (I (B 0x7817829438cd14ea4f8139549d58590da91b7df9a1 N4) (I (B 0x80c910c3143d5418960921a24 p8) (I (B 0x7c880984a88b9949d5916a17 u4) (I (B 0x6826436c47458087c984a8cb9d4995916a57 u4) (I (B 0x1421455c850954a4cba549d5916997 u4) (I (B 0x6826036c470580878984a88b9d4955916a17 u4) (I (B 0x3c734930a40c54d4cf490592913995956a189591db91c29e Hk) (I (B 0xa412c38c47469c780a68ca0d28f8907129931d57d665891f6e4 kP) (I (B 0x1811c22832446056467076c830934a40b3cc48d4ce58f550951992a13914 qf) (I (B 0x5814825c34c45454063074483493ca54b58c40d48e4cf8907918d27d3854a15956a57998919 qs) (I (B 0x7416426836046c55c64c750848954a44b34c38d38e3cf5d0651692753614a559969d7958919 zA) (I (B 0x7818c28038443054463873c84895ca50b54c60d74e68f6d0791813854955a569d7918 q13) e6))))))))))))))))))))))))))
abbrev vH:List Nat:=[63,4032,f,j,g,t,p,i,q,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xG:c4 Q (u 3807) 14 (u 3807):=m 3807 0 14 vH (fun w:Nat=>w) (r (L:=[(42540466215,8129871907,10)]) (by decide +kernel) (I (B 0x1410825d35148d981a7db79e Cp) e6))
abbrev vI:List Nat:=[63,4032,f,j,l,t,p,i,q,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xH:c4 Q (u 3823) 14 (u 3823):=m 3823 0 14 vI (fun w:Nat=>w) (r (L:=[(57797512565,6241126769,10)]) (by decide +kernel) (I (B 0x821031932142952d869a71b8208a1 Cp) e6))
abbrev vJ:List Nat:=[63,4032,f,g,l,t,p,i,q,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xI:c4 Q (u 3831) 14 (u 3831):=m 3831 0 14 vJ (fun w:Nat=>w) (r (L:=[(it,mb,10)]) (by decide +kernel) (I (B 0x1024875885094cb40e If) e6))
abbrev vK:List Nat:=[63,4032,j,g,l,t,p,i,q,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xJ:c4 Q (u 3835) 14 (u 3835):=m 3835 0 14 vK (fun w:Nat=>w) (r (L:=[(it,mb,10)]) (by decide +kernel) (I (B 0x413424c31c51c74085894cd38e50f591513 Ze) e6))
abbrev vL:List Nat:=[63,f,j,g,l,t,p,i,q,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xK:c4 Q (u 3837) 14 (u 3837):=m 3837 0 14 vL (fun w:Nat=>w) (r (L:=[(ga,335634899,10)]) (by decide +kernel) (I (B 0x64160268370660764868910c35331439541865f6206a12a4 Ke) e6))
abbrev vM:List Nat:=[4032,f,j,g,l,t,p,i,q,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xL:c4 Q dd 14 dd:=m 3838 0 14 vM (fun w:Nat=>w) (r (L:=[(255652815,68477379,11)]) (by decide +kernel) (I (B 0x20c39251869e01f0600e20a4 Jq) e6))
abbrev vN:List Nat:=[63,4032,f,j,g,l,gf,im,jk,gw,ej]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xM:c4 Q (u 3839) 14 (u 3839):=m 3839 6 14 vN (fun w:Nat=>if w=t then gf else if w=p then im else if w=i then jk else if w=q then gw else if w=s then ej else w) (r (L:=[(893356868480,824634769792,7),(1443478200342,343933018130,8),(3368126778676,1169103522096,8),(481155641344,137507397632,8),(481038200839,1335299,8),(488552558599,213674647555,8),(481153806336,412383993856,7),(3504693316981,3367254362481,8),(481155641344,274946351104,8),(2680714063911,69323612195,9),(2721935683623,2275259080739,9),(481155641351,481104781315,9)]) (by decide +kernel) (I (B 0x1c12032444c750954a99991b9dc n7) (I (B 0x81103046907a0998c39341535869f721664 F2) (I (B 0x81143106907a49a0c693755718a5fa212a4 F2) (I (B 0x9816424c434690d68e51039295f6204a2924 T5) (I (B 0x230394448500834998a4cb31a39b91c51d s7) (I (B 0x8104304690798994c8137d579839f361324 F2) (I (B 0x34138330464768960a99991b95c n7) (I (B 0x281a0310694928c293a5511895f921a24 Cl) (I (B 0x90750938a68b95395531661799f4e1362663 By) (I (B 0x44130434538638744a04b08c753616657698a5995c99d91e Kk) (I (B 0x14114504644738930b34c8d981b79d7dea5f9219639a4 eP) (I (B 0x414cd48e50f65999f960921 N4) e6)))))))))))))
abbrev vO:List Nat:=[63,4032,f,j,g,t,z,i,q,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xN:c4 Q (u 3935) 14 (u 3935):=m 3935 0 14 vO (fun w:Nat=>w) (r (L:=[(25087967255,7857242131,10)]) (by decide +kernel) (I (B 0x4c750848958b64d68e60f7117d381479589705909a01b11d tW) e6))
abbrev vQ:List Nat:=[63,4032,f,j,l,t,z,i,q,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xO:c4 Q (u 3951) 14 (u 3951):=m 3951 0 14 vQ (fun w:Nat=>w) (r (L:=[(64356335296,4039616704,12)]) (by decide +kernel) (I (B 0x0 iV) e6))
abbrev vR:List Nat:=[63,4032,f,g,l,t,z,i,q,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xP:c4 Q (u 3959) 14 (u 3959):=m 3959 0 14 vR (fun w:Nat=>w) (r (L:=[(el,jy,12)]) (by decide +kernel) (I (B 0x38134230340544620751381f iL) e6))
abbrev vS:List Nat:=[63,4032,j,g,l,t,z,i,q,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xQ:c4 Q (u 3963) 14 (u 3963):=m 3963 0 14 vS (fun w:Nat=>w) (r (L:=[(50478379055,7526080547,11)]) (by decide +kernel) (I (B 0x14244e7938d48158567d8 (D4 Zh)) e6))
abbrev vT:List Nat:=[63,f,j,g,l,t,z,i,q,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xR:c4 Q (u 3965) 14 (u 3965):=m 3965 0 14 vT (fun w:Nat=>w) (r (L:=[(it,mb,10)]) (by decide +kernel) (I (B 0x5814824c350628d18e1cf2124132941951d811f5a04212a4 Bh) e6))
abbrev vU:List Nat:=[4032,f,j,g,l,t,z,i,q,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xS:c4 Q dc 14 dc:=m 3966 0 14 vU (fun w:Nat=>w) (r (L:=[(57996217782,6456084914,10)]) (by decide +kernel) (I (B 0x5010828032065d32148d52d821981a7db1de59f1208a12a4 Cp) e6))
abbrev vV:List Nat:=[63,4032,f,j,g,l,gf,kr,jk,gw,ej]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xT:c4 Q (u 3967) 14 (u 3967):=m 3967 6 14 vV (fun w:Nat=>if w=t then gf else if w=z then kr else if w=i then jk else if w=q then gw else if w=s then ej else w) (r (L:=[(2862595702826,2750926553122,7),(481155612672,68787896320,7),(2542630600742,343606820898,7),(481038200832,206159765504,7),(2443349995520,141197189120,8),(2442771968000,3230015488,8),(3420941454464,3300682369152,7),(1443114778646,343602626578,7),(1305675039936,1168235561152,7),(1326389997568,140928688128,8),(1305675117760,4530368,8),(1326394978304,1309164249088,9)]) (by decide +kernel) (I (B 0x1410438c77c984aa5991b9dc n7) (I (B 0x4825034c495a99b91c6209a1962 t9) (I (B 0x4c25c3506908a4998c4e05215e4 s8) (I (B 0x4c250348690898994c3603a1324 s8) (I (B 0x4423043468c878a7cc74e610652a60962924 Tt) (I (B 0x5c18c3a4444548778994a30b4d97db91c35d o3) (I (B 0x2c11c32848c77c988aa5991ba1c n7) (I (B 0x4c2583506908a0998c4e01215a4 s8) (I (B 0x4c2483586908949a0c9201a12a4 s8) (I (B 0x702403a0488564834990a7cb61a31b95c79d S6) (I (B 0x481303944185587409a0a4d935b91c1dd o3) (I (B 0x407588709a0a88b34d4ce64f9107d14d949a4db95c79d Vf) e6)))))))))))))
abbrev vW:List Nat:=[63,4032,f,j,g,p,z,i,q,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xU:c4 Q (u 3999) 14 (u 3999):=m 3999 0 14 vW (fun w:Nat=>w) (r (L:=[(49073541165,5972869153,10)]) (by decide +kernel) (I (B 0x6c18433c50c67478c944b0cc6137953176d869f3a3864 Hj) e6))
abbrev vX:List Nat:=[63,4032,f,j,l,p,z,i,q,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xV:c4 Q (u 4015) 14 (u 4015):=m 4015 0 14 vX (fun w:Nat=>w) (r (L:=[(62159822400,1879279680,10)]) (by decide +kernel) (I (B 0x3c16c38452464477498cb40d70f8918d28936157978d8 sJ) e6))
abbrev vY:List Nat:=[63,4032,f,g,l,p,z,i,q,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xW:c4 Q db 14 db:=m 4023 0 14 vY (fun w:Nat=>w) (r (L:=[(gb,7526047779,10)]) (by decide +kernel) (I (B 0x8013825068cd44e50f5d27938d48157987df J1) e6))
abbrev vZ:List Nat:=[63,4032,j,g,l,p,z,i,q,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xX:c4 Q (u 4027) 14 (u 4027):=m 4027 0 14 vZ (fun w:Nat=>w) (r (L:=[(61218463296,1086818368,10)]) (by decide +kernel) (I (B 0x48730878b48c5cd44e8d14925938d48977985593da85d25e uD) e6))
abbrev wA:List Nat:=[63,f,j,g,l,p,z,i,q,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xY:c4 Q (u 4029) 14 (u 4029):=m 4029 0 14 wA (fun w:Nat=>w) (r (L:=[(486659933,335659345,10)]) (by decide +kernel) (I (B 0x3023834043c518e20f2902516146957166d701a21b29c25d Up) e6))
abbrev wB:List Nat:=[4032,f,j,g,l,p,z,i,q,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xZ:c4 Q da 14 da:=m 4030 0 14 wB (fun w:Nat=>w) (r (L:=[(49073541165,5972869153,10)]) (by decide +kernel) (I (B 0x70c808914c6136d46957583193da39b45e860 Tk) e6))
abbrev wC:List Nat:=[63,4032,f,j,g,l,139620524162,kr,jk,gw,ej]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yA:c4 Q cz 14 cz:=m 4031 6 14 wC (fun w:Nat=>if w=p then 139620524162 else if w=z then kr else if w=i then jk else if w=q then gw else if w=s then ej else w) (r (L:=[(2861521961001,2749852811297,7),(2405769031680,69256486912,7),(2442762792960,2270964097024,7),(2405191004160,206167220224,7),(2582349238309,5368856609,8),(2443359170560,2408948572160,9),(3419867712576,3299608627264,7),(893353198413,824633721153,7),(1992864946013,274878021969,9),(1465657675797,5368791057,8),(3140695019565,280246796321,9)]) (by decide +kernel) (I (B 0x1411438c778984aa5991b9dc n7) (I (B 0x34244330495aa5b91c960761622 t9) (I (B 0x8c27837c644830934ca60921964 J8) (I (B 0x4c24835c634830944c960921a64 J8) (I (B 0x382984805448149a4a8cb314015916797 u4) (I (B 0xa4890994b44e30f4515d44955d78da79b7dd7606218e3 Mw) (I (B 0x2c11832848c778988aa5991ba1c n7) (I (B 0x20118324499991b9dc n7) (I (B 0x3c730940a38b9cd90fa109910d901b11c09d99fa219229e3 Mm) (I (B 0x381984805407809a0a88b31939b91c79d o3) (I (B 0x14244e7938d4815856919a5a99b9dc Hz) e6))))))))))))
abbrev wD:List Nat:=[fj,gc,il,jf,km,t,p,z,i,q,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yB:c4 Q (u 4063) 14 (u 4063):=m 4063 6 14 wD (fun w:Nat=>if w=63 then fj else if w=4032 then gc else if w=f then il else if w=j then jf else if w=g then km else w) (r (L:=[(42540625959,8130027555,11)]) (by decide +kernel) (I (B 0x1457877c88098cb4515d775d Bw) e6))
abbrev wE:List Nat:=[fj,gc,il,jf,fu,t,p,z,i,q,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yC:c4 Q (u 4079) 14 (u 4079):=m 4079 6 14 wE (fun w:Nat=>if w=63 then fj else if w=4032 then gc else if w=f then il else if w=j then jf else if w=l then fu else w) (r (L:=[(2594965556224,2474706470912,7),(1443160129728,68719739072,7),(481875201202,344402692274,8),(2428082585621,5704253457,8),(2410634280965,211594248193,7),(2837127962624,2270158725120,7),(3661766329472,3300954996864,8),(3662857110720,2202517373120,9),(3955187658752,3920777060352,9),(2733495028849,70598527089,9),(3110915347520,825975963712,8),(1855664480270,1237018796034,9),(3385797640192,2269089366016,7),(3920282529792,1652488937472,8),(3662857110720,278372024512,9),(3529781280791,145296195603,10)]) (by decide +kernel) (I (B 0x2c19832848c7a4988a75991b71c n7) (I (B 0x1c218398461b91c4e04a1a22 t9) (I (B 0x6410431c690794998c7531d599871f1212a4 F2) (I (B 0x782883a4480661a71b91c71e0201219628a4 J6) (I (B 0xa4278380690860968c9600217a4 s8) (I (B 0x9c234340690864970ca60a618a4 s8) (I (B 0x7c16434c51c6a4d90fa11992893715298 E9) (I (B 0xa41983a049057c71c94ca64b78d7cf490611893655596717 Me) (I (B 0x7474498ca5cc60d60f7904929139d5a56a1865935b7dc4de Hk) (I (B 0x2819822c318688da4e8cf79211395419529871f920761624 Ck) (I (B 0x782183604305a4898990a9cb89a9db71c41d S6) (I (B 0x8d50e6903910536565170d969d95fa209229e3 Yo) (I (B 0xa0248358690860970ca607a18a4 s8) (I (B 0x7c24c3644346a5aa1b91c9de7a04a1622324 J6) (I (B 0x981a43a049051c77c94ca64b1cd78f490611653895596717 Me) (I (B 0x80778888aa4b7cc50d48e590a114d209301411695705869969a71c91d69e q15) e6)))))))))))))))))
abbrev wF:List Nat:=[fj,gc,il,gx,fu,t,p,z,i,q,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yD:c4 Q cy 14 cy:=m 4087 6 14 wF (fun w:Nat=>if w=63 then fj else if w=4032 then gc else if w=f then il else if w=g then gx else if w=l then fu else w) (r (L:=[(2594172832768,2473913747456,7),(893355860608,68719517824,7),(893353996480,618475561152,7),(481041056914,343601578130,7),(3387979202560,1103005745152,8),(481042105750,5243282,8),(893357991040,343601651840,7),(755917705229,137440313345,8),(2411625709574,212601929730,7),(2445993836582,6451888162,8),(2846496763904,2820724334592,9),(3661766329472,3300954996864,8),(1030797743445,962078261585,9),(2994675798053,2891596578849,9),(2738055810486,143895038386,10)]) (by decide +kernel) (I (B 0x2c19832848c7a4988a5d991b59c n7) (I (B 0x3c23439c455a4db91c2601e19a2 t9) (I (B 0x18898918c3149d53584a0921324 p8) (I (B 0x10894904c2949951185a09212a4 p8) (I (B 0x781a438857c648d90f5914d2613a15717658 E9) (I (B 0x1c228398420594a4da59b91c51d s7) (I (B 0x4089c934c2949954185a09212a4 p8) (I (B 0x3819c33053c650d90f4915529d39559170d8 E9) (I (B 0x808a497cc0949550589609210a4 p8) (I (B 0x7c28c3a448064da5db91c51e962 J6) (I (B 0x9c8909a4b4cf7d17d459589731a49b79d3e0561863 Mw) (I (B 0x1c27c34c4645988a4990aa0ba1a89b59c S6) (I (B 0x20128218398418518620794838940a30b9cc50d58e48f910 yZ) (I (B 0x3814423039c43053879488098ca78ba4c50d5ce48f910 zD) (I (B 0x5014c39045855c62071c998a4cd04f9505915d281f7e1a62 eS) e6))))))))))))))))
abbrev wG:List Nat:=[fj,gc,jm,gx,fu,t,p,z,i,q,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yE:c4 Q (u 4091) 14 (u 4091):=m 4091 6 14 wG (fun w:Nat=>if w=63 then fj else if w=4032 then gc else if w=j then jm else if w=g then gx else if w=l then fu else w) (r (L:=[(481036437016,412316958736,7),(893353996480,618475561152,7),(755915575301,206159757313,7),(481036407889,343597449297,7),(755917971470,549756919810,8),(481036453660,137439068432,8),(755916107783,1335299,8),(481036424533,68719558993,8),(481036457821,481036452177,9)]) (by decide +kernel) (I (B 0x10194328798941991b3dc n7) (I (B 0x4c29c348698918c360921324 J8) (I (B 0x829430065089c948c3a0921324 J8) (I (B 0x28298318610894900c420921324 J8) (I (B 0x90734938a3cb9530550960d79df4e10620a3 By) (I (B 0x20124328498538d3cf410911253295996957 sD) (I (B 0x4824c39c450500848994a4cb314355916397 u4) (I (B 0x10108210394428520698840938a30b90c Nd) (I (B 0x98194290628d10e4122130943982590da3de19f9a02a4 Yt) e6))))))))))
abbrev wH:List Nat:=[fj,ks,jm,gx,fu,t,p,z,i,q,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yF:c4 Q (u 4093) 14 (u 4093):=m 4093 6 14 wH (fun w:Nat=>if w=63 then fj else if w=f then ks else if w=j then jm else if w=g then gx else if w=l then fu else w) (r (L:=[(1443159355584,1374389543104,7),(481036437016,68719575056,7),(481036420372,206158512400,7),(893357724736,343601905728,7),(893356126912,549756117184,8),(893358257344,4530368,8),(755927354546,618487875762,8),(3421780315264,2201976047744,8),(1306005603604,206493974800,7),(1443528545856,1443377545280,8),(1306039158166,335544722,8),(1993188652224,275150872768,9),(1030794015175,962074010051,9)]) (by decide +kernel) (I (B 0x341983304647a0960a1d991b65c n7) (I (B 0x3c240398425a29b91c9a0121962 t9) (I (B 0x38898940c0949551189a09212a4 p8) (I (B 0x4889c958c3149954181a09212a4 p8) (I (B 0x3c234398430524824990a18b55a4db9dc49d S6) (I (B 0x5824c39c448629a1db91c19e4203619a2324 J6) (I (B 0x4c11c304658728910c5d31150589df921964 Cl) (I (B 0x7c18848c5a461cd2902d191265f722763a24 Ts) (I (B 0x688a0970c094955118a209212a4 p8) (I (B 0x3c740998a30b9933159163d76df721a22623 Vc) (I (B 0x102944708689a0a64b91c s7) (I (B 0x4815834c49c62891ca90c31941b35c99e31f721662a24 Ml) (I (B 0x4c15024839c45054864c794834938a30b98c94d4cf910 q1c) e6))))))))))))))
abbrev wI:List Nat:=[137438957504,ks,jm,gx,fu,t,p,z,i,q,s]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yG:c4 Q cx 14 cx:=m 4094 6 14 wI (fun w:Nat=>if w=4032 then 137438957504 else if w=f then ks else if w=j then jm else if w=g then gx else if w=l then fu else w) (r (L:=[(1443159355395,1374389542915,7),(481036387084,68719526144,7),(2547989368837,348966109185,7),(481036428694,206158520722,8),(2586644221993,2200097161249,8),(3390155259925,5704253457,8),(2590939205677,2547989528609,9),(2582349238309,5368856609,8),(2456721296432,2336462211120,7),(1306022380885,335544657,8)]) (by decide +kernel) (I (B 0x341983304647a0960a05991b35c n7) (I (B 0x3c238398499a39b91c260221962 t9) (I (B 0xa41803786907809a4c99f3a1324 O4) (I (B 0x8138320690798994c0533551d811f4212a4 F2) (I (B 0x4419833053c63cd90f4510d28d3a55797858 E9) (I (B 0x802883a4478689a11b91c01e120721a22624 J6) (I (B 0x302003785988909a4b38e00f8114541558d73e00e1863 Mv) (I (B 0x8018c3a4478538744998a30b8d915b91c81d o3) (I (B 0x2c19432848c7a4988a15991b11c n7) (I (B 0x682603a0470661a01b91c11e2201a19622a4 J6) e6)))))))))))
abbrev wJ:List Nat:=[fj,gc,il,jf,km,4465692246016,8797183807553,17594367615106,35188735230212,70377470460424,140754940920848,281509881841696]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yH:c4 Q (u 4095) 14 (u 4095):=m 4095 13 14 wJ (fun w:Nat=>if w=63 then fj else if w=4032 then gc else if w=f then il else if w=j then jf else if w=g then km else if w=l then 4465692246016 else if w=t then 8797183807553 else if w=p then 17594367615106 else if w=z then 35188735230212 else if w=i then 70377470460424 else if w=q then 140754940920848 else if w=s then 281509881841696 else w) (r (L:=[(1786710122510,1236951687170,8),(2886452961294,2336529375234,8),(3985780781059,3848290967555,8),(7475139124288,5224559478848,9),(2061586166215,1786707730883,9),(2061589894485,962078261585,9),(131957757050880,96764607856640,9),(131941399265295,123145303621635,8),(255087184183325,114349544833041,8),(263882790668190,246290604622226,8),(131941650984960,26388347543552,9),(466193833266549,184718839777649,10),(294910708154401,281544769929249,6),(162953206693906,4468913471506,6),(6192270962695,1794223923203,9),(180547540221972,145208549310480,6),(202310145634327,61572656750611,9),(28793511084035,10995116277763,6),(202334841602071,193521568186387,9),(79645873537609,70643622084673,6),(45698453360640,618476617728,6),(112231991738368,74771152764928,6),(211999585830400,141012366360576,6),(180959857164288,140810502881280,6),(31408022106112,9417789546496,7),(427830294872064,285873035804672,6),(88854283461248,343597424768,6),(155118117060608,4467844186112,6),(64115389235648,19791276409280,7),(365288042266665,69793218593,7),(395873259356160,360645786599424,8),(163228084602002,145137682350226,7),(330099375210533,316664717508641,8),(80470509617161,70506183393281,6),(163915284086784,145206406021120,6),(164052723040274,5499709816850,8),(352599635296296,70437463818272,6),(89678919802880,18691697713152,6),(172712451112960,23161689341952,7),(51201462784000,9351284670464,7),(177227535745044,35390535761936,7),(296422545428480,4948884848640,8),(106309030559756,35321811091456,6),(196057036227968,158330009944448,8),(2061589361875,1924149878995,9),(181097296117780,180392921481232,7),(111132281929728,71472551821312,6),(427005648571392,426885389486080,7),(303845313874048,281545843673216,6),(152213926184017,2474169598033,8),(438002660674624,431010437138496,8),(187123487473685,43980800655377,8),(28930950037696,10995116277952,6),(28381144690880,27006754627776,7),(189344706986005,145347062005777,7),(195919597273110,206493974546,7),(313467123531776,299070392631296,8),(50789145903109,46253643661313,7),(311505984424128,17592731568320,8),(6359782144192,6050543970496,9),(59448890490880,17667415080960,6),(310681341669376,310612571856896,7),(45011257282885,687194784065,8),(198141873750038,175928302895122,8),(354387012618752,72568304306176,6),(312917358686208,621696655360,7),(lp,9552007290883,7),(176952652678420,412316942608,8),(187260926428480,149533916922176,8),(82119925731337,73254962233345,7),(221895197038144,1924149903424,8),(45835892314117,44186624868353,7),(181784496047360,141016666472704,7),(67283885752327,35329328545795,8),(30305340370944,12644383989760,7),(357178070436352,68719642624,7),(220933117810265,219902325653585,8),(58486718726150,53951232737282,7),(lp,35940286357507,7),(159910227084434,158673275977874,7),(28243705737219,1649267712003,8),(62878323048455,52776559443971,8),(436352571350080,431284509935680,8),(153450881290240,9346121793536,7),(312917358686208,290274291097600,8),(112369430691852,72572129509376,7),(155392994968640,145136613064768,7),(151526450730048,824638242880,8),(159910227084434,1374393729170,8),(lp,44736379379715,7),(226595377774592,224301714243584,7),(168706320368851,18691702128851,8),(132697309638671,61572651212803,8),(464394211298560,4678091802880,8),(101785356251136,79168058466304,8),(97650376487616,71262097416384,7),(392366737509120,351848016038144,8),(388883530563628,105553125883936,8),(189894462885909,185273078071313,8),(156355348398097,6598411943953,8),(181097296117780,4539780513808,8),(365837798248489,295357384917025,8),(169118637307072,142661638234304,8),(80470509617161,71468256067585,6),(302434996453376,19791754559488,6),(313467123531776,287044484202496,7),(63428078891015,19378893774851,8),(200341266104342,197918870994962,8),(462194315627776,422216760035584,7),(29343266910211,2748779077635,7),(30030462451904,3298535145664,7),(220383361893977,211106232533073,7),(114830245626701,105553116266817,7),(365288042266665,351844794630177,7),(427555404581888,4672924616704,7),(170081023766547,8796361531411,8),(436902339808320,140738574944320,8),(65214902698432,2199091675584,8),(233880296726554,4400194101266,8),(126237913703296,70368811344256,8),(311368545468451,2199568777251,8),(464394211298560,140742655740160,8),(495674525453824,275683444736,8),(248146037948444,137444311056,8),(125138170864512,1099512734080,8),(99574706384896,29205777653760,7),(129963797774350,6809737756674,8),(28243705737219,26456998813699,7),(249383450953472,275213566208,8),(63428078891015,35734129238019,8),(332711336235008,282030705360896,8),(264913582942110,35184372212114,9),(332986214144320,555728652608,9),(386319082326720,386275945482432,10),(204303010461120,5595584,9)]) (by decide +kernel) (I (B 0x3c73889c934b55951aa1b4dd0df0a0961063 Mp) (I (B 0x3c73489c938b0d905a95b09d6df060a61963 Mp) (I (B 0x414c364434694da0fa509d205f4a1622964 Wx) (I (B 0x9889cea5aaa0 Ic) (I (B 0x9c1a0298394648e18f9d21d5a1819f1e02219a4 Jn) (I (B 0x481582a03505487508949a0b40e9cf9d1a14995957 Jh) (I (B 0x4c154248350664d6ce60f6927d3854795818b1fba0ae1b64 Ck) (I (B 0x8d50eb51053b170d955ab9d01f060ae3 Id) (I (B 0x8d68eb51013614ad70d96dab9d11fba0be3 Id) (I (B 0x1c1b0328d10ebcf213b14b552590dab9b I8) (I (B 0x687b4950a38b6cdb8f550551adb49c49d65fb214e2363 Mm) (I (B 0x2012c22831865075c858948c28d50e10f592b53c14bd5ad869f760721624 Bx) (I (B 0x94714800a90dc0ead0a938d4796 z7) (I (B 0xb077c804a90da8e950bd3894116 z7) (I (B 0x941a02a839c594748878930ba8d50e80f811a137d57d7 z4) (I (B 0xa8794b90c89911dbde81f0a3b64 Bi) (I (B 0x401102bc3585347588b094cb40eacf491ad3bd4b55b57 Jh) (I (B 0x3944b08ac990a61ba5c p6) (I (B 0x101bc2883585bc7b087c94cb88db4e80f511593ad4795 Jc) (I (B 0x2183ac494898990aada91bb9c p6) (I (B 0xb4738850a90d9cea10ad3914ad6 z7) (I (B 0x682803b44a48a8990a6da85bb9c p6) (I (B 0x3c24039c4b88bc990a91a29b99c p6) (I (B 0x9c740838a90dbceb50a93894816 z7) (I (B 0xb027c3346908a899ccae07a1324 s8) (I (B 0x5825c3a04bc8c0990a89a8dba9c p6) (I (B 0xb0734a90d98e9d0b939949d6 z7) (I (B 0xac778848a90da8ea10bd3894596 z7) (I (B 0x681203b46a4798990c6591dbb1e65fa61ae4 Df) (I (B 0xac800978c90e94fa92c141558d8ba00e1864 At) (I (B 0x8017828c3844b4dacec0fb906936147556d6 Zi) (I (B 0x1c7b0904a7cb98d90f950a917d9bdb11c89d Mn) (I (B 0x944ad9b5b91cc1eaa2 fB) (I (B 0x482003ac4a0894990a55aadbb9c p6) (I (B 0xa87a0b90c89959dbde7df4e3b24 Bi) (I (B 0x102883bc45855887c9b0a4cb954a95916a17 u4) (I (B 0x9c73c844a90db8ec109530d4156 z7) (I (B 0x3c23439c4b88b0990a55a4dba1c p6) (I (B 0x901a83a04b077c94cabcd88f590ad979b49c v9) (I (B 0x687b4980a38ba4d90fa909d1adb79ca5d Mn) (I (B 0xbc2583106908a0994cb605215a4 s8) (I (B 0x5c18c3c04445487789aca30ba19a9b91c9dd o3) (I (B 0x3c23839c4b88b4990a9da39b95c p6) (I (B 0xbc1b43904b05707689a4a64b65999c1dd N8) (I (B 0x4814823031855875884094cd48e48f591a139549d5997 Jd) (I (B 0x408109bca88b9ce94f910a9195a09bb5c81d Ba) (I (B 0x802503b44a88a0990a85a55bb9c p6) (I (B 0x2c19832848c7a8988ac1991bbdc n7) (I (B 0x9872c82ca90dc0eb10a938d47d6 z7) (I (B 0x101283bc4705707709aca60b95999b91ca5d o3) (I (B 0x603a4470574618998aadb91cbddc1e7a1aa2 Ij) (I (B 0x701603a4468568770994a60bbd9adb91cb5d o3) (I (B 0x1c2183984b08ac990a61ba5c p6) (I (B 0x901b03ac49c734930aa0d4cf4909991db9dc v9) (I (B 0x901943a84bc710988ab4d94f810ad991b79c v9) (I (B 0x901942a44bc710870ab53094696b1f960662 Jy) (I (B 0x7818c3a847c54875c9a0a4cbad9c1b91cb1d o3) (I (B 0x788009aca60ba8e94f910a5181a09bb5c09d Ba) (I (B 0x2c11c21839845c54c6487a0874964a60ba4cc0db0eacf910 zE) (I (B 0x4412c28c35c518e78f4919d3994a95a1719f1e01e19a3 Jo) (I (B 0xa877c880a90db0eb50a53654696 z7) (I (B 0xc01743446b13655358919a5b9deadf921324 Ki) (I (B 0x182303ac4005208389b4a30b9949d5916957 u4) (I (B 0x9447c8809a8a88bb1ab5b91cbdd s7) (I (B 0x2c2743c04988a4990a91a6dbb9c p6) (I (B 0x7c1343b0578d78fad1a939d59178d945bc1d kQ) (I (B 0x9019429c4ac790830ab4d08e390b1f9600a2 Ui) (I (B 0x9819c3904945207389b4a9cb9d941bbdc95d N8) (I (B 0xac1b43904bc598aa5c N8) (I (B 0x3c26c46c5b86314616017ad89daa5c95d91e Av) (I (B 0x303ac4185486409bca58c9d5916997a183e1ba2be3924 Ik) (I (B 0x901ac3b44947909aca9cd9cf9d0a1949b51c v9) (I (B 0x581503a06bc7b4990c299b5b99e89faa4 Df) (I (B 0x807788a8b7cc50d48ea114d2093014957058b59ada91db1e Mg) (I (B 0xac2b0490530834a9cb48e4d0a11614656a57 Au) (I (B 0x9c84493cc90ec0fb929943d5258aa08e1864 At) (I (B 0x3039c43c540600994a9cb3ccadb91cb9dbde1a19a29639e4 Ig) (I (B 0x901b43b04a075094ca94db4f050a9981b7dc v9) (I (B 0xb4708a38cb0d0503529139569d8ad901cb1e Ax) (I (B 0x98898928aa0e4cf59095a05b11c920b21be2 Ud) (I (B 0x303ac4485047349b0a4cb9599db91ca1d o3) (I (B 0x4824c3a0450500848994a4cbadab1b91cb5d s7) (I (B 0x401bc2283884447c082c98caace44f7909d991a99ba9c Jp) (I (B 0x482604305ac6a14a569d79189da71c41dbde Av) (I (B 0x7c28c3a847853484499ca30bb1ac1b91cadd s7) (I (B 0x6816c3a4680d84fa92b53b959186df0e1964 Tq) (I (B 0xbc2904ac5888a8a78b58ea10491794996197 Au) (I (B 0x9c1a03904985407589bca31949badc41d N8) (I (B 0x101283bc45850471c9b0a4cb95999b91ca1d o3) (I (B 0x302ac30059c890994bb0f311b14b55ad7 Mt) (I (B 0x782844885a866146d6717a58adab9cbdd91e Av) (I (B 0x581102bc5286487588acb48c4d3bd4b17b18a1995a91d99e Mf) (I (B 0xb07ac890ab8bb4c3533149d63d739805f0209620e30a4 eV) (I (B 0x681b44805206747c0a8cba5991ca9d99ea9fbe2 Bg) (I (B 0x3413039c43c57c7789a8a84bb19adb91cb9d o3) (I (B 0x9019c3984b873c9acdacfb90b1935b1dc v9) (I (B 0x3819c43c544620798a98bb5991cb9dc1e81faa2aa3 Bg) (I (B 0x4419c43c53865c7a0a54b50cc1991cb9db5e39f9629e30a4 Bg) (I (B 0x781802883a84ac7b48bc990a38e40f9d0793894115956 (D4 Io)) (I (B 0x603ac4785787709bca88b959a5b91ca9d o3) (I (B 0x382b44805408809bca88b9da95b91ca9d s7) (I (B 0x781a828c384478794814984a9ce44fad3914c15b96 (D4 Ir)) (I (B 0x9819c2904a051c7348b0a4cb4cd40ebd0591593ad6 Is) (I (B 0x2483ac4948a0990aada55bb9c p6) (I (B 0x5c2743c04a08a4990a4da4dbb1c p6) (I (B 0xc078ca5ccacd790492913a96a18b197dc4de Ax) (I (B 0xa019429049c5487a08aca30b4cd94eb10951513094b56397 Is) (I (B 0x101944045707689a4a64b88d80fa907d1bd3b55916b17 cJ) (I (B 0x8c2803a84885c08b4990abcb2e0b619a2be3 Kc) (I (B 0x301602ac4306353654b166189dfa60922964 U1) (I (B 0x4874c9a0b60d64fa511d5997ad9b1b91d Ci) (I (B 0x282183984245bc8ac990ab8b9200219629a3 Kc) (I (B 0x81944945b47ac990ab8bad3b55996917 lP) (I (B 0x1478c9c0b0cd84fb91013795ad7959a9b91d Ci) (I (B 0x2c728998b8cd88fa91453a959d7c19bdb91d Ci) (I (B 0x411021039463474083099cc64d70e60fa52b1fbe0ae1924 Mo) (I (B 0x5c1482583a068cd78e88fa922d3194295998c1fae0be1924 Dg) (I (B 0x501202683b46487488609acc4cd48e64fb12a1f9a0a61924 Mo) (I (B 0x413427c3b060cd3ce84fb92113414895bd895f9e0aa1924 Dg) (I (B 0x3413823c39c464d68e6cfa501d3214255996b1fb60ba1922 V3) (I (B 0x5c1142743c044cd14e64fb105d4615ad6a1f960a61922 V3) (I (B 0x741682703a468cd80e88fa922d3214295998c1fb60be1924 Dg) (I (B 0x4414023c39c47457066c7a482c928a98cc0dbceb8f910 qr) (I (B 0xa035845455069cf4109d2955a1891bbdcb9db5e uK) (I (B 0x2412021c39843c53863479c854950a4cba0cb8db4eb0f910 q1i) (I (B 0xb01ac2903b86647608a496cc34d9cf3d2 Vr) (I (B 0x41b047c5646b07b8a84b6cc08db50811692953916a97a58 jJ) (I (B 0x4814c5a0630734b9ccacdb1191249905d95e Vu) (I (B 0x70828abcb40c68e210b513926d4bd6b97218a609a29239e4 Uv) (I (B 0x9c1903944a06387b4990a50c313ad59d6318359b1b05c4de rH) (I (B 0x9c2a43a849064487498cac0c38e68f810b5231a61b79cade rZ) (I (B 0x94d08f1100510d2913b55bd6b17b9899921b29c1dd25e9df0a1062363124 Tc) (I (B 0x381682203804b469c7a48989a8a90c44d74e90f8d0c12c1f6209e1c22ae4 q16) (I (B 0x8c17c2783844a857466476086c9a4a2cb60c64da4e98f5d04d1492553a14c15b16ad7b98919 qh) (I (B 0xbc1b02ac4905b4628d1ce1909912125994da49ca1d51e99f1e02a29e33a4 qM) e6))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
abbrev Rz:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Se:E0 Q f8 60316718604 ia 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qo:(n6 ia 0 0 14 [] Q (p7 Q f8 [] k7)).all (fun s=>Rz.any (fun m=>s.ws.map F.tt==u m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qu:R5 Q 14:=Qr Se Pg Qo (I wL (I wM (I wN (I wO (I wP (I wQ (I wR (I wS (I wT (I wU (I wV (I wW (I wX (I wY (I wZ (I xA (I xB (I xC (I xD (I xE (I xF (I xG (I xH (I xI (I xJ (I xK (I xL (I xM (I xN (I xO (I xP (I xQ (I xR (I xS (I xT (I xU (I xV (I xW (I xX (I xY (I xZ (I yA (I yB (I yC (I yD (I yE (I yF (I yG (I yH e6)))))))))))))))))))))))))))))))))))))))))))))))))
abbrev S3:List (Nat×Nat):=[]
abbrev B9:Nat:=8402758131
lemma Fy:B9≠0/\B9≠Q:=by decide +kernel
lemma Pt:u9 (Hd.map (fun p=>(B9:ℕ).testBit (6*p.1.val+p.2.val)))=B9:=by decide +kernel
lemma Rj:j7 S3 Q=Q:=by decide +kernel
lemma Ql:j7 S3 B9=f8&&&Q:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Qk:(K7 Q).image (j7 S3)=K7 Q:=by decide +kernel
theorem refute_core (C:Circuit)(hF:∀ g ∈ C.gates,Cc g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1)(hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6)(v:Fin 6)=>(8402758131:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,g9 Q (K7 Q) (f7 A0 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Sf i (rg.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0| h1)| hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:f7 A0 i=0
      . exact Or.inl hx0
      . by_cases hx1:f7 A0 i=Q
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Rc Ju (Nat.le_of_not_lt h))
 have hfin:f7 (P3 C.gates A0) C.output=B9:=by
  rw [<- Pt,f7,Rl,List.map_map]
  congr 1;unfold A0;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=R1 (nu2:=1) (Rm B9 C.gates hF Fy.1 Fy.2 12 A0 (K7 Q) Ju yJ hinv C.output hfin) hs (by rw [Nq];exact hN)
 have moved:=Er S3 Q B9 14 1 (K7 Q) hb
 rw [Rj,Ql,Qk] at moved
 exact Qu moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem yO (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (8402758131:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124863__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Di:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[4,10]⟩,⟨.or,[2,12]⟩,⟨.and,[0,8]⟩,⟨.or,[1,6]⟩,⟨.or,[3,12]⟩,⟨.and,[13,15]⟩,⟨.or,[9,17]⟩,⟨.or,[5,7]⟩,⟨.or,[11,16]⟩,⟨.and,[19,20]⟩,⟨.or,[18,21]⟩,⟨.or,[14,22]⟩,⟨.and,[2,9]⟩,⟨.not,[23]⟩,⟨.or,[24,25]⟩],26⟩
theorem yN:PEqualNP.MetaComplexity.FanInTwo Di:=by
 intro g hg
 simp only [Di,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl| rfl <;> simp
end
end PEqualNP.Outside.V_meta_124863__k15_aux
open PEqualNP.Outside.V_meta_124863__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124863__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 8402758131 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 8402758131 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Di, yN, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => yO C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
